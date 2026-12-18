/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/ComputableSemantics.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.CPSA.ProtocolExamples

@[expose] public section

/-!
# Computable CPSA semantics

This module refines the `Prop`-level operational semantics of `Semantics.lean` into a
`Type`-level presentation. The extra computational content records enough information to
recover a concrete bundle from a reachability derivation.

The main additions are indexed pool occurrences, written `T ↓[i,j] e`, and a
bundle-producing reachability judgment, written `P ⊨ᵀ[st] T, B`.

## Main definitions

* `EventAt T i j e`, notation `T ↓[i,j] e`: the event `e` is at position `j` of thread `i`
  (Rocq `event_at`, constructor `EventAt`; JLAMP Section 7.1).
* `PoolReachableFromT`, `ReachablePoolT`: `Type`-valued reachability, whose receive rules
  carry indexed occurrences (Rocq `pool_reachable_fromT`, `reachable_poolT`).
* `ReachablePoolBundleT P st T B`, notation `P ⊨ᵀ[st] T, B`: reachability building the pool
  `T` and the bundle `B` in lockstep (Rocq `reachable_pool_bundleT`).
* `poolReachableFromTTrans`, `eraseReachablePoolBundleT`, `computedBundleOf`,
  `computedReachabilityOf`, `receiveEdgesOf`, `bundleDerivationOfReachableTWithTrace`,
  `bundleOfReachableTWithTrace`: the computational content (Rocq
  `pool_reachable_fromT_trans`, `erase_reachable_pool_bundleT`, `computed_bundle_of`, …).

## Main statements

* `erase_pool_reachable_fromT`, `pool_reachable_fromT_inhabited_of_prop`: the `Type`- and
  `Prop`-level semantics agree.
* `reachable_pool_bundleT_canonical_sound`, `reachable_poolT_computed_bundle_sound`: the
  computed bundle is an inductive bundle representing the pool.
* `reachable_poolT_inhabited_of_bundle`: completeness, through the `Prop` level.
* `reachable_pool_example_computed_bundle_is_expected`: the bundle computed for the
  example of `ProtocolExamples.lean` is the hand-written one, by `rfl`.

## Implementation notes

* Rocq `Type`-valued inductives with `Prop` premises stay `Type`-valued inductives. Rocq
  proofs ending in `Defined` that build data become `def`s with `lowerCamelCase` names
  (e.g. `bundle_derivation_of_reachableT_with_trace ↦
  bundleDerivationOfReachableTWithTrace`), defined by structural recursion so that they
  compute by `rfl`; their docstrings give the Rocq names. Results of sort `Prop` keep the
  Rocq names.
* Rocq `{x : A & P x}` becomes `(x : A) × P x` when `P x : Type`, and the subtype
  `{x // P x}` when `P x : Prop`; Rocq `inhabited` becomes `Nonempty`.
* Rocq's `let` and inline `match tr with [] => … | _ => …` in the constructors of
  `reachable_pool_bundleT` become explicit nodes and the helper `extendIntra`.
* Constructors take their arguments explicitly, in Rocq's order; the receive rules take
  the indices `i j` before the message, as in Rocq.
* The Rocq module `Examples` becomes the section `ComputableExamples` of the namespace
  `StrandsLean.ProtocolExamples`, where the example definitions live (see
  `ProtocolExamples.lean` for why outside `StrandsLean.CPSA`).

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Section 7.1.
* Rocq: `CPSA/ComputableSemantics.v`.
-/

namespace StrandsLean.CPSA

open Node Bundle

/-! ### Indexed pool occurrences -/

/-- `EventAt T i j e` records that event `e` occurs at thread `i` and position `j` in the
pool `T`, written `T ↓[i,j] e` (Rocq `event_at`). Receive steps use this indexed witness
so that the generated bundle can point to the exact positive node that justifies the
receive. -/
inductive EventAt (T : ThreadPool) : ℕ → ℕ → SignedTerm Mesg → Type
  /-- Thread `i` of `T` is `th`, and its event `j` is `e` (Rocq `EventAt`). -/
  | mk (i j : ℕ) (th : Thread) (e : SignedTerm Mesg) :
      T[i]? = some th → th[j]? = some e → EventAt T i j e

@[inherit_doc] scoped notation:50 T " ↓[" i "," j "] " e:51 => EventAt T i j e

/-- Indexed occurrence is the computable refinement of ordinary occurrence
(Rocq `event_at_occurred`). -/
theorem event_at_occurred {T : ThreadPool} {i j : ℕ} {e : SignedTerm Mesg}
    (h : T ↓[i,j] e) : T ↓ e :=
  match h with
  | .mk _ _ th _ hT hth =>
    event_occurred_in.mpr ⟨th, List.mem_of_getElem? hT, List.mem_of_getElem? hth⟩

/-- Ordinary occurrence contains an indexed witness, but only propositionally: this is
enough for bridge theorems, not for computation (Rocq `event_at_inhabited_of_occurred`). -/
theorem event_at_inhabited_of_occurred {T : ThreadPool} {e : SignedTerm Mesg} (h : T ↓ e) :
    Nonempty ((i : ℕ) × (j : ℕ) × T ↓[i,j] e) := by
  obtain ⟨th, hth, he⟩ := event_occurred_in.mp h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hth
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  exact ⟨⟨i, j, .mk i j th e hi hj⟩⟩

/-! ### Type-level pool reachability -/

/-- `PoolReachableFromT` mirrors `PoolReachableFrom`, but lives in `Type`. The receive rules
carry indexed positive-event witnesses instead of merely knowing that some positive event
occurred somewhere in the pool (Rocq `pool_reachable_fromT`). -/
inductive PoolReachableFromT (P : Protocol) (T₀ : ThreadPool) : ThreadPool → Type
  /-- Rocq `PoolBaseT`. -/
  | base : PoolReachableFromT P T₀ T₀
  /-- Rocq `PoolSpawnSendT`. -/
  | spawnSend (T : ThreadPool) (m : Mesg) :
      PoolReachableFromT P T₀ T → P ▷ [⊕ m] → PoolReachableFromT P T₀ (T ⋈ [⊕ m])
  /-- Rocq `PoolExtendSendT`. -/
  | extendSend (tr : Thread) (T₁ T₂ : ThreadPool) (m : Mesg) :
      PoolReachableFromT P T₀ (T₁ ⋈ tr ⋈ T₂) → P ▷ tr ++ [⊕ m] →
      PoolReachableFromT P T₀ (T₁ ⋈ (tr ++ [⊕ m]) ⋈ T₂)
  /-- Rocq `PoolSpawnRecvT`. -/
  | spawnRecv (T : ThreadPool) (i j : ℕ) (m : Mesg) :
      PoolReachableFromT P T₀ T → T ↓[i,j] ⊕ m → P ▷ [⊖ m] →
      PoolReachableFromT P T₀ (T ⋈ [⊖ m])
  /-- Rocq `PoolExtendRecvT`. -/
  | extendRecv (tr : Thread) (T₁ T₂ : ThreadPool) (i j : ℕ) (m : Mesg) :
      PoolReachableFromT P T₀ (T₁ ⋈ tr ⋈ T₂) → T₁ ⋈ tr ⋈ T₂ ↓[i,j] ⊕ m → P ▷ tr ++ [⊖ m] →
      PoolReachableFromT P T₀ (T₁ ⋈ (tr ++ [⊖ m]) ⋈ T₂)

/-- Type-level reachability from the empty pool (Rocq `reachable_poolT`). -/
abbrev ReachablePoolT (P : Protocol) : ThreadPool → Type := PoolReachableFromT P []

/-- Type-level reachability composes just like the `Prop`-level semantics
(Rocq `pool_reachable_fromT_trans`). -/
def poolReachableFromTTrans {P : Protocol} {T₀ T₁ : ThreadPool}
    (d₀₁ : PoolReachableFromT P T₀ T₁) :
    {T₂ : ThreadPool} → PoolReachableFromT P T₁ T₂ → PoolReachableFromT P T₀ T₂
  | _, .base => d₀₁
  | _, .spawnSend T m d hp => .spawnSend T m (poolReachableFromTTrans d₀₁ d) hp
  | _, .extendSend tr T₁ T₂ m d hp => .extendSend tr T₁ T₂ m (poolReachableFromTTrans d₀₁ d) hp
  | _, .spawnRecv T i j m d hocc hp => .spawnRecv T i j m (poolReachableFromTTrans d₀₁ d) hocc hp
  | _, .extendRecv tr T₁ T₂ i j m d hocc hp =>
    .extendRecv tr T₁ T₂ i j m (poolReachableFromTTrans d₀₁ d) hocc hp

/-- `Prop`-level reachability can be lifted to an inhabited `Type`-level derivation. The
result is intentionally `Nonempty`, because the `Prop`-level proof does not expose
computational content (Rocq `pool_reachable_fromT_inhabited_of_prop`). -/
theorem pool_reachable_fromT_inhabited_of_prop {P : Protocol} {T₀ T : ThreadPool}
    (h : P ⊨ᶠ T₀ →* T) : Nonempty (PoolReachableFromT P T₀ T) := by
  induction h with
  | base => exact ⟨.base⟩
  | spawnSend T m _ hp ih => exact ⟨.spawnSend T m ih.some hp⟩
  | extendSend tr T₁ T₂ m _ hp ih => exact ⟨.extendSend tr T₁ T₂ m ih.some hp⟩
  | spawnRecv T m _ hocc hp ih =>
    obtain ⟨i, j, hij⟩ := (event_at_inhabited_of_occurred hocc).some
    exact ⟨.spawnRecv T i j m ih.some hij hp⟩
  | extendRecv tr T₁ T₂ m _ hocc hp ih =>
    obtain ⟨i, j, hij⟩ := (event_at_inhabited_of_occurred hocc).some
    exact ⟨.extendRecv tr T₁ T₂ i j m ih.some hij hp⟩

/-- Rocq `reachable_poolT_inhabited_of_prop`. -/
theorem reachable_poolT_inhabited_of_prop {P : Protocol} {T : ThreadPool} (h : P ⊨ T) :
    Nonempty (ReachablePoolT P T) :=
  pool_reachable_fromT_inhabited_of_prop h

/-- Forget the computational witnesses and recover the `Prop` semantics
(Rocq `erase_pool_reachable_fromT`). -/
theorem erase_pool_reachable_fromT {P : Protocol} {T₀ T : ThreadPool}
    (d : PoolReachableFromT P T₀ T) : P ⊨ᶠ T₀ →* T := by
  induction d with
  | base => exact .base
  | spawnSend T m _ hp ih => exact .spawnSend T m ih hp
  | extendSend tr T₁ T₂ m _ hp ih => exact .extendSend tr T₁ T₂ m ih hp
  | spawnRecv T i j m _ hocc hp ih => exact .spawnRecv T m ih (event_at_occurred hocc) hp
  | extendRecv tr T₁ T₂ i j m _ hocc hp ih =>
    exact .extendRecv tr T₁ T₂ m ih (event_at_occurred hocc) hp

/-! ### Bundle-producing reachability -/

/-- The `intra` edges after extending the thread `tr`: the edge `e` from the previous node,
if `tr` is not empty (the inline `match tr with [] => … | _ => …` of Rocq
`reachable_pool_bundleT`). -/
def extendIntra (tr : Thread) (e : Edge Strand) (L : EdgeSet Strand) : EdgeSet Strand :=
  match tr with
  | [] => L
  | _ :: _ => e :: L

@[simp] theorem extendIntra_nil (e : Edge Strand) (L : EdgeSet Strand) :
    extendIntra [] e L = L := rfl

@[simp] theorem extendIntra_cons (x : SignedTerm Mesg) (tr : Thread) (e : Edge Strand)
    (L : EdgeSet Strand) : extendIntra (x :: tr) e L = e :: L := rfl

/-- `ReachablePoolBundleT P st T B`, written `P ⊨ᵀ[st] T, B`, builds the final thread pool
`T` and the bundle `B` in lockstep (Rocq `reachable_pool_bundleT`). The map `st` assigns a
strand to each thread index; in the canonical case it is `fun i ↦ (i, fullTrace i)`.

Send steps add nodes and intrastrand edges. Receive steps additionally add an interstrand
edge from the indexed positive witness `T ↓[i,j] ⊕ m` to the newly added negative node. -/
inductive ReachablePoolBundleT (P : Protocol) (st : ℕ → Strand) :
    ThreadPool → Bundle Strand → Type
  /-- Rocq `PoolBaseBundleT`. -/
  | base : ReachablePoolBundleT P st [] ⟨[], [], []⟩
  /-- Rocq `PoolSpawnSendBundleT`: add the node `n := (st |T|, 0)`. -/
  | spawnSend (T : ThreadPool) (B : Bundle Strand) (m : Mesg) :
      ReachablePoolBundleT P st T B → P ▷ [⊕ m] →
      ReachablePoolBundleT P st (T ⋈ [⊕ m]) ⟨⟨st T.length, 0⟩ :: B.nodes, B.intra, B.inter⟩
  /-- Rocq `PoolExtendSendBundleT`: add the node `n' := (st |T₁|, |tr|)` and the edge from
  `n := (st |T₁|, |tr| - 1)` if `tr` is not empty. -/
  | extendSend (tr : Thread) (T₁ T₂ : ThreadPool) (B : Bundle Strand) (m : Mesg) :
      ReachablePoolBundleT P st (T₁ ⋈ tr ⋈ T₂) B → P ▷ tr ++ [⊕ m] →
      ReachablePoolBundleT P st (T₁ ⋈ (tr ++ [⊕ m]) ⋈ T₂)
        ⟨⟨st T₁.length, tr.length⟩ :: B.nodes,
          extendIntra tr (⟨st T₁.length, tr.length - 1⟩, ⟨st T₁.length, tr.length⟩) B.intra,
          B.inter⟩
  /-- Rocq `PoolSpawnRecvBundleT`: add the node `dst := (st |T|, 0)` and the edge from
  `src := (st i, j)`. -/
  | spawnRecv (T : ThreadPool) (B : Bundle Strand) (i j : ℕ) (m : Mesg) :
      ReachablePoolBundleT P st T B → T ↓[i,j] ⊕ m → P ▷ [⊖ m] →
      ReachablePoolBundleT P st (T ⋈ [⊖ m])
        ⟨⟨st T.length, 0⟩ :: B.nodes, B.intra, (⟨st i, j⟩, ⟨st T.length, 0⟩) :: B.inter⟩
  /-- Rocq `PoolExtendRecvBundleT`: add the node `dst := (st |T₁|, |tr|)`, the edge from
  `pred := (st |T₁|, |tr| - 1)` if `tr` is not empty, and the edge from `src := (st i, j)`. -/
  | extendRecv (tr : Thread) (T₁ T₂ : ThreadPool) (B : Bundle Strand) (i j : ℕ) (m : Mesg) :
      ReachablePoolBundleT P st (T₁ ⋈ tr ⋈ T₂) B → T₁ ⋈ tr ⋈ T₂ ↓[i,j] ⊕ m →
      P ▷ tr ++ [⊖ m] →
      ReachablePoolBundleT P st (T₁ ⋈ (tr ++ [⊖ m]) ⋈ T₂)
        ⟨⟨st T₁.length, tr.length⟩ :: B.nodes,
          extendIntra tr (⟨st T₁.length, tr.length - 1⟩, ⟨st T₁.length, tr.length⟩) B.intra,
          (⟨st i, j⟩, ⟨st T₁.length, tr.length⟩) :: B.inter⟩

@[inherit_doc] scoped notation:50 P " ⊨ᵀ[" st "] " T:51 ", " B:51 =>
  ReachablePoolBundleT P st T B

/-- A bundle derivation contains a plain pool derivation by erasure
(Rocq `erase_reachable_pool_bundleT`). -/
def eraseReachablePoolBundleT {P : Protocol} {st : ℕ → Strand} :
    {T : ThreadPool} → {B : Bundle Strand} → (P ⊨ᵀ[st] T, B) → ReachablePoolT P T
  | _, _, .base => .base
  | _, _, .spawnSend T _ m d hp => .spawnSend T m (eraseReachablePoolBundleT d) hp
  | _, _, .extendSend tr T₁ T₂ _ m d hp =>
    .extendSend tr T₁ T₂ m (eraseReachablePoolBundleT d) hp
  | _, _, .spawnRecv T _ i j m d hocc hp =>
    .spawnRecv T i j m (eraseReachablePoolBundleT d) hocc hp
  | _, _, .extendRecv tr T₁ T₂ _ i j m d hocc hp =>
    .extendRecv tr T₁ T₂ i j m (eraseReachablePoolBundleT d) hocc hp

/-- The bundle of a bundle derivation (Rocq `computed_bundle_of`). -/
def computedBundleOf {P : Protocol} {st : ℕ → Strand} {T : ThreadPool}
    (d : (B : Bundle Strand) × (P ⊨ᵀ[st] T, B)) : Bundle Strand :=
  d.1

/-- The pool derivation of a bundle derivation (Rocq `computed_reachability_of`). -/
def computedReachabilityOf {P : Protocol} {st : ℕ → Strand} {T : ThreadPool}
    (d : (B : Bundle Strand) × (P ⊨ᵀ[st] T, B)) : ReachablePoolT P T :=
  eraseReachablePoolBundleT d.2

/-! ### Communication edges -/

/-- The interstrand edges introduced by the receive rules of a bundle derivation: a small
audit trail for the indexed witnesses that generated the communication edges
(Rocq `receive_edges_of`). -/
def receiveEdgesOf {P : Protocol} {st : ℕ → Strand} :
    {T : ThreadPool} → {B : Bundle Strand} → (P ⊨ᵀ[st] T, B) → EdgeSet Strand
  | _, _, .base => []
  | _, _, .spawnSend _ _ _ d _ => receiveEdgesOf d
  | _, _, .extendSend _ _ _ _ _ d _ => receiveEdgesOf d
  | _, _, .spawnRecv T _ i j _ d _ _ => (⟨st i, j⟩, ⟨st T.length, 0⟩) :: receiveEdgesOf d
  | _, _, .extendRecv tr T₁ _ _ i j _ d _ _ =>
    (⟨st i, j⟩, ⟨st T₁.length, tr.length⟩) :: receiveEdgesOf d

/-- The bundle's interstrand edges are exactly the receive-generated edges
(Rocq `reachable_pool_bundleT_inter_is_receive_edges`). -/
theorem reachable_pool_bundleT_inter_is_receive_edges {P : Protocol} {st : ℕ → Strand}
    {T : ThreadPool} {B : Bundle Strand} (d : P ⊨ᵀ[st] T, B) : B.inter = receiveEdgesOf d := by
  induction d with
  | base => rfl
  | spawnSend _ _ _ _ _ ih => exact ih
  | extendSend _ _ _ _ _ _ _ ih => exact ih
  | spawnRecv _ _ _ _ _ _ _ _ ih => simp [receiveEdgesOf, ih]
  | extendRecv _ _ _ _ _ _ _ _ _ _ ih => simp [receiveEdgesOf, ih]

/-! ### Bundle soundness and extraction -/

/-- Indexed pool occurrences become canonical bundle nodes with the same term. This is the
key receive-side lookup used in the soundness proof (Rocq `event_at_source_canonical`). -/
theorem event_at_source_canonical {G : Bundle Strand} {T : ThreadPool} {f : ℕ → Thread}
    {i j : ℕ} {e : SignedTerm Mesg} (hr : RepresentsPoolCanonical G T f)
    (he : ExtendsPoolTrace T f) (hocc : T ↓[i,j] e) :
    (⟨(i, f i), j⟩ : Node Strand) ∈ G.nodes ∧ term (⟨(i, f i), j⟩ : Node Strand) = e :=
  match hocc with
  | .mk _ _ th _ hT hth =>
  have ⟨_, hfull⟩ := he i th hT
  ⟨represents_pool_in hr he hT (lt_length_of_getElem?_eq_some hth),
    term_canonical hfull hth⟩

/-- Soundness: a computable bundle derivation produces an inductive bundle that
canonically represents the final thread pool
(Rocq `reachable_pool_bundleT_canonical_sound`). -/
theorem reachable_pool_bundleT_canonical_sound {P : Protocol} {T : ThreadPool}
    {B : Bundle Strand} {f : ℕ → Thread} (d : P ⊨ᵀ[fun i ↦ (i, f i)] T, B)
    (he : ExtendsPoolTrace T f) : IndBundle B ∧ RepresentsPoolCanonical B T f := by
  induction d with
  | base => exact ⟨.empty, fun n ↦ by simp [Bundle.mem_def]⟩
  | spawnSend T B m _ _ ih =>
    obtain ⟨N, L, C⟩ := B
    obtain ⟨hG, hr⟩ := ih (extends_spawn he)
    obtain ⟨suffix, hs⟩ := he T.length [⊕ m] (nth_error_snoc ..)
    exact ⟨.send0 hG (represents_pool_spawn_not_in hr)
      (isPositive_of_term_eq (term_canonical (k := 0) (e := ⊕ m) hs rfl)) rfl,
      represents_pool_spawn L C hr he⟩
  | extendSend tr T₁ T₂ B m _ _ ih =>
    obtain ⟨N, L, C⟩ := B
    have he' := extends_pool_trace_extend he
    obtain ⟨hG, hr⟩ := ih he'
    obtain ⟨suffix, hs⟩ := he T₁.length (tr ++ [⊕ m]) (nth_error_middle ..)
    have hpos := isPositive_of_term_eq (term_at_extension hs)
    have hnin := represents_pool_not_in_next hr (nth_error_middle T₁ T₂ tr)
    refine ⟨?_, represents_pool_extend _ C hr he⟩
    cases tr with
    | nil => exact .send0 hG hnin hpos rfl
    | cons e tr' =>
      exact .send hG (represents_pool_in hr he' (nth_error_middle T₁ T₂ (e :: tr'))
        (k := tr'.length) (by simp)) hnin hpos (by simp)
  | spawnRecv T B i j m _ hocc _ ih =>
    obtain ⟨N, L, C⟩ := B
    have he' := extends_spawn he
    obtain ⟨hG, hr⟩ := ih he'
    obtain ⟨hsrc, hterm⟩ := event_at_source_canonical hr he' hocc
    obtain ⟨suffix, hs⟩ := he T.length [⊖ m] (nth_error_snoc ..)
    exact ⟨.recv0 hG hsrc (represents_pool_spawn_not_in hr)
      (interstrand_of_term_eq hterm (term_canonical (k := 0) (e := ⊖ m) hs rfl)) rfl,
      represents_pool_spawn L _ hr he⟩
  | extendRecv tr T₁ T₂ B i j m _ hocc _ ih =>
    obtain ⟨N, L, C⟩ := B
    have he' := extends_pool_trace_extend he
    obtain ⟨hG, hr⟩ := ih he'
    obtain ⟨hsrc, hterm⟩ := event_at_source_canonical hr he' hocc
    obtain ⟨suffix, hs⟩ := he T₁.length (tr ++ [⊖ m]) (nth_error_middle ..)
    have hinter := interstrand_of_term_eq hterm (term_at_extension hs)
    have hnin := represents_pool_not_in_next hr (nth_error_middle T₁ T₂ tr)
    refine ⟨?_, represents_pool_extend _ _ hr he⟩
    cases tr with
    | nil => exact .recv0 hG hsrc hnin hinter rfl
    | cons e tr' =>
      exact .recv hG hsrc (represents_pool_in hr he' (nth_error_middle T₁ T₂ (e :: tr'))
        (k := tr'.length) (by simp)) hnin hinter (by simp)

/-- Every `Type`-level reachable pool computes a bundle derivation, once a full trace is
chosen for each thread (Rocq `bundle_derivation_of_reachableT_with_trace`). -/
def bundleDerivationOfReachableTWithTrace {P : Protocol} :
    {T : ThreadPool} → ReachablePoolT P T → (f : ℕ → Thread) → ExtendsPoolTrace T f →
      (B : Bundle Strand) × (P ⊨ᵀ[fun i ↦ (i, f i)] T, B)
  | _, .base, _, _ => ⟨_, .base⟩
  | _, .spawnSend T m d hp, f, he =>
    let r := bundleDerivationOfReachableTWithTrace d f (extends_spawn he)
    ⟨_, .spawnSend T r.1 m r.2 hp⟩
  | _, .extendSend tr T₁ T₂ m d hp, f, he =>
    let r := bundleDerivationOfReachableTWithTrace d f (extends_pool_trace_extend he)
    ⟨_, .extendSend tr T₁ T₂ r.1 m r.2 hp⟩
  | _, .spawnRecv T i j m d hocc hp, f, he =>
    let r := bundleDerivationOfReachableTWithTrace d f (extends_spawn he)
    ⟨_, .spawnRecv T r.1 i j m r.2 hocc hp⟩
  | _, .extendRecv tr T₁ T₂ i j m d hocc hp, f, he =>
    let r := bundleDerivationOfReachableTWithTrace d f (extends_pool_trace_extend he)
    ⟨_, .extendRecv tr T₁ T₂ r.1 i j m r.2 hocc hp⟩

/-- `Type`-level counterpart of `bundle_of_reachable_with_trace`: the computed bundle is an
inductive bundle and canonically represents the pool
(Rocq `bundle_of_reachableT_with_trace`). -/
def bundleOfReachableTWithTrace {P : Protocol} {T : ThreadPool} (d : ReachablePoolT P T)
    (f : ℕ → Thread) (he : ExtendsPoolTrace T f) :
    {B : Bundle Strand // IndBundle B ∧ RepresentsPoolCanonical B T f} :=
  let r := bundleDerivationOfReachableTWithTrace d f he
  ⟨r.1, reachable_pool_bundleT_canonical_sound r.2 he⟩

/-- The computed bundle extracted from a `Type`-level derivation satisfies the soundness
invariant without exposing the dependent pair
(Rocq `reachable_poolT_computed_bundle_sound`). -/
theorem reachable_poolT_computed_bundle_sound {P : Protocol} {T : ThreadPool}
    (d : ReachablePoolT P T) (f : ℕ → Thread) (he : ExtendsPoolTrace T f) :
    IndBundle (computedBundleOf (bundleDerivationOfReachableTWithTrace d f he)) ∧
      RepresentsPoolCanonical (computedBundleOf (bundleDerivationOfReachableTWithTrace d f he))
        T f :=
  reachable_pool_bundleT_canonical_sound (bundleDerivationOfReachableTWithTrace d f he).2 he

/-- `Prop`-friendly completeness bridge: every compatible bundle represented by the
`Prop`-level completeness theorem gives an inhabited `Type`-level reachability derivation.
This deliberately preserves the non-computing nature of the bundle-to-pool direction
(Rocq `reachable_poolT_inhabited_of_bundle`). -/
theorem reachable_poolT_inhabited_of_bundle {G : Bundle Strand} {P : Protocol}
    (hG : IndBundle G) (hP : OfProtocol G P) (htau : TauNonOriginating G) :
    ∃ T fullTrace poolStrand, Nonempty (ReachablePoolT P T) ∧
      ExtendsPoolTrace T fullTrace ∧ RepresentsPool G T fullTrace poolStrand := by
  obtain ⟨T, f, ps, hreach, he, hr⟩ := reachable_of_bundle hG hP htau
  exact ⟨T, f, ps, reachable_poolT_inhabited_of_prop hreach, he, hr⟩

end StrandsLean.CPSA

/-! ### Example

The example constructs a `Type`-level derivation for `exampleProtocol` and computes the
corresponding bundle through `bundleDerivationOfReachableTWithTrace`. The resulting bundle
is definitionally equal to the hand-written bundle from `ProtocolExamples.lean`
(Rocq module `Examples`). -/

namespace StrandsLean.ProtocolExamples

open CPSA DirectSyntax

section ComputableExamples

variable (t : Text) (A B : Name)

/-- The strands of the threads of the example (Rocq `example_thread_strand`). -/
def exampleThreadStrand : ℕ → Strand
  | 0 => exampleInitStrand t A B
  | 1 => exampleRespStrand t A B
  | i => (i, [])

/-- The initiator's first send is a role prefix. -/
theorem init_send_prefix (B : Name) : exampleProtocol ▷ [⊕ A ⋅ t] :=
  ⟨initRole, eta{{n := t}}{{a := A}}{{b := B}}, [⊖ ⟪A ⋅ t⟫_(K B)], .head _, rfl⟩

/-- The responder's first receive is a role prefix. -/
theorem resp_recv_prefix (B : Name) : exampleProtocol ▷ [⊖ A ⋅ t] :=
  ⟨respRole, eta{{n := t}}{{a := A}}{{b := B}}, [⊕ ⟪A ⋅ t⟫_(K B)], .tail _ (.head _), rfl⟩

/-- The responder's full trace is a role prefix. -/
theorem resp_prefix : exampleProtocol ▷ [⊖ A ⋅ t] ++ [⊕ ⟪A ⋅ t⟫_(K B)] :=
  ⟨respRole, eta{{n := t}}{{a := A}}{{b := B}}, [], .tail _ (.head _), rfl⟩

/-- A bundle derivation of the complete run of the example
(Rocq `reachable_pool_example_bundleT`). -/
def reachablePoolExampleBundleT :
    (G : Bundle Strand) ×
      (exampleProtocol ⊨ᵀ[exampleThreadStrand t A B] reachablePoolExamplePool t A B, G) :=
  ⟨_, .extendRecv [⊕ A ⋅ t] [] [[⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)]] _ 1 1 (⟪A ⋅ t⟫_(K B))
    (.extendSend [⊖ A ⋅ t] [[⊕ A ⋅ t]] [] _ (⟪A ⋅ t⟫_(K B))
      (.spawnRecv [[⊕ A ⋅ t]] _ 0 0 (A ⋅ t)
        (.spawnSend [] _ (A ⋅ t) .base (init_send_prefix t A B))
        (.mk 0 0 [⊕ A ⋅ t] _ rfl rfl) (resp_recv_prefix t A B))
      (resp_prefix t A B))
    (.mk 1 1 [⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)] _ rfl rfl) (role_prefix_example t A B)⟩

/-- Rocq `computed_example_bundle_is_expected`. -/
theorem computed_example_bundle_is_expected :
    computedBundleOf (reachablePoolExampleBundleT t A B) = reachablePoolExampleBundle t A B :=
  rfl

/-- Rocq `computed_example_erases`. -/
theorem computed_example_erases : exampleProtocol ⊨ reachablePoolExamplePool t A B :=
  erase_pool_reachable_fromT (computedReachabilityOf (reachablePoolExampleBundleT t A B))

/-- A `Type`-level derivation of the complete run (Rocq `reachable_pool_exampleT`). -/
def reachablePoolExampleT : ReachablePoolT exampleProtocol (reachablePoolExamplePool t A B) :=
  .extendRecv [⊕ A ⋅ t] [] [[⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)]] 1 1 (⟪A ⋅ t⟫_(K B))
    (.extendSend [⊖ A ⋅ t] [[⊕ A ⋅ t]] [] (⟪A ⋅ t⟫_(K B))
      (.spawnRecv [[⊕ A ⋅ t]] 0 0 (A ⋅ t)
        (.spawnSend [] (A ⋅ t) .base (init_send_prefix t A B))
        (.mk 0 0 [⊕ A ⋅ t] _ rfl rfl) (resp_recv_prefix t A B))
      (resp_prefix t A B))
    (.mk 1 1 [⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)] _ rfl rfl) (role_prefix_example t A B)

/-- The bundle computed from `reachablePoolExampleT`
(Rocq `reachable_pool_example_computed_bundle`). Its nodes are
`(0, init, 1)`, `(1, resp, 1)`, `(1, resp, 0)`, `(0, init, 0)`, its `intra` edges go from
index `0` to index `1` on both strands, and its `inter` edges are
`(1, resp, 1) → (0, init, 1)` and `(0, init, 0) → (1, resp, 0)`. -/
def reachablePoolExampleComputedBundle : Bundle Strand :=
  computedBundleOf (bundleDerivationOfReachableTWithTrace (reachablePoolExampleT t A B)
    (exampleFullTrace t A B) (reachable_pool_example_full_trace_extends t A B))

/-- Rocq `reachable_pool_example_computed_bundle_is_expected`. -/
theorem reachable_pool_example_computed_bundle_is_expected :
    reachablePoolExampleComputedBundle t A B = reachablePoolExampleBundle t A B :=
  rfl

/-- Rocq `reachable_pool_example_computed_bundle_sound`. -/
theorem reachable_pool_example_computed_bundle_sound :
    IndBundle (reachablePoolExampleComputedBundle t A B) ∧
      RepresentsPoolCanonical (reachablePoolExampleComputedBundle t A B)
        (reachablePoolExamplePool t A B) (exampleFullTrace t A B) :=
  reachable_poolT_computed_bundle_sound (reachablePoolExampleT t A B) (exampleFullTrace t A B)
    (reachable_pool_example_full_trace_extends t A B)

end ComputableExamples

end StrandsLean.ProtocolExamples
