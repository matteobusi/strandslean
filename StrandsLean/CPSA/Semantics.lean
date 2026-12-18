/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/Semantics.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.CPSA.ChoiceRoles

@[expose] public section

/-!
# Operational semantics of CPSA protocols

A *thread* is the sequence of events executed so far by one role instance, and a *thread
pool* is a list of threads. The reachable pools of a protocol `P`, written `P ⊨ T`, are
generated from the empty pool by five rules (JLAMP Figure 5): spawn a thread with a send or
a receive event, or extend a thread with a send or a receive event. Every thread must be a
prefix of an instance of a role (`P ▷ tr`), and a message can only be received if it was
sent before by some thread (`T ↓ ⊕ m`).

The semantics agrees with the partial-order semantics of bundles:

* soundness (`bundle_of_reachable`, JLAMP Theorem 4): every reachable pool is represented
  by an inductive bundle;
* completeness (`reachable_of_wf_bundle`, JLAMP Theorem 5): every inductive bundle whose
  strands are prefixes of role instances of a well-formed protocol is represented by a
  reachable pool.

## Main definitions

* `RolePrefix P tr`, notation `P ▷ tr`: `tr` is a prefix of an instance of a role of `P`
  (Rocq `role_prefix`).
* `Thread`, `ThreadPool` (Rocq `thread`, `thread_pool`); notation `T ⋈ tr` for `T ++ [tr]`
  and `T₁ ⋈ tr ⋈ T₂` for `T₁ ++ [tr] ++ T₂`.
* `EventOccurred T e`, notation `T ↓ e`: the event `e` occurs in some thread of `T`
  (Rocq `event_occurred`).
* `PoolReachableFrom P T₀ T`, notation `P ⊨ᶠ T₀ →* T`: the pool `T` is reachable from `T₀`,
  with constructors `base`, `spawnSend`, `extendSend`, `spawnRecv`, `extendRecv`
  (Rocq `pool_reachable_from`, `PoolBase`, `PoolSpawnSend`, …; JLAMP Figure 5).
* `ReachablePool P T`, notation `P ⊨ T`: `T` is reachable from the empty pool
  (Rocq `reachable_pool`).
* `RepresentsPool G T fullTrace poolStrand`, `RepresentsPoolCanonical`,
  `ExtendsPoolTrace`: the representation of pools by bundles (Rocq `represents_pool`,
  `represents_pool_canonical`, `extends_pool_trace`; JLAMP Section 6.1).
* `traceAtNode`, `OfProtocol`, `NonOriginatingInBundle`, `TauNonOriginating`
  (Rocq `traceAtNode`, `ofProtocol`, `non_originating_in_bundle`, `tau_non_originating`).

## Main statements

* `pool_reachable_from_trans`: reachability is transitive.
* `bundle_of_reachable_with_trace`, `bundle_of_reachable`: soundness (JLAMP Theorem 4).
* `wf_protocol_no_mesg_origination_tau_non_originating`: bundles of well-formed protocols
  never originate `τ` (JLAMP Section 5.3).
* `reachable_of_bundle`, `reachable_of_wf_bundle`: completeness (JLAMP Theorem 5).

## Implementation notes

* The inductive relation is `PoolReachableFrom` as in Rocq (`pool_reachable_from`), and
  `ReachablePool P` is the reducible abbreviation `PoolReachableFrom P []`, so that
  `induction` works directly on `h : P ⊨ T`. The constructors drop Rocq's `Pool` prefix
  and take their arguments explicitly, in Rocq's order (`.extendRecv tr T₁ T₂ m h hocc hp`).
* All notations are scoped in `StrandsLean.CPSA`. Rocq's `T1 ⋈ tr ⋈ T2` unfolds to
  `T1 ++ [tr] ++ T2`, which Rocq parses as `T1 ++ ([tr] ++ T2)` and Lean as
  `(T1 ++ [tr]) ++ T2`; the Lean statements use the Lean reading. `P ⊨ᶠ T₀ →* T` does not
  clash with Mathlib's `→*` (monoid homomorphisms) since `T₀` is parsed at precedence 51.
* Rocq's `nth_error`, `nth`, `firstn`, `skipn`, `In` become `l[i]?`, `List.getD`,
  `List.take`, `List.drop`, `∈`; `is_node_of n G` and `In n (nodes G)` become `n ∈ G` and
  `n ∈ G.nodes` (definitionally equal). The list lemmas `nth_error_middle`, … keep their
  Rocq names; `nth_error_split` is a helper with Rocq's name (Rocq `List.nth_error_split`).
* Rocq notes that a computational version of `bundle_of_reachable` returning a bundle
  would need `P ⊨ T` in `Type` with explicit occurrence witnesses; this is
  `ComputableSemantics`.
* Statements are faithful to Rocq; hypotheses are named arguments instead of `forall`s.

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Sections 5 and 6: Figure 5, Theorems 4
  and 5.
* Rocq: `CPSA/Semantics.v`.
-/

namespace StrandsLean.CPSA

open Node Bundle

/-! ### Threads, pools and role prefixes -/

/-- `tr` is a prefix of an instance of a role of `P`, written `P ▷ tr` (Rocq `role_prefix`;
JLAMP Section 5.1, role-prefix compatibility). -/
def RolePrefix (P : Protocol) (tr : List (SignedTerm Mesg)) : Prop :=
  ∃ r η suffix, r ∈ P.roles ∧ instantiateTrace η r.trace = tr ++ suffix

/-- A thread: the events executed so far by a role instance (Rocq `thread`). -/
abbrev Thread : Type := List (SignedTerm Mesg)

/-- A thread pool (Rocq `thread_pool`). -/
abbrev ThreadPool : Type := List Thread

/-- The event `e` occurred in some thread of `T`, written `T ↓ e`
(Rocq `event_occurred`; JLAMP Section 5.1). -/
def EventOccurred (T : ThreadPool) (e : SignedTerm Mesg) : Prop := e ∈ T.flatten

instance (T : ThreadPool) (e : SignedTerm Mesg) : Decidable (EventOccurred T e) := by
  unfold EventOccurred; infer_instance

@[inherit_doc] scoped infix:50 " ▷ " => RolePrefix

/-- `T₁ ⋈ tr ⋈ T₂` is the pool `T₁ ++ [tr] ++ T₂` with the thread `tr` between `T₁` and `T₂`
(Rocq notation of the same shape). -/
scoped notation:65 T₁:65 " ⋈ " tr:66 " ⋈ " T₂:66 => T₁ ++ [tr] ++ T₂

/-- `T ⋈ tr` is the pool `T` with the new thread `tr` (Rocq notation of the same shape). -/
scoped notation:65 T:65 " ⋈ " tr:66 => T ++ [tr]

@[inherit_doc] scoped infix:50 " ↓ " => EventOccurred

/-- An event occurred iff it is in one of the threads (Rocq `event_occurred_in`). -/
theorem event_occurred_in {T : ThreadPool} {e : SignedTerm Mesg} :
    T ↓ e ↔ ∃ t, t ∈ T ∧ e ∈ t := by
  simp [EventOccurred, List.mem_flatten, and_comm]

/-! ### Reachable pools -/

/-- The pools reachable from `T₀` by the rules of JLAMP Figure 5, written `P ⊨ᶠ T₀ →* T`
(Rocq `pool_reachable_from`). -/
inductive PoolReachableFrom (P : Protocol) (T₀ : ThreadPool) : ThreadPool → Prop
  /-- The initial pool is reachable (Rocq `PoolBase`, rule Base). -/
  | base : PoolReachableFrom P T₀ T₀
  /-- Spawn a thread starting with a send event (Rocq `PoolSpawnSend`, rule SpawnSend). -/
  | spawnSend (T : ThreadPool) (m : Mesg) :
      PoolReachableFrom P T₀ T → P ▷ [⊕ m] → PoolReachableFrom P T₀ (T ⋈ [⊕ m])
  /-- Extend a thread with a send event (Rocq `PoolExtendSend`, rule ExtendSend). -/
  | extendSend (tr : Thread) (T₁ T₂ : ThreadPool) (m : Mesg) :
      PoolReachableFrom P T₀ (T₁ ⋈ tr ⋈ T₂) → P ▷ tr ++ [⊕ m] →
      PoolReachableFrom P T₀ (T₁ ⋈ (tr ++ [⊕ m]) ⋈ T₂)
  /-- Spawn a thread starting with the reception of a message already sent
  (Rocq `PoolSpawnRecv`, rule SpawnRecv). -/
  | spawnRecv (T : ThreadPool) (m : Mesg) :
      PoolReachableFrom P T₀ T → T ↓ ⊕ m → P ▷ [⊖ m] → PoolReachableFrom P T₀ (T ⋈ [⊖ m])
  /-- Extend a thread with the reception of a message already sent
  (Rocq `PoolExtendRecv`, rule ExtendRecv). -/
  | extendRecv (tr : Thread) (T₁ T₂ : ThreadPool) (m : Mesg) :
      PoolReachableFrom P T₀ (T₁ ⋈ tr ⋈ T₂) → T₁ ⋈ tr ⋈ T₂ ↓ ⊕ m → P ▷ tr ++ [⊖ m] →
      PoolReachableFrom P T₀ (T₁ ⋈ (tr ++ [⊖ m]) ⋈ T₂)

/-- The pools reachable from the empty pool, written `P ⊨ T` (Rocq `reachable_pool`;
JLAMP Figure 5). -/
abbrev ReachablePool (P : Protocol) : ThreadPool → Prop := PoolReachableFrom P []

@[inherit_doc] scoped infix:50 " ⊨ " => ReachablePool

@[inherit_doc] scoped notation:50 P " ⊨ᶠ " T₀:51 " →* " T:51 => PoolReachableFrom P T₀ T

/-- Reachability is transitive (Rocq `pool_reachable_from_trans`). -/
theorem pool_reachable_from_trans {P : Protocol} {T₀ T₁ T₂ : ThreadPool}
    (h₀₁ : P ⊨ᶠ T₀ →* T₁) (h₁₂ : P ⊨ᶠ T₁ →* T₂) : P ⊨ᶠ T₀ →* T₂ := by
  induction h₁₂ with
  | base => exact h₀₁
  | spawnSend T m _ hp ih => exact .spawnSend T m ih hp
  | extendSend tr T₁ T₂ m _ hp ih => exact .extendSend tr T₁ T₂ m ih hp
  | spawnRecv T m _ hocc hp ih => exact .spawnRecv T m ih hocc hp
  | extendRecv tr T₁ T₂ m _ hocc hp ih => exact .extendRecv tr T₁ T₂ m ih hocc hp

/-! ### Semantic correspondence -/

section SemanticCorrespondence

/-- The bundle `G` represents the pool `T`: the nodes of `G` are exactly the nodes of the
threads of `T`, thread `i` being a prefix of the trace `fullTrace i` of the strand
`poolStrand i` (Rocq `represents_pool`; JLAMP Section 6.1). -/
def RepresentsPool (G : Bundle Strand) (T : ThreadPool) (fullTrace : ℕ → Thread)
    (poolStrand : ℕ → Strand) : Prop :=
  ∀ n, n ∈ G ↔ ∃ i th suffix, T[i]? = some th ∧ n.strand = poolStrand i ∧
    tr (poolStrand i) = fullTrace i ∧ fullTrace i = th ++ suffix ∧ n.index < th.length

/-- `RepresentsPool` with the canonical strands `(i, fullTrace i)`
(Rocq `represents_pool_canonical`). -/
def RepresentsPoolCanonical (G : Bundle Strand) (T : ThreadPool) (fullTrace : ℕ → Thread) :
    Prop :=
  RepresentsPool G T fullTrace fun i ↦ (i, fullTrace i)

/-- Every thread `i` of `T` is a prefix of `fullTrace i` (Rocq `extends_pool_trace`;
JLAMP Section 6.1). -/
def ExtendsPoolTrace (T : ThreadPool) (fullTrace : ℕ → Thread) : Prop :=
  ∀ i th, T[i]? = some th → ∃ suffix, fullTrace i = th ++ suffix

/-- Representation only depends on the set of nodes (Rocq `represents_pool_change_nodes`). -/
theorem represents_pool_change_nodes {G G' : Bundle Strand} {T : ThreadPool}
    {fullTrace : ℕ → Thread} {poolStrand : ℕ → Strand} (hsame : SameSet G.nodes G'.nodes)
    (hr : RepresentsPool G T fullTrace poolStrand) :
    RepresentsPool G' T fullTrace poolStrand :=
  fun n ↦ (hsame n).symm.trans (hr n)

end SemanticCorrespondence

/-! ### List lemmas -/

section ListLemmas

variable {α : Type*}

/-- An index with a value is in range. -/
theorem lt_length_of_getElem?_eq_some {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) :
    i < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- Rocq `nth_error_middle`. -/
@[simp] theorem nth_error_middle (L R : List α) (x : α) : (L ++ [x] ++ R)[L.length]? = some x := by
  simp

/-- Rocq `nth_error_middle_cons`. -/
@[simp] theorem nth_error_middle_cons (L R : List α) (x : α) :
    (L ++ x :: R)[L.length]? = some x := by
  simp

/-- Rocq `nth_error_snoc`. -/
@[simp] theorem nth_error_snoc (L : List α) (x : α) : (L ++ [x])[L.length]? = some x := by
  simp

/-- Replacing the middle element does not change the other positions
(Rocq `nth_error_replace_middle_neq`). -/
theorem nth_error_replace_middle_neq (L R : List α) (x y : α) {i : ℕ} (h : i ≠ L.length) :
    (L ++ [x] ++ R)[i]? = (L ++ [y] ++ R)[i]? := by
  simp only [List.append_assoc, List.singleton_append]
  rcases Nat.lt_or_gt_of_ne h with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right h.le, List.getElem?_append_right h.le]
    obtain ⟨k, hk⟩ : ∃ k, i - L.length = k + 1 := ⟨i - L.length - 1, by omega⟩
    simp [hk]

/-- Replacing the last element does not change the other positions
(Rocq `nth_error_replace_snoc_neq`). -/
theorem nth_error_replace_snoc_neq (L : List α) (x y : α) {i : ℕ} (h : i ≠ L.length) :
    (L ++ [x])[i]? = (L ++ [y])[i]? := by
  simpa using nth_error_replace_middle_neq L [] x y h

/-- Rocq `nth_error_snoc_neq`. -/
theorem nth_error_snoc_neq (L : List α) (x : α) {i : ℕ} (h : i ≠ L.length) :
    (L ++ [x])[i]? = L[i]? := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact List.getElem?_append_left h
  · rw [List.getElem?_append_right h.le, List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by omega)]

/-- A position with a value splits the list (Rocq `List.nth_error_split`). -/
theorem nth_error_split {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) :
    ∃ l₁ l₂, l = l₁ ++ [a] ++ l₂ ∧ l₁.length = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨l.take i, l.drop (i + 1), ?_, by simp; omega⟩
  rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]

end ListLemmas

/-! ### Soundness -/

section SemanticSoundness

/-- The term of a node of a canonical strand. -/
theorem term_canonical {f : ℕ → Thread} {i k : ℕ} {th suffix : Thread} {e : SignedTerm Mesg}
    (hfull : f i = th ++ suffix) (hk : th[k]? = some e) :
    term (⟨(i, f i), k⟩ : Node Strand) = e := by
  show (f i).getD k (⊖ τ) = e
  rw [hfull, List.getD_eq_getElem?_getD, List.getElem?_append_left
    (lt_length_of_getElem?_eq_some hk), hk]
  rfl

/-- A node whose term is a send is positive. -/
theorem isPositive_of_term_eq {n : Node Strand} {m : Mesg} (h : term n = ⊕ m) :
    IsPositive n := by
  unfold IsPositive; rw [h]; trivial

/-- A send and a receive of the same message form a communication edge. -/
theorem interstrand_of_term_eq {n n' : Node Strand} {m : Mesg} (h : term n = ⊕ m)
    (h' : term n' = ⊖ m) : n ⟶ n' := by
  unfold Interstrand; rw [h, h']

/-- The terms of a communication edge are a send and a receive of the same message. -/
theorem term_eq_of_interstrand {n n' : Node Strand} (h : n ⟶ n') :
    ∃ m, term n = ⊕ m ∧ term n' = ⊖ m := by
  unfold Interstrand at h
  rcases hn : term n with m | m <;> rcases hn' : term n' with m' | m' <;> rw [hn, hn'] at h
  · exact h.elim
  · exact ⟨m, rfl, h ▸ rfl⟩
  · exact h.elim
  · exact h.elim

/-- Rocq `extends_spawn`. -/
theorem extends_spawn {T : ThreadPool} {st : Thread} {f : ℕ → Thread}
    (h : ExtendsPoolTrace (T ⋈ st) f) : ExtendsPoolTrace T f := fun i th hi ↦
  h i th (by rw [List.getElem?_append_left (lt_length_of_getElem?_eq_some hi)]; exact hi)

/-- The next strand of a canonical representation is not in the bundle
(Rocq `represents_pool_spawn_not_in`). -/
theorem represents_pool_spawn_not_in {G : Bundle Strand} {T : ThreadPool} {f : ℕ → Thread}
    (hr : RepresentsPoolCanonical G T f) : (⟨(T.length, f T.length), 0⟩ : Node Strand) ∉ G.nodes :=
  fun hin ↦ by
    obtain ⟨i, th, -, hnth, hstr, -⟩ := (hr _).1 hin
    simp only [Prod.mk.injEq] at hstr
    have := lt_length_of_getElem?_eq_some hnth
    omega

/-- The nodes of the threads of a represented pool are in the bundle
(Rocq `represents_pool_in`). -/
theorem represents_pool_in {G : Bundle Strand} {T : ThreadPool} {f : ℕ → Thread} {i : ℕ}
    {th : Thread} {k : ℕ} (hr : RepresentsPoolCanonical G T f) (he : ExtendsPoolTrace T f)
    (hnth : T[i]? = some th) (hk : k < th.length) :
    (⟨(i, f i), k⟩ : Node Strand) ∈ G.nodes := by
  obtain ⟨suffix, hfull⟩ := he i th hnth
  exact (hr _).2 ⟨i, th, suffix, hnth, rfl, rfl, hfull, hk⟩

/-- The node after the end of a thread is not in the bundle
(Rocq `represents_pool_not_in_next`). -/
theorem represents_pool_not_in_next {G : Bundle Strand} {T : ThreadPool} {f : ℕ → Thread}
    {i : ℕ} {th : Thread} (hr : RepresentsPoolCanonical G T f) (hnth : T[i]? = some th) :
    (⟨(i, f i), th.length⟩ : Node Strand) ∉ G.nodes := fun hin ↦ by
  obtain ⟨j, th', -, hnth', hstr, -, -, hlt⟩ := (hr _).1 hin
  simp only [Prod.mk.injEq] at hstr
  obtain ⟨rfl, -⟩ := hstr
  rw [hnth] at hnth'
  cases hnth'
  exact (lt_irrefl _ hlt).elim

/-- A sent message of a represented pool is the term of a node of the bundle
(Rocq `event_occurred_source_node`). -/
theorem event_occurred_source_node {G : Bundle Strand} {T : ThreadPool} {f : ℕ → Thread}
    {m : Mesg} (hr : RepresentsPoolCanonical G T f) (he : ExtendsPoolTrace T f)
    (hocc : T ↓ ⊕ m) : ∃ n ∈ G.nodes, term n = ⊕ m := by
  obtain ⟨th, hth, hm⟩ := event_occurred_in.mp hocc
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hth
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨suffix, hfull⟩ := he i th hi
  exact ⟨⟨(i, f i), k⟩, represents_pool_in hr he hi (lt_length_of_getElem?_eq_some hk),
    term_canonical hfull hk⟩

/-- Rocq `extends_pool_trace_extend`. -/
theorem extends_pool_trace_extend {T₁ : ThreadPool} {th : Thread} {T₂ : ThreadPool}
    {e : SignedTerm Mesg} {f : ℕ → Thread} (h : ExtendsPoolTrace (T₁ ⋈ (th ++ [e]) ⋈ T₂) f) :
    ExtendsPoolTrace (T₁ ⋈ th ⋈ T₂) f := by
  intro i th' hi
  by_cases hil : i = T₁.length
  · subst hil
    rw [nth_error_middle] at hi
    cases hi
    obtain ⟨suffix, hs⟩ := h T₁.length (th ++ [e]) (nth_error_middle ..)
    exact ⟨[e] ++ suffix, by rw [hs, List.append_assoc]⟩
  · exact h i th' (by rw [nth_error_replace_middle_neq T₁ T₂ _ th hil]; exact hi)

/-- The term at the end of an extended prefix (Rocq `term_at_extension`). -/
theorem term_at_extension {f : ℕ → Thread} {i : ℕ} {pre : Thread} {e : SignedTerm Mesg}
    {suffix : Thread} (hfull : f i = (pre ++ [e]) ++ suffix) :
    term (⟨(i, f i), pre.length⟩ : Node Strand) = e :=
  term_canonical hfull (by simp)

/-- Spawning a thread adds its first node to the representing bundle
(Rocq `represents_pool_spawn`). -/
theorem represents_pool_spawn {G : Bundle Strand} {T : ThreadPool} {f : ℕ → Thread}
    {e : SignedTerm Mesg} (L C : EdgeSet Strand) (hr : RepresentsPoolCanonical G T f)
    (he : ExtendsPoolTrace (T ⋈ [e]) f) :
    RepresentsPoolCanonical ⟨⟨(T.length, f T.length), 0⟩ :: G.nodes, L, C⟩ (T ⋈ [e]) f := by
  intro n
  simp only [Bundle.mem_def, List.mem_cons]
  constructor
  · rintro (rfl | hin)
    · obtain ⟨suffix, hs⟩ := he T.length [e] (nth_error_snoc ..)
      exact ⟨T.length, [e], suffix, nth_error_snoc .., rfl, rfl, hs, by simp⟩
    · obtain ⟨i, th, suffix, hnth, hrest⟩ := (hr n).1 hin
      exact ⟨i, th, suffix,
        by rw [List.getElem?_append_left (lt_length_of_getElem?_eq_some hnth)]; exact hnth,
        hrest⟩
  · rintro ⟨i, th, suffix, hnth, hstr, htr, hfull, hlt⟩
    by_cases hi : i = T.length
    · subst hi
      rw [nth_error_snoc] at hnth
      cases hnth
      left
      obtain ⟨s, k⟩ := n
      simp only [List.length_singleton, Nat.lt_one_iff] at hlt hstr
      simp [hstr, hlt]
    · right
      exact (hr n).2 ⟨i, th, suffix, by rwa [nth_error_snoc_neq _ _ hi] at hnth, hstr, htr,
        hfull, hlt⟩

/-- Extending a thread adds its next node to the representing bundle
(Rocq `represents_pool_extend`). -/
theorem represents_pool_extend {G : Bundle Strand} {T₁ : ThreadPool} {th : Thread}
    {T₂ : ThreadPool} {f : ℕ → Thread} {e : SignedTerm Mesg} (L C : EdgeSet Strand)
    (hr : RepresentsPoolCanonical G (T₁ ⋈ th ⋈ T₂) f)
    (he : ExtendsPoolTrace (T₁ ⋈ (th ++ [e]) ⋈ T₂) f) :
    RepresentsPoolCanonical ⟨⟨(T₁.length, f T₁.length), th.length⟩ :: G.nodes, L, C⟩
      (T₁ ⋈ (th ++ [e]) ⋈ T₂) f := by
  intro n
  simp only [Bundle.mem_def, List.mem_cons]
  constructor
  · rintro (rfl | hin)
    · obtain ⟨suffix, hs⟩ := he T₁.length (th ++ [e]) (nth_error_middle ..)
      exact ⟨T₁.length, th ++ [e], suffix, nth_error_middle .., rfl, rfl, hs, by simp⟩
    · obtain ⟨i, th', suffix, hnth, hstr, htr, hfull, hlt⟩ := (hr n).1 hin
      by_cases hi : i = T₁.length
      · subst hi
        rw [nth_error_middle] at hnth
        cases hnth
        obtain ⟨suffix', hs⟩ := he T₁.length (th ++ [e]) (nth_error_middle ..)
        exact ⟨T₁.length, th ++ [e], suffix', nth_error_middle .., hstr, rfl, hs, by simp; omega⟩
      · exact ⟨i, th', suffix, (by rw [nth_error_replace_middle_neq _ _ _ th hi]; exact hnth),
          hstr, htr, hfull, hlt⟩
  · rintro ⟨i, th', suffix, hnth, hstr, htr, hfull, hlt⟩
    by_cases hi : i = T₁.length
    · subst hi
      rw [nth_error_middle] at hnth
      cases hnth
      by_cases hidx : n.index = th.length
      · left
        obtain ⟨s, k⟩ := n
        simp only at hstr hidx
        simp [hstr, hidx]
      · right
        refine (hr n).2 ⟨T₁.length, th, [e] ++ suffix, nth_error_middle .., hstr, htr, ?_, ?_⟩
        · rw [hfull, List.append_assoc]
        · simp at hlt; omega
    · right
      exact (hr n).2 ⟨i, th', suffix,
        (by rw [nth_error_replace_middle_neq _ _ _ (th ++ [e]) hi]; exact hnth),
        hstr, htr, hfull, hlt⟩

/-- Soundness of the operational semantics, for a given trace extension: every reachable
pool is canonically represented by an inductive bundle
(Rocq `bundle_of_reachable_with_trace`; JLAMP Theorem 4). -/
theorem bundle_of_reachable_with_trace {P : Protocol} {T : ThreadPool} (h : P ⊨ T)
    (fullTrace : ℕ → Thread) (he : ExtendsPoolTrace T fullTrace) :
    ∃ G, IndBundle G ∧ RepresentsPoolCanonical G T fullTrace := by
  induction h generalizing fullTrace with
  | base =>
    refine ⟨⟨[], [], []⟩, .empty, fun n ↦ ?_⟩
    simp [Bundle.mem_def]
  | spawnSend T m _ _ ih =>
    obtain ⟨⟨N, L, C⟩, hG, hr⟩ := ih fullTrace (extends_spawn he)
    obtain ⟨suffix, hs⟩ := he T.length [⊕ m] (nth_error_snoc ..)
    exact ⟨_, .send0 hG (represents_pool_spawn_not_in hr)
      (isPositive_of_term_eq (term_canonical (k := 0) (e := ⊕ m) hs rfl)) rfl,
      represents_pool_spawn L C hr he⟩
  | extendSend tr T₁ T₂ m _ _ ih =>
    have he' := extends_pool_trace_extend he
    obtain ⟨⟨N, L, C⟩, hG, hr⟩ := ih fullTrace he'
    obtain ⟨suffix, hs⟩ := he T₁.length (tr ++ [⊕ m]) (nth_error_middle ..)
    have hpos := isPositive_of_term_eq (term_at_extension hs)
    have hnin := represents_pool_not_in_next hr (nth_error_middle T₁ T₂ tr)
    cases tr with
    | nil =>
      exact ⟨_, .send0 hG hnin hpos rfl, represents_pool_extend L C hr he⟩
    | cons e tr' =>
      have hprev := represents_pool_in hr he' (nth_error_middle T₁ T₂ (e :: tr'))
        (k := tr'.length) (by simp)
      exact ⟨_, .send hG hprev hnin hpos (by simp), represents_pool_extend _ C hr he⟩
  | spawnRecv T m _ hocc _ ih =>
    have he' := extends_spawn he
    obtain ⟨⟨N, L, C⟩, hG, hr⟩ := ih fullTrace he'
    obtain ⟨src, hsrc, hterm⟩ := event_occurred_source_node hr he' hocc
    obtain ⟨suffix, hs⟩ := he T.length [⊖ m] (nth_error_snoc ..)
    exact ⟨_, .recv0 hG hsrc (represents_pool_spawn_not_in hr)
      (interstrand_of_term_eq hterm (term_canonical (k := 0) (e := ⊖ m) hs rfl)) rfl,
      represents_pool_spawn L _ hr he⟩
  | extendRecv tr T₁ T₂ m _ hocc _ ih =>
    have he' := extends_pool_trace_extend he
    obtain ⟨⟨N, L, C⟩, hG, hr⟩ := ih fullTrace he'
    obtain ⟨src, hsrc, hterm⟩ := event_occurred_source_node hr he' hocc
    obtain ⟨suffix, hs⟩ := he T₁.length (tr ++ [⊖ m]) (nth_error_middle ..)
    have hinter := interstrand_of_term_eq hterm (term_at_extension hs)
    have hnin := represents_pool_not_in_next hr (nth_error_middle T₁ T₂ tr)
    cases tr with
    | nil =>
      exact ⟨_, .recv0 hG hsrc hnin hinter rfl, represents_pool_extend L _ hr he⟩
    | cons e tr' =>
      have hprev := represents_pool_in hr he' (nth_error_middle T₁ T₂ (e :: tr'))
        (k := tr'.length) (by simp)
      exact ⟨_, .recv hG hsrc hprev hnin hinter (by simp), represents_pool_extend _ _ hr he⟩

end SemanticSoundness

/-! ### Completeness -/

section SemanticCompleteness

/-- Every reachable pool has a trace extension, e.g. its own threads
(Rocq `reachable_extends_pool_trace`). -/
theorem reachable_extends_pool_trace {P : Protocol} {T : ThreadPool} (_ : P ⊨ T) :
    ∃ fullTrace, ExtendsPoolTrace T fullTrace :=
  ⟨fun x ↦ T.getD x [], fun i th h ↦ ⟨[], by simp [List.getD_eq_getElem?_getD, h]⟩⟩

/-- Soundness of the operational semantics: every reachable pool is represented by an
inductive bundle (Rocq `bundle_of_reachable`; JLAMP Theorem 4). -/
theorem bundle_of_reachable {P : Protocol} {T : ThreadPool} (h : P ⊨ T) :
    ∃ G fullTrace poolStrand, ExtendsPoolTrace T fullTrace ∧ IndBundle G ∧
      RepresentsPool G T fullTrace poolStrand := by
  obtain ⟨fullTrace, he⟩ := reachable_extends_pool_trace h
  obtain ⟨G, hG, hr⟩ := bundle_of_reachable_with_trace h fullTrace he
  exact ⟨G, fullTrace, _, he, hG, hr⟩

/-- The trace of the strand of `n` up to and including `n` (Rocq `traceAtNode`). -/
def traceAtNode (n : Node Strand) : List (SignedTerm Mesg) := (tr n.strand).take (n.index + 1)

/-- Rocq `nth_error_firstn_exact`. -/
theorem nth_error_firstn_exact {X : Type*} {i : ℕ} {xs : List X} (d : X) (h : i < xs.length) :
    (xs.take (i + 1))[i]? = some (xs.getD i d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Rocq `nth_error_firstn_before`. -/
theorem nth_error_firstn_before {X : Type*} {k i : ℕ} (xs : List X) (h : i < k) :
    (xs.take k)[i]? = xs[i]? := by
  simp [h]

/-- Rocq `nth_error_traceAtNode_self`. -/
theorem nth_error_traceAtNode_self {n : Node Strand} (h : n.index < (tr n.strand).length) :
    (traceAtNode n)[n.index]? = some (term n) :=
  nth_error_firstn_exact _ h

/-- Rocq `length_traceAtNode`. -/
theorem length_traceAtNode {n : Node Strand} (h : n.index < (tr n.strand).length) :
    (traceAtNode n).length = n.index + 1 := by
  simp [traceAtNode]; omega

/-- Rocq `nth_error_traceAtNode_before`. -/
theorem nth_error_traceAtNode_before {n : Node Strand} {i : ℕ} {e : SignedTerm Mesg}
    (hi : i < n.index) (h : (traceAtNode n)[i]? = some e) :
    term (⟨n.strand, i⟩ : Node Strand) = e := by
  rw [traceAtNode, nth_error_firstn_before _ (by omega)] at h
  show (tr n.strand).getD i (⊖ τ) = e
  simp [List.getD_eq_getElem?_getD, h]

/-- Every node of `G` is a prefix of an instance of a role of `P`
(Rocq `ofProtocol`). -/
def OfProtocol (G : Bundle Strand) (P : Protocol) : Prop :=
  ∀ n, n ∈ G.nodes → P ▷ traceAtNode n

/-- `t` originates at no node of `G` (Rocq `non_originating_in_bundle`). -/
def NonOriginatingInBundle (G : Bundle Strand) (t : Mesg) : Prop :=
  ∀ n, n ∈ G.nodes → ¬ Originates t n

/-- `τ` originates at no node of `G` (Rocq `tau_non_originating`). -/
def TauNonOriginating (G : Bundle Strand) : Prop := NonOriginatingInBundle G τ

/-- A well-formed protocol is sufficient for the `τ`-non-origination hypothesis used in
`reachable_of_bundle` (Rocq `wf_protocol_no_mesg_origination_tau_non_originating`; JLAMP
Section 5.3).

If `τ` originated at a positive bundle node, `OfProtocol` identifies the node prefix with a
prefix of some instantiated role. The corresponding role event must be a send containing
`τ`. By `wf_trace_send_tau_previously_received`, that `τ` was already present in an
earlier receive on the same role instance; mapping the earlier receive back to the bundle
strand contradicts the definition of origination. -/
theorem wf_protocol_no_mesg_origination_tau_non_originating {G : Bundle Strand}
    {P : Protocol} (hP : OfProtocol G P) (hwf : WfProtocolNoMesgOrigination P) :
    TauNonOriginating G := by
  intro n hin hor
  have hlt := originates_lt hor
  obtain ⟨hpos, hocc, hprev⟩ := hor
  obtain ⟨a, hterm⟩ := isPositive_iff.mp hpos
  obtain ⟨r, η, suffix, hr, hpre⟩ := hP n hin
  have hlen := length_traceAtNode hlt
  -- the event of the role at the index of `n` is the send of `a`
  have hnth : (instantiateTrace η r.trace)[n.index]? = some (⊕ a) := by
    rw [hpre, List.getElem?_append_left (by omega), nth_error_traceAtNode_self hlt, hterm]
  rw [instantiateTrace, List.getElem?_map] at hnth
  rcases hrole : r.trace[n.index]? with _ | ev
  · simp [hrole] at hnth
  rw [hrole] at hnth
  cases ev with
  | recv t => simp [instantiateEvent] at hnth
  | send t =>
    simp only [Option.map_some, instantiateEvent, Option.some.injEq,
      SignedTerm.plus.injEq] at hnth
    obtain ⟨pre, suf, hsplit, hprelen⟩ := nth_error_split hrole
    have hwfR : WfTraceNoMesgOrigination [] (pre ++ .send t :: suf) := by
      have := hwf r hr
      rwa [WfRoleNoMesgOrigination, hsplit, List.append_assoc, List.singleton_append] at this
    have hsend : τ ⊏ instantiateMsg η t := by
      rw [hnth]; simpa [Occurs, unsTerm, hterm] using hocc
    obtain ⟨rm, hrecv, hrτ⟩ := wf_trace_send_tau_previously_received η hwfR hsend
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrecv
    have hjlt : j < n.index := hprelen ▸ lt_length_of_getElem?_eq_some hj
    -- the receive is an earlier event of the strand of `n`
    have hrecv_inst : (instantiateTrace η r.trace)[j]? = some (⊖ instantiateMsg η rm) := by
      rw [instantiateTrace, List.getElem?_map, hsplit, List.append_assoc,
        List.getElem?_append_left (by omega), hj]
      rfl
    rw [hpre, List.getElem?_append_left (by omega)] at hrecv_inst
    have hprev_term := nth_error_traceAtNode_before hjlt hrecv_inst
    exact hprev ⟨n.strand, j⟩ (lt_intrastrand_index hjlt rfl)
      (by simpa [Occurs, unsTerm, hprev_term] using hrτ)

/-- A node sending `τ` implies that `τ` originates somewhere
(Rocq `positive_tau_node_originates_somewhere`). -/
theorem positive_tau_node_originates_somewhere {G : Bundle Strand} {n : Node Strand}
    (hG : IndBundle G) (hin : n ∈ G.nodes) (hterm : term n = ⊕ τ) :
    ∃ n₀ ∈ G.nodes, Originates (τ : Mesg) n₀ := by
  have hB := IndBundle_sound hG
  have hinN : n ∈ nsubt G τ :=
    Nsubtiff_inC_p.mpr
      ⟨hin, by simp only [unsTerm, hterm, SignedTerm.uns_plus]; exact eq_then_sub _⟩
  obtain ⟨n₀, hin₀, hmin⟩ := exists_minimal_bundle hB (List.ne_nil_of_mem hinN)
  exact ⟨n₀, (Nsubtiff_inC_p.mp hin₀).1, minimal_then_originates hB hin₀ hmin⟩

/-- If `τ` does not originate, every node of an inductive bundle is within the trace of
its strand (Rocq `IndBundle_node_in_bounds_without_tau_origin`). -/
theorem IndBundle_node_in_bounds_without_tau_origin {G : Bundle Strand} {n : Node Strand}
    (hG : IndBundle G) (htau : TauNonOriginating G) (hin : n ∈ G.nodes) :
    n.index < (tr n.strand).length := by
  by_cases hpos : IsPositive n
  · exact node_positive_lt hpos
  -- a negative node receives from some node `src`
  obtain ⟨src, hedge, -⟩ := IndBundle_interstrand hG n hin (not_isPositive_iff.mp hpos)
  have hinter := IndBundle_is_subInter hG _ _ hedge
  by_contra hge
  -- out of bounds, `n` receives `τ`, so `src` sends `τ`
  have hover := term_overflow n (by omega)
  obtain ⟨m, hsrc, hdst⟩ := term_eq_of_interstrand hinter
  rw [hover] at hdst
  cases hdst
  have hsrc_in := IndBundle_inter_incident_is_node hG src ⟨n, .inl hedge⟩
  obtain ⟨n₀, hin₀, hor⟩ := positive_tau_node_originates_somewhere hG hsrc_in hsrc
  exact htau n₀ hin₀ hor

/-- `IndBundle_node_in_bounds_without_tau_origin` for bundles
(Rocq `bundle_node_in_bounds_without_tau_origin`). -/
theorem bundle_node_in_bounds_without_tau_origin {G : Bundle Strand} {n : Node Strand}
    (hB : IsBundle G) (htau : TauNonOriginating G) (hin : n ∈ G.nodes) :
    n.index < (tr n.strand).length := by
  obtain ⟨N, L, C⟩ := G
  obtain ⟨N', L', C', hsN, -, -, hind⟩ := IndBundle_complete hB
  exact IndBundle_node_in_bounds_without_tau_origin hind
    (fun q hq hor ↦ htau q ((hsN q).mpr hq) hor) ((hsN n).mp hin)

/-- The terms of the nodes of a bundle representing a pool occur in the pool
(Rocq `represented_node_event_occurred`). -/
theorem represented_node_event_occurred {G : Bundle Strand} {T : ThreadPool}
    {fullTrace : ℕ → Thread} {poolStrand : ℕ → Strand} {n : Node Strand}
    {e : SignedTerm Mesg} (hr : RepresentsPool G T fullTrace poolStrand) (hin : n ∈ G.nodes)
    (hterm : term n = e) : T ↓ e := by
  obtain ⟨i, th, suffix, hnth, hstr, htr, hfull, hlt⟩ := (hr n).1 hin
  refine event_occurred_in.mpr ⟨th, List.mem_of_getElem? hnth, ?_⟩
  have : term n = th[n.index] := by
    show (tr n.strand).getD n.index (⊖ τ) = _
    rw [hstr, htr, hfull, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
      List.getElem?_eq_getElem hlt]
    rfl
  rw [← hterm, this]
  exact List.getElem_mem hlt

/-- A fresh successor of a represented node is right after the end of its thread
(Rocq `represented_thread_stops_before_fresh_successor`). -/
theorem represented_thread_stops_before_fresh_successor {G : Bundle Strand} {T : ThreadPool}
    {fullTrace : ℕ → Thread} {poolStrand : ℕ → Strand} {pred succ : Node Strand} {i : ℕ}
    {th suffix : Thread} (hr : RepresentsPool G T fullTrace poolStrand)
    (hfresh : succ ∉ G.nodes) (hintra : pred ⟹ succ) (hnth : T[i]? = some th)
    (hstr : pred.strand = poolStrand i) (htr : tr (poolStrand i) = fullTrace i)
    (hfull : fullTrace i = th ++ suffix) (hlt : pred.index < th.length) :
    th.length = succ.index := by
  obtain ⟨hs, hidx⟩ := intrastrand_iff.mp hintra
  by_contra hne
  exact hfresh ((hr succ).2 ⟨i, th, suffix, hnth, hs ▸ hstr, htr, hfull, by omega⟩)

/-- The trace at a fresh successor extends the thread by its term
(Rocq `traceAtNode_from_represented_successor`). -/
theorem traceAtNode_from_represented_successor {T : ThreadPool} {fullTrace : ℕ → Thread}
    {poolStrand : ℕ → Strand} {pred succ : Node Strand} {i : ℕ} {th suffix : Thread}
    {e : SignedTerm Mesg} (_ : pred ⟹ succ) (_ : T[i]? = some th)
    (_ : pred.strand = poolStrand i) (hss : succ.strand = poolStrand i)
    (htr : tr (poolStrand i) = fullTrace i) (hfull : fullTrace i = th ++ suffix)
    (hlen : th.length = succ.index) (hb : succ.index < (tr succ.strand).length)
    (hterm : term succ = e) : traceAtNode succ = th ++ [e] := by
  have htrs : tr succ.strand = th ++ suffix := by rw [hss, htr, hfull]
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, suffix = x :: xs := by
    cases suffix with
    | nil => rw [htrs] at hb; simp at hb; omega
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hx : x = e := by
    rw [← hterm]
    show _ = (tr succ.strand).getD succ.index (⊖ τ)
    rw [htrs, ← hlen]
    simp
  subst hx
  rw [traceAtNode, htrs, ← hlen, List.take_append]
  simp [List.take_of_length_le]

/-- The full trace extends the thread by the term of a fresh successor
(Rocq `full_trace_from_represented_successor`). -/
theorem full_trace_from_represented_successor {T : ThreadPool} {fullTrace : ℕ → Thread}
    {poolStrand : ℕ → Strand} {pred succ : Node Strand} {i : ℕ} {th suffix : Thread}
    {e : SignedTerm Mesg} (_ : pred ⟹ succ) (_ : T[i]? = some th)
    (_ : pred.strand = poolStrand i) (hss : succ.strand = poolStrand i)
    (htr : tr (poolStrand i) = fullTrace i) (hfull : fullTrace i = th ++ suffix)
    (hlen : th.length = succ.index) (hb : succ.index < (tr succ.strand).length)
    (hterm : term succ = e) : ∃ suffix', fullTrace i = (th ++ [e]) ++ suffix' := by
  have htrs : tr succ.strand = th ++ suffix := by rw [hss, htr, hfull]
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, suffix = x :: xs := by
    cases suffix with
    | nil => rw [htrs] at hb; simp at hb; omega
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hx : x = e := by
    rw [← hterm]
    show _ = (tr succ.strand).getD succ.index (⊖ τ)
    rw [htrs, ← hlen]
    simp
  subst hx
  exact ⟨xs, by rw [hfull]; simp⟩

/-- The trace at a node at index `0` is its term (Rocq `traceAtNode_zero`). -/
theorem traceAtNode_zero {n : Node Strand} {e : SignedTerm Mesg} (hidx : n.index = 0)
    (hb : n.index < (tr n.strand).length) (hterm : term n = e) : traceAtNode n = [e] := by
  have hterm' : (tr n.strand).getD 0 (⊖ τ) = e := hidx ▸ hterm
  rw [traceAtNode, hidx]
  cases h : tr n.strand with
  | nil => rw [h] at hb; simp at hb
  | cons x xs => rw [h] at hterm'; simpa using hterm'

/-- Spawning a thread for a fresh node at index `0` (Rocq `represents_pool_spawn_any`). -/
theorem represents_pool_spawn_any {G : Bundle Strand} {T : ThreadPool}
    {fullTrace : ℕ → Thread} {poolStrand : ℕ → Strand} {n : Node Strand} {e : SignedTerm Mesg}
    {newTrace : Thread} {newStrand : Strand} (hr : RepresentsPool G T fullTrace poolStrand)
    (_ : n ∉ G.nodes) (hs : n.strand = newStrand) (htr : tr newStrand = newTrace)
    (hfull : newTrace = [e] ++ newTrace.drop 1) (hidx : n.index = 0) :
    RepresentsPool ⟨n :: G.nodes, G.intra, G.inter⟩ (T ⋈ [e])
      (fun i ↦ if i = T.length then newTrace else fullTrace i)
      (fun i ↦ if i = T.length then newStrand else poolStrand i) := by
  intro q
  simp only [Bundle.mem_def, List.mem_cons]
  constructor
  · rintro (rfl | hin)
    · exact ⟨T.length, [e], newTrace.drop 1, nth_error_snoc .., by simp [hs], by simp [htr],
        by simpa using hfull, by simp [hidx]⟩
    · obtain ⟨i, th, suffix, hnth, hstr, htr', hfull', hlt⟩ := (hr q).1 hin
      have hi := lt_length_of_getElem?_eq_some hnth
      have hne : i ≠ T.length := by omega
      exact ⟨i, th, suffix, by rw [List.getElem?_append_left hi]; exact hnth,
        by simp [hne, hstr], by simp [hne, htr'], by simp [hne, hfull'], hlt⟩
  · rintro ⟨i, th, suffix, hnth, hstr, htr', hfull', hlt⟩
    by_cases hi : i = T.length
    · subst hi
      rw [nth_error_snoc] at hnth
      cases hnth
      left
      simp only [↓reduceIte] at hstr
      simp only [List.length_singleton, Nat.lt_one_iff] at hlt
      obtain ⟨s, k⟩ := q
      obtain ⟨s', k'⟩ := n
      simp only at hstr hs hlt hidx
      subst hstr hs hlt hidx
      rfl
    · right
      simp only [hi, ↓reduceIte] at hstr htr' hfull'
      exact (hr q).2 ⟨i, th, suffix, by rwa [nth_error_snoc_neq _ _ hi] at hnth, hstr, htr',
        hfull', hlt⟩

/-- Rocq `extends_pool_trace_spawn_any`. -/
theorem extends_pool_trace_spawn_any {T : ThreadPool} {fullTrace : ℕ → Thread}
    {newTrace : Thread} {e : SignedTerm Mesg} (he : ExtendsPoolTrace T fullTrace)
    (hfull : newTrace = [e] ++ newTrace.drop 1) :
    ExtendsPoolTrace (T ⋈ [e]) (fun i ↦ if i = T.length then newTrace else fullTrace i) := by
  intro i th hnth
  by_cases hi : i = T.length
  · subst hi
    rw [nth_error_snoc] at hnth
    cases hnth
    exact ⟨newTrace.drop 1, by simpa using hfull⟩
  · rw [nth_error_snoc_neq _ _ hi] at hnth
    simpa [hi] using he i th hnth

/-- Rocq `extends_pool_trace_extend_any`. -/
theorem extends_pool_trace_extend_any {T₁ : ThreadPool} {th : Thread} {T₂ : ThreadPool}
    {fullTrace : ℕ → Thread} {e : SignedTerm Mesg}
    (he : ExtendsPoolTrace (T₁ ⋈ th ⋈ T₂) fullTrace)
    (hfull : ∃ suffix, fullTrace T₁.length = (th ++ [e]) ++ suffix) :
    ExtendsPoolTrace (T₁ ⋈ (th ++ [e]) ⋈ T₂) fullTrace := by
  intro i th' hnth
  by_cases hi : i = T₁.length
  · subst hi
    rw [nth_error_middle] at hnth
    cases hnth
    exact hfull
  · exact he i th' (by rw [nth_error_replace_middle_neq _ _ _ (th ++ [e]) hi]; exact hnth)

/-- Extending a thread for a fresh successor node (Rocq `represents_pool_extend_any`). -/
theorem represents_pool_extend_any {G : Bundle Strand} {T₁ : ThreadPool} {th : Thread}
    {T₂ : ThreadPool} {fullTrace : ℕ → Thread} {poolStrand : ℕ → Strand} {n : Node Strand}
    {e : SignedTerm Mesg} (hr : RepresentsPool G (T₁ ⋈ th ⋈ T₂) fullTrace poolStrand)
    (he : ExtendsPoolTrace (T₁ ⋈ (th ++ [e]) ⋈ T₂) fullTrace) (_ : n ∉ G.nodes)
    (hs : n.strand = poolStrand T₁.length)
    (htr : tr (poolStrand T₁.length) = fullTrace T₁.length) (hidx : n.index = th.length) :
    RepresentsPool ⟨n :: G.nodes, G.intra, G.inter⟩ (T₁ ⋈ (th ++ [e]) ⋈ T₂) fullTrace
      poolStrand := by
  intro q
  simp only [Bundle.mem_def, List.mem_cons]
  constructor
  · rintro (rfl | hin)
    · obtain ⟨suffix, hfull⟩ := he T₁.length (th ++ [e]) (nth_error_middle ..)
      exact ⟨T₁.length, th ++ [e], suffix, nth_error_middle .., hs, htr, hfull, by simp; omega⟩
    · obtain ⟨i, th', suffix, hnth, hstr, htr', hfull', hlt⟩ := (hr q).1 hin
      by_cases hi : i = T₁.length
      · subst hi
        rw [nth_error_middle] at hnth
        cases hnth
        obtain ⟨suffix', hfull''⟩ := he T₁.length (th ++ [e]) (nth_error_middle ..)
        exact ⟨T₁.length, th ++ [e], suffix', nth_error_middle .., hstr, htr', hfull'',
          by simp; omega⟩
      · exact ⟨i, th', suffix, (by rw [nth_error_replace_middle_neq _ _ _ th hi]; exact hnth),
          hstr, htr', hfull', hlt⟩
  · rintro ⟨i, th', suffix, hnth, hstr, htr', hfull', hlt⟩
    by_cases hi : i = T₁.length
    · subst hi
      rw [nth_error_middle] at hnth
      cases hnth
      by_cases hidxq : q.index = th.length
      · left
        obtain ⟨s, k⟩ := q
        obtain ⟨s', k'⟩ := n
        simp_all
      · right
        refine (hr q).2 ⟨T₁.length, th, [e] ++ suffix, nth_error_middle .., hstr, htr', ?_, ?_⟩
        · rw [hfull', List.append_assoc]
        · simp at hlt; omega
    · right
      exact (hr q).2 ⟨i, th', suffix,
        (by rw [nth_error_replace_middle_neq _ _ _ (th ++ [e]) hi]; exact hnth),
        hstr, htr', hfull', hlt⟩

/-- Completeness of the operational semantics: every inductive bundle of a protocol in
which `τ` does not originate is represented by a reachable pool
(Rocq `reachable_of_bundle`; JLAMP Theorem 5). -/
theorem reachable_of_bundle {G : Bundle Strand} {P : Protocol} (hG : IndBundle G) :
    OfProtocol G P → TauNonOriginating G →
      ∃ T fullTrace poolStrand, P ⊨ T ∧ ExtendsPoolTrace T fullTrace ∧
        RepresentsPool G T fullTrace poolStrand := by
  induction hG with
  | empty =>
    intro _ _
    refine ⟨[], fun _ ↦ [], fun _ ↦ (0, []), .base, fun i th h ↦ by simp at h, fun q ↦ ?_⟩
    simp [Bundle.mem_def]
  | @send0 n N L C hG hnin hpos hidx ih =>
    intro hP htau
    obtain ⟨T, f, ps, hreach, he, hr⟩ :=
      ih (fun q hq ↦ hP q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ htau q (List.mem_cons_of_mem _ hq))
    obtain ⟨m, hterm⟩ := isPositive_iff.mp hpos
    have hb := IndBundle_node_in_bounds_without_tau_origin (.send0 hG hnin hpos hidx) htau
      (List.mem_cons_self ..)
    have htrace := traceAtNode_zero hidx hb hterm
    have hprefix : P ▷ [⊕ m] := htrace ▸ hP n (List.mem_cons_self ..)
    have hfull_new : tr n.strand = [⊕ m] ++ (tr n.strand).drop 1 := by
      rw [← htrace, traceAtNode, hidx, List.take_append_drop]
    exact ⟨_, _, _, .spawnSend T m hreach hprefix, extends_pool_trace_spawn_any he hfull_new,
      represents_pool_spawn_any (G := ⟨N, L, C⟩) hr hnin rfl rfl hfull_new hidx⟩
  | @send pred succ N L C hG hin hnin hpos hintra ih =>
    intro hP htau
    obtain ⟨T, f, ps, hreach, he, hr⟩ :=
      ih (fun q hq ↦ hP q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ htau q (List.mem_cons_of_mem _ hq))
    obtain ⟨m, hterm⟩ := isPositive_iff.mp hpos
    have hb := IndBundle_node_in_bounds_without_tau_origin (.send hG hin hnin hpos hintra) htau
      (List.mem_cons_self ..)
    obtain ⟨i, th, suffix, hnth, hsp, htr, hfull, hlt⟩ := (hr pred).1 hin
    have hss : succ.strand = ps i := (intrastrand_iff.mp hintra).1.symm.trans hsp
    have hlen := represented_thread_stops_before_fresh_successor hr hnin hintra hnth hsp htr
      hfull hlt
    have htrace := traceAtNode_from_represented_successor hintra hnth hsp hss htr hfull hlen hb
      hterm
    have hfull_new := full_trace_from_represented_successor hintra hnth hsp hss htr hfull hlen
      hb hterm
    have hprefix : P ▷ th ++ [⊕ m] := htrace ▸ hP succ (List.mem_cons_self ..)
    obtain ⟨T₁, T₂, rfl, rfl⟩ := nth_error_split hnth
    have hext_new := extends_pool_trace_extend_any he hfull_new
    exact ⟨_, f, ps, .extendSend th T₁ T₂ m hreach hprefix, hext_new,
      represents_pool_extend_any (G := ⟨N, L, C⟩) hr hext_new hnin hss htr hlen.symm⟩
  | @recv0 src dst N L C hG hsrc hnin hinter hidx ih =>
    intro hP htau
    obtain ⟨T, f, ps, hreach, he, hr⟩ :=
      ih (fun q hq ↦ hP q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ htau q (List.mem_cons_of_mem _ hq))
    obtain ⟨m, hterm_src, hterm⟩ := term_eq_of_interstrand hinter
    have hb := IndBundle_node_in_bounds_without_tau_origin (.recv0 hG hsrc hnin hinter hidx)
      htau (List.mem_cons_self ..)
    have htrace := traceAtNode_zero hidx hb hterm
    have hprefix : P ▷ [⊖ m] := htrace ▸ hP dst (List.mem_cons_self ..)
    have hocc := represented_node_event_occurred hr hsrc hterm_src
    have hfull_new : tr dst.strand = [⊖ m] ++ (tr dst.strand).drop 1 := by
      rw [← htrace, traceAtNode, hidx, List.take_append_drop]
    exact ⟨_, _, _, .spawnRecv T m hreach hocc hprefix,
      extends_pool_trace_spawn_any he hfull_new,
      represents_pool_spawn_any (G := ⟨N, L, C⟩) hr hnin rfl rfl hfull_new hidx⟩
  | @recv src pred dst N L C hG hsrc hpred hnin hinter hintra ih =>
    intro hP htau
    obtain ⟨T, f, ps, hreach, he, hr⟩ :=
      ih (fun q hq ↦ hP q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ htau q (List.mem_cons_of_mem _ hq))
    obtain ⟨m, hterm_src, hterm⟩ := term_eq_of_interstrand hinter
    have hb := IndBundle_node_in_bounds_without_tau_origin
      (.recv hG hsrc hpred hnin hinter hintra) htau (List.mem_cons_self ..)
    obtain ⟨i, th, suffix, hnth, hsp, htr, hfull, hlt⟩ := (hr pred).1 hpred
    have hss : dst.strand = ps i := (intrastrand_iff.mp hintra).1.symm.trans hsp
    have hlen := represented_thread_stops_before_fresh_successor hr hnin hintra hnth hsp htr
      hfull hlt
    have htrace := traceAtNode_from_represented_successor hintra hnth hsp hss htr hfull hlen hb
      hterm
    have hfull_new := full_trace_from_represented_successor hintra hnth hsp hss htr hfull hlen
      hb hterm
    have hprefix : P ▷ th ++ [⊖ m] := htrace ▸ hP dst (List.mem_cons_self ..)
    have hocc := represented_node_event_occurred hr hsrc hterm_src
    obtain ⟨T₁, T₂, rfl, rfl⟩ := nth_error_split hnth
    have hext_new := extends_pool_trace_extend_any he hfull_new
    exact ⟨_, f, ps, .extendRecv th T₁ T₂ m hreach hocc hprefix, hext_new,
      represents_pool_extend_any (G := ⟨N, L, C⟩) hr hext_new hnin hss htr hlen.symm⟩

/-- Completeness of the operational semantics for well-formed protocols: every inductive
bundle of a well-formed protocol is represented by a reachable pool. This variant of
`reachable_of_bundle` exposes the protocol well-formedness condition instead of the
lower-level bundle property `TauNonOriginating` (Rocq `reachable_of_wf_bundle`;
JLAMP Theorem 5). -/
theorem reachable_of_wf_bundle {G : Bundle Strand} {P : Protocol} (hG : IndBundle G)
    (hP : OfProtocol G P) (hwf : WfProtocolNoMesgOrigination P) :
    ∃ T fullTrace poolStrand, P ⊨ T ∧ ExtendsPoolTrace T fullTrace ∧
      RepresentsPool G T fullTrace poolStrand :=
  reachable_of_bundle hG hP (wf_protocol_no_mesg_origination_tau_non_originating hP hwf)

end SemanticCompleteness

end StrandsLean.CPSA
