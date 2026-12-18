/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/nsl/NSL_auth_responder_simple.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.NSL.NSLInitiator
public import StrandsLean.Original.Examples.NSL.NSLResponder

@[expose] public section

/-!
# NSL: authentication guarantee for the responder, with a simpler invariant

If `s` is a responder strand of NSL with parameters `A`, `B`, `Na`, `Nb` in a bundle `C`
of the NSL strand space where the penetrator does not know the private key of `A`, the
nonces differ and `Nb` originates at most once in `C`, then an initiator strand with the
same parameters is in `C` (agreement), and `s` is the only responder strand of `C` with
nonces `Na`, `Nb` (injectivity).

Unlike `NSLAuthResponder`, this proof does not need the property that regular strands
never originate pairs `g ⋅ h` with `c ⊏ g` or `c ⊏ h`, as in the original strand spaces
paper: it leverages the fact that `Nb` is secret before the third node of `s`.

## Main definitions

* `KP_A A`: the penetrator keys, all but the private key of `A` (Rocq `K__P_A`).
* `Protected A B Na Nb t`: `t` contains `Nb` only inside the second message
  `c = ⟪Na ⋅ Nb ⋅ B⟫_(PK A)` (Rocq `protected`).
* `NSp A B Na Nb`, `ns`: the unprotected terms, and the nodes of `C` with such a term
  (set `S` of Lemma 4.4 of [S&P'98]; Rocq `NSp`, `NS`).

## Main statements

* `NS_non_empty`, `NS_has_minimal`: `ns` has a minimal node.
* `protected_encr`, `protected_encr_key`: encryption and protection (Lean-only helpers,
  inlined in the Rocq proof).
* `noninjective_agreement`: Proposition 4.2 of [S&P'98].
* `injective_agreement_orig`: Proposition 4.8 of [S&P'98].
* `injectivity`, `injective_agreement`: injective agreement with no extra hypotheses.

## Implementation notes

* `protected` is a Lean keyword, hence `Protected`. Rocq proves `protected_dec`,
  `dec_protected` and `NSp_dec` constructively; here the `DecidablePred` instance of `NSp`
  is classical (no computation on it is ever needed).
* The Rocq section variables are implicit, the section hypotheses `s_is_NSL_resp`,
  `s_strand_of_C`, `C_is_bundle`, `C_is_NSL` are the explicit hypotheses `hs`, `hsC`,
  `hC`, `hNSL`, in this order.
* `NS_has_minimal` is a theorem (a Rocq `Definition` of a proof).

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Section 4.
* Rocq: `Original/Examples/nsl/NSL_auth_responder_simple.v`.
-/

namespace StrandsLean.Original.NSL.NSLAuthResponderSimple

open Node Bundle NSLResponder

/-- The penetrator knows all keys but the private key of `A` (Rocq `K__P_A`). -/
def KP_A (A : T) (k : K) : Prop := k ≠ (PK A)⁻¹

/-- `t` contains `Nb` only inside the second message `c = ⟪Na ⋅ Nb ⋅ B⟫_(PK A)`
(Rocq `protected`): the atoms other than `Nb` are protected, and protection is closed under
the term constructors. -/
def Protected (A B Na Nb : T) : 𝔸 → Prop
  | .text t => t ≠ Nb
  | .τ | .key _ => True
  | ⟪g ⋅ g' ⋅ h⟫_k =>
    (k = PK A ∧ h = B ∧ g = Na ∧ g' = Nb) ∨
      (Protected A B Na Nb g ∧ Protected A B Na Nb g' ∧ Protected A B Na Nb h)
  | ⟪g⟫_(_) => Protected A B Na Nb g
  | g ⋅ h => Protected A B Na Nb g ∧ Protected A B Na Nb h

/-- The unprotected terms (Rocq `NSp`). -/
def NSp (A B Na Nb : T) (t : 𝔸) : Prop := ¬ Protected A B Na Nb t

open Classical in
/-- `NSp` is decidable, classically (Rocq `NSp_dec`). -/
noncomputable instance instDecidablePredNSp (A B Na Nb : T) : DecidablePred (NSp A B Na Nb) :=
  Classical.decPred _

/-- The nodes of `C` whose term is unprotected (set `S` of Lemma 4.4 of [S&P'98], Rocq
`NS`). -/
noncomputable abbrev ns (A B Na Nb : T) (C : Bundle Strand) : List (Node Strand) :=
  nodesWith (NSp A B Na Nb) C

/-- Membership in `ns` (Rocq `NS_iff_inC_NSp`). -/
theorem NS_iff_inC_NSp {A B Na Nb : T} {C : Bundle Strand} {n : Node Strand} :
    n ∈ ns A B Na Nb C ↔ n ∈ C ∧ NSp A B Na Nb (unsTerm n) :=
  N_iff_inC_p

variable {s : Strand} {A B Na Nb : T} {Tname : T → Prop} {C : Bundle Strand}

/-- Encrypting a protected term keeps it protected. -/
theorem protected_encr {k : K} {h : 𝔸} (hp : Protected A B Na Nb h) :
    Protected A B Na Nb ⟪h⟫_k := by
  rcases h with _ | _ | _ | _ | ⟨_ | _ | _ | _ | _, _⟩ <;> simp only [Protected] at hp ⊢ <;>
    tauto

/-- If `⟪h⟫_k` is protected but `h` is not, then `k` is the public key of `A`. -/
theorem protected_encr_key {k : K} {h : 𝔸} (hnp : ¬ Protected A B Na Nb h)
    (hp : Protected A B Na Nb ⟪h⟫_k) : k = PK A := by
  rcases h with _ | _ | _ | _ | ⟨_ | _ | _ | _ | _, _⟩ <;> simp only [Protected] at hp hnp <;>
    tauto

section AuthResponderGuarantee

variable (hs : NSLResponderStrand Tname A B Na Nb s) (hsC : IsStrandOf s C) (hC : IsBundle C)
  (hNSL : BundleInSS C (NSLStrandSpace Tname (KP_A A)))

include hs hsC in
/-- The third node of `s` is in `ns`, which is therefore nonempty (first part of
Lemma 4.4 of [S&P'98], Rocq `NS_non_empty`). -/
theorem NS_non_empty : ns A B Na Nb C ≠ [] := by
  have hin : (⟨s, 2⟩ : Node Strand) ∈ ns A B Na Nb C := by
    refine NS_iff_inC_NSp.mpr ⟨hsC _ rfl (by cases hs; simp), ?_⟩
    cases hs
    simp [NSp, Protected, unsTerm, term]
  exact List.ne_nil_of_mem hin

include hs hsC hC in
/-- `ns` has a minimal node (Rocq `NS_has_minimal`). -/
theorem NS_has_minimal : ∃ m ∈ ns A B Na Nb C, IsMinimal (BundleLe C.edges) m (ns A B Na Nb C) :=
  exists_minimal_bundle hC (NS_non_empty hs hsC)

-- the closing tactics are shared by goals on which they behave differently
set_option linter.unusedTactic false in
include hs hsC hC hNSL in
/-- Non-injective agreement: an initiator strand with the same parameters as `s` is in `C`
(Proposition 4.2 of [S&P'98], Rocq `noninjective_agreement`). -/
theorem noninjective_agreement (hNaNb : (Na : 𝔸) ≠ Nb)
    (hamo : OriginatesAtMostOnceIn C (Nb : 𝔸)) :
    ∃ s' : Strand, NSLInitiatorStrand Tname A B Na Nb s' ∧ IsStrandOf s' C := by
  obtain ⟨⟨sm, j⟩, hin, hmin⟩ := NS_has_minimal hs hsC hC
  have hmC := (NS_iff_inC_NSp.mp hin).1
  -- if `Nb` originates at `m`, then `m = ⟨s, 1⟩`, whose trace is a responder's one
  have horig_s1 {n : Node Strand} (hn : n ∈ C) (ho : Originates (Nb : 𝔸) n) :
      n = ⟨s, 1⟩ := originates_Nb_implies_c hs hsC hNaNb hamo hn ho
  rcases hNSL _ hmC with hpen | hrole | hrole
  · -- penetrator strands
    exfalso
    dsimp only at hpen
    have hpen' := hpen
    cases hpen with
    | ptM t i => ?_ | ptF g i => ?_ | ptT g i => ?_ | ptC g h i => ?_ | ptS g h i => ?_
    | ptK k hk i => ?_ | ptE k h i => ?_ | ptD k h i => ?_
    all_goals
      have hmpt := minimal_N_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, NSp, Protected, strands_simp] at hmpt
      simplify_prop in hmpt
    all_goals try tauto
    case ptM =>
      -- case M: `Nb` originates on a penetrator strand
      have heq := horig_s1 hmC (index_0_positive_originates (by simp [unsTerm, term,
        UTerms.eq_then_sub]) trivial rfl)
      simp at heq
    case ptE =>
      -- case E: encrypting a protected term yields a protected term
      exact Hand1 (protected_encr Hand)
    case ptD =>
      -- case D: decrypting needs the private key of `A`, unknown to the penetrator
      have hkey := protected_encr_key Hand1 Hand
      have hin0 : (⟨(i, [⊖ ↑k⁻¹, ⊖ ⟪h⟫_k, ⊕ h]), 0⟩ : Node Strand) ∈ C :=
        index_lt_strand_implies_is_node_of hC (n' := ⟨_, 2⟩) (by simp) rfl hmC
      exact penetrator_never_learn_secure_decryption_key hC (KP_A A) _ h k (PK A)
        (inv_PK_U_never_originates_regular hNSL A) hpen' rfl hin0
        (by simp [PenetratorKey, KP_A]) hkey
  · -- initiator strands: `c` is received at node `1` of an initiator with our parameters
    dsimp only at hrole
    cases hrole with
    | nslInit i hT =>
    have hmpt := minimal_N_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, NSp, Protected, strands_simp] at hmpt
    simplify_prop in hmpt
    case nslInit.inr =>
      -- `c` is received at node `1`: the parameters agree
      rename_i A₀ B₀ Na₀
      have hp : ((Na = Na₀ ∧ Nb = Nb) ∧ B = B₀) ∧ A = A₀ := by tauto
      obtain ⟨⟨⟨h1, -⟩, h2⟩, h3⟩ := hp
      subst h1 h2 h3
      exact ⟨_, .nslInit i hT, last_node_implies_is_strand_of hC (n := ⟨_, 2⟩) rfl hmC⟩
    all_goals
      -- `Nb` originates at the first node: absurd
      exfalso
      have heq := horig_s1 hmC (by
        rw [originates_iff_forall_lt]
        simp [Occurs, unsTerm, term, IsPositive]
        all_goals tauto)
      simp at heq
  · -- responder strands: `Nb` originates at `m`, which is then `⟨s, 1⟩`, absurd
    exfalso
    dsimp only at hrole
    cases hrole
    have hmpt := minimal_N_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, NSp, Protected, strands_simp] at hmpt
    simplify_prop in hmpt
    all_goals
      have heq := horig_s1 hmC (by
        rw [originates_iff_forall_lt]
        simp [Occurs, unsTerm, term, IsPositive]
        all_goals tauto)
      cases hs
      simp [UTerms.PKerase] at heq
      all_goals tauto

include hs hsC in
/-- Injectivity: `s` is the only responder strand of `C` with nonces `Na` and `Nb`,
whatever its other parameters (Rocq `injectivity`). -/
theorem injectivity (hNaNb : (Na : 𝔸) ≠ Nb) (hamo : OriginatesAtMostOnceIn C (Nb : 𝔸))
    (U U' : T) (s' : Strand) (hs'C : IsStrandOf s' C)
    (hs' : NSLResponderStrand Tname U U' Na Nb s') : s' = s := by
  -- `Nb` originates at the second node of both strands
  have h1 : (⟨s, 1⟩ : Node Strand) ∈ C := hsC _ rfl (by cases hs; simp)
  have h1' : (⟨s', 1⟩ : Node Strand) ∈ C := hs'C _ rfl (by cases hs'; simp)
  have := hamo _ _ h1' h1 (Nb_originates_in_c hs' hNaNb) (Nb_originates_in_c hs hNaNb)
  simpa using this

include hs hsC hC hNSL in
/-- Injective agreement as in the original strand spaces paper: exactly one initiator
strand with our parameters is in `C` (Proposition 4.8 of [S&P'98], Rocq
`injective_agreement_orig`). -/
theorem injective_agreement_orig (hNaNb : (Na : 𝔸) ≠ Nb)
    (hamoNb : OriginatesAtMostOnceIn C (Nb : 𝔸)) (hamoNa : OriginatesAtMostOnceIn C (Na : 𝔸)) :
    ∃! s' : Strand, NSLInitiatorStrand Tname A B Na Nb s' ∧ IsStrandOf s' C := by
  obtain ⟨s₀, hs₀, hs₀C⟩ := noninjective_agreement hs hsC hC hNSL hNaNb hamoNb
  refine ⟨s₀, ⟨hs₀, hs₀C⟩, fun s' ⟨hs', hs'C⟩ ↦ ?_⟩
  -- `Na` originates at the first node of both strands
  have := hamoNa _ _ (hs'C _ rfl (by cases hs'; simp)) (hs₀C _ rfl (by cases hs₀; simp))
    (NSLInitiator.Na_originates_in_s0 hs') (NSLInitiator.Na_originates_in_s0 hs₀)
  simpa using this

include hs hsC hC hNSL in
/-- Injective agreement: non-injective agreement and injectivity
(Rocq `injective_agreement`). -/
theorem injective_agreement (hNaNb : (Na : 𝔸) ≠ Nb)
    (hamo : OriginatesAtMostOnceIn C (Nb : 𝔸)) :
    (∃ s' : Strand, NSLInitiatorStrand Tname A B Na Nb s' ∧ IsStrandOf s' C) ∧
    (∀ s', IsStrandOf s' C → NSLResponderStrand Tname A B Na Nb s' → s' = s) :=
  ⟨noninjective_agreement hs hsC hC hNSL hNaNb hamo, fun s' hs'C hs' ↦
    injectivity hs hsC hNaNb hamo A B s' hs'C hs'⟩

end AuthResponderGuarantee

end StrandsLean.Original.NSL.NSLAuthResponderSimple
