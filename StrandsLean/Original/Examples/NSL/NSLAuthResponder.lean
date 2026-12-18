/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/nsl/NSL_auth_responder.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.NSL.NSLInitiator
public import StrandsLean.Original.Examples.NSL.NSLResponder

@[expose] public section

/-!
# NSL: authentication guarantee for the responder

If `s` is a responder strand of NSL with parameters `A`, `B`, `Na`, `Nb` in a bundle `C`
of the NSL strand space where the penetrator does not know the private key of `A`, the
nonces differ and `Nb` originates at most once in `C`, then an initiator strand with the
same parameters is in `C` (agreement), and `s` is the only responder strand of `C` with
nonces `Na`, `Nb` (injectivity).

## Main definitions

* `KP_A A`: the penetrator keys, all but the private key of `A` (Rocq `K__P_A`).
* `NSp A B Na Nb`, `ns`: the terms containing `Nb` but not the second message
  `c = ⟪Na ⋅ Nb ⋅ B⟫_(PK A)`, and the nodes of `C` with such a term (set `S` of Lemma 4.4
  of [S&P'98]; Rocq `NSp`, `NS`).

## Main statements

* `NS_non_empty`, `NS_has_minimal`: `ns` has a minimal node.
* `pair_not_regular_NSp_r`: regular strands never build pairs containing `c`.
* `noninjective_agreement`: Proposition 4.2 of [S&P'98].
* `injective_agreement_original`: Proposition 4.8 of [S&P'98].
* `injectivity`, `injective_agreement`: injective agreement with no extra hypotheses.

## Implementation notes

* `NSp` is split in two components, `Nb ⊏ t` and `¬ c ⊏ t`, as in Rocq: the second one
  makes the non-minimality lemmas on pairs (`penetrator_pair_not_minimal_g`/`_h`) apply to
  case S of Lemma 4.4, since regular strands never build pairs `g ⋅ h` with `c ⊏ g` or
  `c ⊏ h` (`pair_not_regular_NSp_r`).
* The Rocq section variables are implicit, the section hypotheses `s_is_NSL_resp`,
  `s_strand_of_C`, `C_is_bundle`, `C_is_NSL` are the explicit hypotheses `hs`, `hsC`,
  `hC`, `hNSL`, in this order.
* `NS_has_minimal` is a theorem (a Rocq `Definition` of a proof).

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Section 4.
* Rocq: `Original/Examples/nsl/NSL_auth_responder.v`.
-/

namespace StrandsLean.Original.NSL.NSLAuthResponder

open Node Bundle NSLResponder

/-- The penetrator knows all keys but the private key of `A` (Rocq `K__P_A`). -/
def KP_A (A : T) (k : K) : Prop := k ≠ (PK A)⁻¹

/-- The terms containing `Nb` but not the second message `c = ⟪Na ⋅ Nb ⋅ B⟫_(PK A)`
(Rocq `NSp`). -/
def NSp (A B Na Nb : T) (t : 𝔸) : Prop := (Nb : 𝔸) ⊏ t ∧ ¬ ⟪Na ⋅ Nb ⋅ B⟫_(PK A) ⊏ t

/-- `NSp` is decidable (Rocq `NSp_dec`). -/
instance instDecidablePredNSp (A B Na Nb : T) : DecidablePred (NSp A B Na Nb) := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

/-- The nodes of `C` whose term contains `Nb` but not `c` (set `S` of Lemma 4.4 of
[S&P'98], Rocq `NS`). -/
abbrev ns (A B Na Nb : T) (C : Bundle Strand) : List (Node Strand) :=
  nodesWith (NSp A B Na Nb) C

/-- Membership in `ns` (Rocq `NS_iff_inC_NSp`). -/
theorem NS_iff_inC_NSp {A B Na Nb : T} {C : Bundle Strand} {n : Node Strand} :
    n ∈ ns A B Na Nb C ↔ n ∈ C ∧ NSp A B Na Nb (unsTerm n) :=
  N_iff_inC_p

variable {s : Strand} {A B Na Nb : T} {Tname : T → Prop} {C : Bundle Strand}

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
    simp [NSp, unsTerm, term, UTerms.eq_then_sub]
  exact List.ne_nil_of_mem hin

include hs hsC hC in
/-- `ns` has a minimal node (Rocq `NS_has_minimal`). -/
theorem NS_has_minimal : ∃ m ∈ ns A B Na Nb C, IsMinimal (BundleLe C.edges) m (ns A B Na Nb C) :=
  exists_minimal_bundle hC (NS_non_empty hs hsC)

include hC hNSL in
/-- Regular strands never build a pair `g ⋅ h` containing `c` in a component: the minimal
node of `nwpPair` is a penetrator node (Lemma 4.11 of [S&P'98], Rocq
`pair_not_regular_NSp_r`). -/
theorem pair_not_regular_NSp_r :
    PairNotRegularH (KP_A A) C (fun t ↦ ¬ ⟪Na ⋅ Nb ⋅ B⟫_(PK A) ⊏ t) ∧
    PairNotRegularG (KP_A A) C (fun t ↦ ¬ ⟪Na ⋅ Nb ⋅ B⟫_(PK A) ⊏ t) := by
  constructor <;>
  · intro g h ⟨sn, j⟩ n' hprot hin hmin
    have hnC := (NWp_pair_iff_inC_NWp_pair.mp hin).1
    rcases hNSL _ hnC with hpen | hrole | hrole
    · exact hpen
    all_goals
      dsimp only at hrole
      cases hrole
      have hmpt := minimal_NWp_pair_then_mpt hC g h _ rfl hin hmin
      simp only [Mpt, Mpti, PPair, strands_simp] at hmpt
      simplify_prop in hmpt
      all_goals simp at hprot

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
      simp only [Mpt, Mpti, NSp, strands_simp] at hmpt
      simplify_prop in hmpt
    all_goals try tauto
    case ptM =>
      -- case M: `Nb` originates on a penetrator strand
      have heq := horig_s1 hmC (index_0_positive_originates (by simp [unsTerm, term,
        UTerms.eq_then_sub]) trivial rfl)
      simp at heq
    case ptS.inl =>
      -- case S, the left component: the pair was built by the penetrator
      have hch : ⟪Na ⋅ Nb ⋅ B⟫_(PK A) ⊏ h := by tauto
      exact @penetrator_pair_not_minimal_g (KP_A A) ((Nb : 𝔸) ⊏ ·)
        (¬ ⟪Na ⋅ Nb ⋅ B⟫_(PK A) ⊏ ·) (instDecidablePredNSp A B Na Nb) C hC g h _ hpen' rfl hmC
        ⟨Hand0, Hand3, not_not.mpr hch⟩ (pair_not_regular_NSp_r hC hNSL).1 hmin
    case ptS.inr =>
      -- case S, the right component: the pair was built by the penetrator
      have hcg : ⟪Na ⋅ Nb ⋅ B⟫_(PK A) ⊏ g := by tauto
      exact @penetrator_pair_not_minimal_h (KP_A A) ((Nb : 𝔸) ⊏ ·)
        (¬ ⟪Na ⋅ Nb ⋅ B⟫_(PK A) ⊏ ·) (instDecidablePredNSp A B Na Nb) C hC g h _ hpen' rfl hmC
        ⟨Hand2, Hand4, not_not.mpr hcg⟩ (pair_not_regular_NSp_r hC hNSL).2 hmin
    case ptD =>
      -- case D: decrypting `c` needs the private key of `A`, unknown to the penetrator
      have hk : PK A = k := by tauto
      have hin0 : (⟨(i, [⊖ ↑k⁻¹, ⊖ ⟪h⟫_k, ⊕ h]), 0⟩ : Node Strand) ∈ C :=
        index_lt_strand_implies_is_node_of hC (n' := ⟨_, 2⟩) (by simp) rfl hmC
      exact penetrator_never_learn_secure_decryption_key hC (KP_A A) _ h k (PK A)
        (inv_PK_U_never_originates_regular hNSL A) hpen' rfl hin0
        (by simp [PenetratorKey, KP_A]) hk.symm
  · -- initiator strands: `c` is received at node `1` of an initiator with our parameters
    dsimp only at hrole
    cases hrole with
    | nslInit i hT =>
    have hmpt := minimal_N_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, NSp, strands_simp] at hmpt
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
        simp [Occurs, unsTerm, term, IsPositive])
      simp at heq
  · -- responder strands: `Nb` originates at `m`, which is then `⟨s, 1⟩`, absurd
    exfalso
    dsimp only at hrole
    cases hrole
    have hmpt := minimal_N_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, NSp, strands_simp] at hmpt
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
`injective_agreement_original`). -/
theorem injective_agreement_original (hNaNb : (Na : 𝔸) ≠ Nb)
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

end StrandsLean.Original.NSL.NSLAuthResponder
