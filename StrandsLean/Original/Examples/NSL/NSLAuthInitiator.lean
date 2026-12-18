/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/nsl/NSL_auth_initiator.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.NSL.NSLResponder
public import StrandsLean.Original.Examples.NSL.NSLSecrecyInitiatorSimple

@[expose] public section

/-!
# NSL: authentication guarantee for the initiator

If `s` is an initiator strand of NSL with parameters `A`, `B`, `Na`, `Nb` in a bundle `C`
of the NSL strand space where the penetrator does not know the private keys of `A` and
`B`, and `Na` originates at most once in `C`, then a responder strand with the same
parameters has sent the second message of `s` (agreement), and `s` is the only initiator
strand of `C` with nonce `Na` (injectivity).

As in the paper, the proof relies on the secrecy of the nonce `Na`
(`NSLSecrecyInitiatorSimple.initiator_secrecy`): the technique differs from the
responder's authentication.

## Main definitions

* `KP_AB A B`: the penetrator keys, all but the private keys of `A` and `B`
  (Rocq `K__P_AB`).
* `NSp A B Na Nb`, `ns`: the terms containing the second message
  `c = ⟪Na ⋅ Nb ⋅ B⟫_(PK A)`, and the nodes of `C` with such a term (set `S` of Lemma 4.4
  of [S&P'98]; Rocq `NSp`, `NS`).

## Main statements

* `NS_non_empty`, `NS_has_minimal`: `ns` has a minimal node.
* `noninjective_agreement`: Proposition 4.2 of [S&P'98].
* `injective_agreement_orig`: injective agreement as in the original paper.
* `injectivity`, `injective_agreement`: injective agreement with no extra hypotheses.

## Implementation notes

* The Rocq section variables are implicit, the section hypotheses `s_is_NSL_init`,
  `s_strand_of_C`, `C_is_bundle`, `C_is_NSL` are the explicit hypotheses `hs`, `hsC`,
  `hC`, `hNSL`, in this order.
* `NS_has_minimal` is a theorem (a Rocq `Definition` of a proof).
* `noninjective_agreement` and `injective_agreement` keep the Rocq statement
  `∀ i, i < 2 → ⟨s, i⟩ ∈ C` for the responder strand.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Section 4.
* Rocq: `Original/Examples/nsl/NSL_auth_initiator.v`.
-/

namespace StrandsLean.Original.NSL.NSLAuthInitiator

open Node Bundle NSLInitiator

/-- The penetrator knows all keys but the private keys of `A` and `B` (Rocq `K__P_AB`). -/
def KP_AB (A B : T) (k : K) : Prop := k ≠ (PK A)⁻¹ ∧ k ≠ (PK B)⁻¹

/-- The terms containing the second message `c = ⟪Na ⋅ Nb ⋅ B⟫_(PK A)` (Rocq `NSp`). -/
def NSp (A B Na Nb : T) (t : 𝔸) : Prop := ⟪Na ⋅ Nb ⋅ B⟫_(PK A) ⊏ t

/-- `NSp` is decidable (Rocq `NSp_dec`). -/
instance instDecidablePredNSp (A B Na Nb : T) : DecidablePred (NSp A B Na Nb) := fun t ↦
  inferInstanceAs (Decidable (_ ⊏ t))

/-- The nodes of `C` whose term contains `c` (set `S` of Lemma 4.4 of [S&P'98], Rocq
`NS`). -/
abbrev ns (A B Na Nb : T) (C : Bundle Strand) : List (Node Strand) :=
  nodesWith (NSp A B Na Nb) C

/-- Membership in `ns` (Rocq `NS_iff_inC_NSp`). -/
theorem NS_iff_inC_NSp {A B Na Nb : T} {C : Bundle Strand} {n : Node Strand} :
    n ∈ ns A B Na Nb C ↔ n ∈ C ∧ NSp A B Na Nb (unsTerm n) :=
  N_iff_inC_p

variable {s : Strand} {A B Na Nb : T} {Tname : T → Prop} {C : Bundle Strand}

section AuthInitiatorGuarantee

variable (hs : NSLInitiatorStrand Tname A B Na Nb s) (hsC : IsStrandOf s C) (hC : IsBundle C)
  (hNSL : BundleInSS C (NSLStrandSpace Tname (KP_AB A B)))

include hs hsC in
/-- The second node of `s` is in `ns`, which is therefore nonempty (first part of
Lemma 4.4 of [S&P'98], Rocq `NS_non_empty`). -/
theorem NS_non_empty : ns A B Na Nb C ≠ [] := by
  have hin : (⟨s, 1⟩ : Node Strand) ∈ ns A B Na Nb C := by
    refine NS_iff_inC_NSp.mpr ⟨hsC _ rfl (by cases hs; simp), ?_⟩
    rw [uns_term_of_c hs]
    exact UTerms.eq_then_sub _
  exact List.ne_nil_of_mem hin

include hs hsC hC in
/-- `ns` has a minimal node (Rocq `NS_has_minimal`). -/
theorem NS_has_minimal : ∃ m ∈ ns A B Na Nb C, IsMinimal (BundleLe C.edges) m (ns A B Na Nb C) :=
  exists_minimal_bundle hC (NS_non_empty hs hsC)

-- the closing tactics are shared by goals on which they behave differently
set_option linter.unusedTactic false in
include hs hsC hC hNSL in
/-- Non-injective agreement: a responder strand with the same parameters as `s` has sent
the second message of `s` (Proposition 4.2 of [S&P'98], Rocq
`noninjective_agreement`). -/
theorem noninjective_agreement (hamo : OriginatesAtMostOnceIn C (Na : 𝔸)) :
    ∃ s' : Strand, NSLResponderStrand Tname A B Na Nb s' ∧ ∀ i, i < 2 → ⟨s', i⟩ ∈ C := by
  obtain ⟨⟨sm, j⟩, hin, hmin⟩ := NS_has_minimal hs hsC hC
  have hmC := (NS_iff_inC_NSp.mp hin).1
  rcases hNSL _ hmC with hpen | hrole | hrole
  · -- penetrator strands: only case E survives, where the penetrator has `Na` in clear
    dsimp only at hpen
    cases hpen with
    | ptM t i => ?_ | ptF g i => ?_ | ptT g i => ?_ | ptC g h i => ?_ | ptS g h i => ?_
    | ptK k hk i => ?_ | ptE k h i => ?_ | ptD k h i => ?_
    all_goals
      have hmpt := minimal_N_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, NSp, strands_simp] at hmpt
      simplify_prop in hmpt using decidability
    -- the penetrator received `Na ⋅ Nb ⋅ B` at node `1`, against the secrecy of `Na`
    have h1 : (⟨(i, [⊖ ↑(PK A), ⊖ ↑Na ⋅ ↑Nb ⋅ ↑B, ⊕ ⟪↑Na ⋅ ↑Nb ⋅ ↑B⟫_(PK A)]), 1⟩ :
        Node Strand) ∈ C := index_lt_strand_implies_is_node_of hC (n' := ⟨_, 2⟩) (by simp) rfl hmC
    have hsec := NSLSecrecyInitiatorSimple.initiator_secrecy hs hsC hC hNSL hamo _ h1
      (by simp [unsTerm, term, UTerms.eq_then_sub])
    simp [unsTerm, term, NSLSecrecyInitiatorSimple.Protected] at hsec
  · -- initiator strands do not emit `c`
    dsimp only at hrole
    cases hrole
    have hmpt := minimal_N_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, NSp, strands_simp] at hmpt
    simplify_prop in hmpt
  · -- responder strands: `c` is emitted at node `1` of a responder with our parameters
    dsimp only at hrole
    cases hrole with
    | nslResp i hT =>
    have hmpt := minimal_N_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, NSp, strands_simp] at hmpt
    simplify_prop in hmpt
    refine ⟨_, .nslResp i hT, fun i' hi' ↦ ?_⟩
    rcases (by omega : i' = 0 ∨ i' = 1) with rfl | rfl
    · exact index_lt_strand_implies_is_node_of hC (n' := ⟨_, 1⟩) (by simp) rfl hmC
    · exact hmC

include hs hsC in
/-- Injectivity: `s` is the only initiator strand of `C` with nonce `Na`, whatever its
other parameters (Rocq `injectivity`). -/
theorem injectivity (hamo : OriginatesAtMostOnceIn C (Na : 𝔸)) (U U' Nb' : T) (s' : Strand)
    (hs'C : IsStrandOf s' C) (hs' : NSLInitiatorStrand Tname U U' Na Nb' s') : s' = s := by
  -- `Na` originates at the first node of both strands
  have h0 : (⟨s, 0⟩ : Node Strand) ∈ C := hsC _ rfl (by cases hs; simp)
  have h0' : (⟨s', 0⟩ : Node Strand) ∈ C := hs'C _ rfl (by cases hs'; simp)
  have := hamo _ _ h0' h0 (Na_originates_in_s0 hs') (Na_originates_in_s0 hs)
  simpa using this

include hs hsC hC hNSL in
/-- Injective agreement as in the original strand spaces paper, for the responder:
exactly one responder strand with our parameters has its first two nodes in `C`
(Rocq `injective_agreement_orig`). -/
theorem injective_agreement_orig (hNaNb : (Na : 𝔸) ≠ Nb)
    (hamoNa : OriginatesAtMostOnceIn C (Na : 𝔸)) (hamoNb : OriginatesAtMostOnceIn C (Nb : 𝔸)) :
    ∃! s' : Strand, NSLResponderStrand Tname A B Na Nb s' ∧ ∀ i, i < 2 → ⟨s', i⟩ ∈ C := by
  obtain ⟨s₀, hs₀, hs₀C⟩ := noninjective_agreement hs hsC hC hNSL hamoNa
  refine ⟨s₀, ⟨hs₀, hs₀C⟩, fun s' ⟨hs', hs'C⟩ ↦ ?_⟩
  -- `Nb` originates at the second node of both strands
  have := hamoNb _ _ (hs'C 1 (by omega)) (hs₀C 1 (by omega))
    (NSLResponder.Nb_originates_in_c hs' hNaNb) (NSLResponder.Nb_originates_in_c hs₀ hNaNb)
  simpa using this

include hs hsC hC hNSL in
/-- Injective agreement: non-injective agreement and injectivity
(Rocq `injective_agreement`). -/
theorem injective_agreement (hamo : OriginatesAtMostOnceIn C (Na : 𝔸)) :
    (∃ s' : Strand, NSLResponderStrand Tname A B Na Nb s' ∧ ∀ i, i < 2 → ⟨s', i⟩ ∈ C) ∧
    (∀ s', IsStrandOf s' C → NSLInitiatorStrand Tname A B Na Nb s' → s' = s) :=
  ⟨noninjective_agreement hs hsC hC hNSL hamo, fun s' hs'C hs' ↦
    injectivity hs hsC hamo A B Nb s' hs'C hs'⟩

end AuthInitiatorGuarantee

end StrandsLean.Original.NSL.NSLAuthInitiator
