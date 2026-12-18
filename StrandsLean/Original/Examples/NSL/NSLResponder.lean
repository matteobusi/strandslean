/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/nsl/NSL_responder.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.NSL.NSLProtocol

@[expose] public section

/-!
# Basic facts about the NSL responder

Easy facts about a responder strand `s` of NSL, with parameters `A`, `B`, `Na`, `Nb`,
all of whose nodes are in the bundle `C`: its terms, and the origination of its nonce
`Nb` at its second node.

## Main definitions

None: this file only states results about definitions of the files it imports.

## Main statements

* `term_of_c`, `uns_term_of_c`: the term of the second node of `s`.
* `Nb_originates_in_c`: if `Na ≠ Nb`, `Nb` originates at `⟨s, 1⟩` (Lemma 4.3 of [S&P'98]).
* `originates_Nb_implies_c`, `originates_Nb_implies_regular`: if moreover `Nb` originates
  at most once in `C`, it only originates at `⟨s, 1⟩`, which is not a penetrator node.

## Implementation notes

* The Rocq section variables `s A B Na Nb Tname C` are implicit, the section hypotheses
  `s_is_NSL_resp`, `s_strand_of_C` are explicit hypotheses `hs`, `hsC`, as with Rocq's
  `Set Implicit Arguments`.
* The declarations live in the namespace `NSLResponder` (Rocq module `NSL_responder`), as
  `NSLInitiator` declares the same names.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Section 4.
* Rocq: `Original/Examples/nsl/NSL_responder.v`.
-/

namespace StrandsLean.Original.NSL.NSLResponder

open Node Bundle

variable {s : Strand} {A B Na Nb : T} {Tname : T → Prop} {C : Bundle Strand}

section ResponderGuarantees

variable (hs : NSLResponderStrand Tname A B Na Nb s)
include hs

/-- The second term of `s` (Rocq `term_of_c`). -/
theorem term_of_c : term (⟨s, 1⟩ : Node Strand) = ⊕ ⟪Na ⋅ Nb ⋅ B⟫_(PK A) := by
  cases hs; rfl

/-- The second term of `s`, without sign (Rocq `uns_term_of_c`). -/
theorem uns_term_of_c : unsTerm (⟨s, 1⟩ : Node Strand) = ⟪Na ⋅ Nb ⋅ B⟫_(PK A) := by
  cases hs; rfl

/-- If the nonces differ, `Nb` originates at the second node of `s` (Lemma 4.3 of
[S&P'98], Rocq `Nb_originates_in_c`). -/
theorem Nb_originates_in_c (hNaNb : (Na : 𝔸) ≠ Nb) :
    Originates (Nb : 𝔸) (⟨s, 1⟩ : Node Strand) := by
  obtain ⟨i, hT⟩ := hs
  rw [originates_iff_forall_lt]
  refine ⟨trivial, by simp [Occurs, unsTerm, term, eq_then_sub], fun j hj ↦ ?_⟩
  -- the only earlier node is the first one, which does not contain `Nb`
  obtain rfl : j = 0 := by simpa using hj
  simp only [Occurs, unsTerm, term, strands_simp, UTerms.subterm_encr, UTerms.subterm_join,
    UTerms.subterm_text, reduceCtorEq, false_or, not_or]
  -- `Nb = A` would make `Nb` a name: impossible for the responder's nonce
  exact ⟨fun h ↦ hNaNb h.symm, fun h ↦ hT.2.2 (UTerms.𝔸.text.inj h ▸ hT.1)⟩

end ResponderGuarantees

-- the Rocq name is kept for grep-ability
set_option linter.style.nameCheck false in
/-- A nonce sent alone on a strand `[⊕ t]` with `Nb ⊏ t` originates there (Rocq
`Nb_originates_in_n__20`). -/
theorem Nb_originates_in_n__20 (Nb : T) {t : 𝔸} (n₂ : Node Strand) (hsub : (Nb : 𝔸) ⊏ t)
    (htr : [⊕ t] = tr n₂.strand) : Originates (Nb : 𝔸) (⟨n₂.strand, 0⟩ : Node Strand) :=
  index_0_positive_originates (by simp [unsTerm, term, ← htr, hsub])
    (by simp [IsPositive, term, ← htr]) rfl

section ResponderGuarantees

variable (hs : NSLResponderStrand Tname A B Na Nb s) (hsC : IsStrandOf s C)
include hs hsC

/-- If the nonces differ and `Nb` originates at most once in `C`, it only originates at
the second node of `s` (Rocq `originates_Nb_implies_c`). -/
theorem originates_Nb_implies_c (hNaNb : (Na : 𝔸) ≠ Nb)
    (hamo : OriginatesAtMostOnceIn C (Nb : 𝔸)) {n : Node Strand} (hn : n ∈ C)
    (ho : Originates (Nb : 𝔸) n) : n = ⟨s, 1⟩ := by
  have hn1 : (⟨s, 1⟩ : Node Strand) ∈ C := hsC _ rfl (by cases hs; simp)
  exact hamo _ _ hn hn1 ho (Nb_originates_in_c hs hNaNb)

/-- If the nonces differ and `Nb` originates at most once in `C`, it never originates on a
penetrator strand (Rocq `originates_Nb_implies_regular`). -/
theorem originates_Nb_implies_regular (KP : K → Prop) (hNaNb : (Na : 𝔸) ≠ Nb)
    (hamo : OriginatesAtMostOnceIn C (Nb : 𝔸)) {n : Node Strand} (hn : n ∈ C)
    (ho : Originates (Nb : 𝔸) n) : ¬ PenetratorStrand KP n.strand := by
  rw [originates_Nb_implies_c hs hsC hNaNb hamo hn ho]
  -- `s` is a responder strand, whose trace is not a penetrator trace
  exact fun hp ↦ disjoint_regular_penetrator_strands Tname A B Na Nb s KP ⟨.inr hs, hp⟩

end ResponderGuarantees

end StrandsLean.Original.NSL.NSLResponder
