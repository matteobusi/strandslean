/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/nsl/NSL_initiator.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.NSL.NSLProtocol

@[expose] public section

/-!
# Basic facts about the NSL initiator

Easy facts about an initiator strand `s` of NSL, with parameters `A`, `B`, `Na`, `Nb`,
all of whose nodes are in the bundle `C`: its terms, and the origination of its nonce
`Na` at its first node.

## Main definitions

None: this file only states results about definitions of the files it imports.

## Main statements

* `term_of_s0`, `uns_term_of_c`: the terms of the first two nodes of `s`.
* `Na_originates_in_s0`: `Na` originates at `⟨s, 0⟩` (Lemma 4.3 of [S&P'98]).
* `originates_Na_implies_s0`, `originates_Na_implies_regular`: if `Na` originates at most
  once in `C`, it only originates at `⟨s, 0⟩`, which is not a penetrator node.

## Implementation notes

* The Rocq section variables `s A B Na Nb Tname C` are implicit, the section hypotheses
  `s_is_NSL_init`, `s_strand_of_C` are explicit hypotheses `hs`, `hsC`, as with Rocq's
  `Set Implicit Arguments`.
* The declarations live in the namespace `NSLInitiator` (Rocq module `NSL_initiator`), as
  `NSLResponder` declares the same names.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Section 4.
* Rocq: `Original/Examples/nsl/NSL_initiator.v`.
-/

namespace StrandsLean.Original.NSL.NSLInitiator

open Node Bundle

variable {s : Strand} {A B Na Nb : T} {Tname : T → Prop} {C : Bundle Strand}

section InitiatorGuarantees

variable (hs : NSLInitiatorStrand Tname A B Na Nb s)
include hs

/-- The first term of `s` (Rocq `term_of_s0`). -/
theorem term_of_s0 : term (⟨s, 0⟩ : Node Strand) = ⊕ ⟪Na ⋅ A⟫_(PK B) := by
  cases hs; rfl

/-- The second term of `s`, without sign (Rocq `uns_term_of_c`). -/
theorem uns_term_of_c : unsTerm (⟨s, 1⟩ : Node Strand) = ⟪Na ⋅ Nb ⋅ B⟫_(PK A) := by
  cases hs; rfl

/-- `Na` originates at the first node of `s` (Lemma 4.3 of [S&P'98], Rocq
`Na_originates_in_s0`). -/
theorem Na_originates_in_s0 : Originates (Na : 𝔸) (⟨s, 0⟩ : Node Strand) := by
  cases hs
  exact index_0_positive_originates (by simp [unsTerm, term, eq_then_sub]) trivial rfl

end InitiatorGuarantees

-- the Rocq name is kept for grep-ability
set_option linter.style.nameCheck false in
/-- A nonce sent alone on a strand `[⊕ t]` with `Na ⊏ t` originates there (Rocq
`Na_originates_in_n__20`). -/
theorem Na_originates_in_n__20 (Na : T) {t : 𝔸} (n₂ : Node Strand) (hsub : (Na : 𝔸) ⊏ t)
    (htr : [⊕ t] = tr n₂.strand) : Originates (Na : 𝔸) (⟨n₂.strand, 0⟩ : Node Strand) :=
  index_0_positive_originates (by simp [unsTerm, term, ← htr, hsub])
    (by simp [IsPositive, term, ← htr]) rfl

section InitiatorGuarantees

variable (hs : NSLInitiatorStrand Tname A B Na Nb s) (hsC : IsStrandOf s C)
include hs hsC

/-- If `Na` originates at most once in `C`, it only originates at the first node of `s`
(Rocq `originates_Na_implies_s0`). -/
theorem originates_Na_implies_s0 (hamo : OriginatesAtMostOnceIn C (Na : 𝔸)) {n : Node Strand}
    (hn : n ∈ C) (ho : Originates (Na : 𝔸) n) : n = ⟨s, 0⟩ := by
  have hn0 : (⟨s, 0⟩ : Node Strand) ∈ C := hsC _ rfl (by cases hs; simp)
  exact hamo _ _ hn hn0 ho (Na_originates_in_s0 hs)

/-- If `Na` originates at most once in `C`, it never originates on a penetrator strand
(Rocq `originates_Na_implies_regular`). -/
theorem originates_Na_implies_regular (KP : K → Prop)
    (hamo : OriginatesAtMostOnceIn C (Na : 𝔸)) {n : Node Strand} (hn : n ∈ C)
    (ho : Originates (Na : 𝔸) n) : ¬ PenetratorStrand KP n.strand := by
  rw [originates_Na_implies_s0 hs hsC hamo hn ho]
  -- `s` is an initiator strand, whose trace is not a penetrator trace
  exact fun hp ↦ disjoint_regular_penetrator_strands Tname A B Na Nb s KP ⟨.inl hs, hp⟩

end InitiatorGuarantees

end StrandsLean.Original.NSL.NSLInitiator
