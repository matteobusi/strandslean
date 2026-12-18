/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/ns_original/NS_orig_initiator.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.NSOriginal.NSOrigProtocol

@[expose] public section

/-!
# Basic facts about the initiator of the original Needham-Schroeder protocol

Simple facts about an initiator strand `s` of NS whose nodes are all in a bundle `C`: the
terms of its nodes, and the origination of its nonce `Na` at its first node (Lemma 4.3 of
the S&P paper).

## Main definitions

None: this file only states results about definitions of the files it imports.

## Main statements

* `term_of_s0`, `uns_term_of_c`: the terms of the first and second nodes of `s`.
* `Na_originates_in_s0`: `Na` originates at the first node of `s` (Lemma 4.3).
* `originates_Na_implies_s0`, `originates_Na_implies_regular`: if `Na` originates at most
  once in `C`, it originates only at the first node of `s`, so never on a penetrator strand.

## Implementation notes

* The Rocq section hypotheses `s_is_NS_init` and `s_strand_of_C` become the section
  variables `hinit` and `hsC`, explicit arguments of the results that use them.
* The results live in the namespace `NSOriginal.Initiator`: Rocq never imports the
  initiator and responder files together, and both define `uns_term_of_c`.
* Rocq's `Property` is `theorem`. The local `Hint Rewrite term_of_s0 uns_term_of_c` is
  dropped: the lemmas need the hypothesis `hinit`, so they cannot be global `simp`
  lemmas, and no proof below rewrites with them.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Section 4.
* Rocq: `Original/Examples/ns_original/NS_orig_initiator.v`.
-/

namespace StrandsLean.Original.NSOriginal

open Node Bundle

namespace Initiator

section initiator_guarantees

variable {s : Strand} {A B Na Nb : T} {Tname : T → Prop} {C : Bundle Strand}
variable (hinit : NSInitiatorStrand Tname A B Na Nb s) (hsC : IsStrandOf s C)

/-! A few easy/trivial facts. -/

include hinit in
/-- The first node of `s` sends `⟪Na ⋅ A⟫_(PK B)` (Rocq `term_of_s0`). -/
theorem term_of_s0 : term (⟨s, 0⟩ : Node Strand) = ⊕ ⟪Na ⋅ A⟫_(PK B) := by
  cases hinit; rfl

include hinit in
/-- The second node of `s` receives `⟪Na ⋅ Nb⟫_(PK A)` (Rocq `uns_term_of_c`). -/
theorem uns_term_of_c : unsTerm (⟨s, 1⟩ : Node Strand) = ⟪Na ⋅ Nb⟫_(PK A) := by
  cases hinit; rfl

include hinit in
/-- Lemma 4.3 of the S&P paper: `Na` originates at the first node of `s`
(Rocq `Na_originates_in_s0`). -/
theorem Na_originates_in_s0 : Originates (Na : 𝔸) ⟨s, 0⟩ := by
  cases hinit
  exact mpti_then_originates (by simp [Mpti, SignedTerm.IsPositive])

-- the Rocq name is kept for grep-ability, despite its `__`
set_option linter.style.nameCheck false in
/-- If a strand has the trace `[⊕ t]` and `Na ⊏ t`, then `Na` originates at its only node
(Rocq `Na_originates_in_n__20`). -/
theorem Na_originates_in_n__20 (t : 𝔸) (n₂ : Node Strand) (hsub : (Na : 𝔸) ⊏ t)
    (htr : [⊕ t] = tr n₂.strand) : Originates (Na : 𝔸) ⟨n₂.strand, 0⟩ := by
  apply mpti_then_originates
  rw [← htr]
  simpa [Mpti, SignedTerm.IsPositive] using hsub

include hinit hsC in
/-- The first node of `s` is a node of `C` (Rocq `is_node_of_s0_C`). -/
theorem is_node_of_s0_C : (⟨s, 0⟩ : Node Strand) ∈ C :=
  hsC _ rfl (by cases hinit; simp)

include hinit hsC in
/-- If `Na` originates at most once in `C`, it originates only at the first node of `s`
(Rocq `originates_Na_implies_s0`). -/
theorem originates_Na_implies_s0 (hNa : OriginatesAtMostOnceIn C (Na : 𝔸))
    (n : Node Strand) (hn : n ∈ C) (horig : Originates (Na : 𝔸) n) : n = ⟨s, 0⟩ :=
  hNa _ _ hn (is_node_of_s0_C hinit hsC) horig (Na_originates_in_s0 hinit)

include hinit hsC in
/-- If `Na` originates at most once in `C`, it never originates on a penetrator strand
(Rocq `originates_Na_implies_regular`). -/
theorem originates_Na_implies_regular (KP : K → Prop)
    (hNa : OriginatesAtMostOnceIn C (Na : 𝔸)) (n : Node Strand) (hn : n ∈ C)
    (horig : Originates (Na : 𝔸) n) : ¬ PenetratorStrand KP n.strand := by
  rw [originates_Na_implies_s0 hinit hsC hNa n hn horig]
  -- `s` is an initiator strand, and no penetrator trace has its form
  cases hinit
  intro hp
  cases hp

end initiator_guarantees

end Initiator

end StrandsLean.Original.NSOriginal
