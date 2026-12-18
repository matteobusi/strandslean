/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/ns_original/NS_orig_responder.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.NSOriginal.NSOrigProtocol

@[expose] public section

/-!
# Basic facts about the responder of the original Needham-Schroeder protocol

Simple facts about a responder strand `s` of NS whose nodes are all in a bundle `C`: the
terms of its nodes, and the origination of its nonce `Nb` at its second node (Lemma 4.3
of the S&P paper).

## Main definitions

None: this file only states results about definitions of the files it imports.

## Main statements

* `term_of_c`, `uns_term_of_c`: the term of the second node of `s`.
* `Nb_originates_in_c`: `Nb` originates at the second node of `s` (Lemma 4.3).
* `originates_Nb_implies_c`, `originates_Nb_implies_regular`: if `Nb` originates at most
  once in `C`, it originates only at the second node of `s`, so never on a penetrator
  strand.

## Implementation notes

* The Rocq section hypotheses `s_is_NS_resp` and `s_strand_of_C` become the section
  variables `hresp` and `hsC`, explicit arguments of the results that use them.
* The results live in the namespace `NSOriginal.Responder`: Rocq never imports the
  initiator and responder files together, and both define `uns_term_of_c`.
* Rocq's `Property` is `theorem`. The local `Hint Rewrite term_of_c uns_term_of_c` is
  dropped: the lemmas need the hypothesis `hresp`, so they cannot be global `simp`
  lemmas, and no proof below rewrites with them.
* As in Rocq, `Nb_originates_in_c` assumes `Na ≠ Nb`, so that `Nb` does not occur in
  the first message `⟪Na ⋅ A⟫_(PK B)`; that `Nb ≠ A` follows from the role premises
  `Tname A` and `¬ Tname Nb`.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Section 4.
* Rocq: `Original/Examples/ns_original/NS_orig_responder.v`.
-/

namespace StrandsLean.Original.NSOriginal

open Node Bundle

namespace Responder

section responder_guarantees

variable {s : Strand} {A B Na Nb : T} {Tname : T → Prop} {C : Bundle Strand}
variable (hresp : NSResponderStrand Tname A B Na Nb s) (hsC : IsStrandOf s C)

/-! A few easy/trivial facts. -/

include hresp in
/-- The second node of `s` sends `⟪Na ⋅ Nb⟫_(PK A)` (Rocq `term_of_c`). -/
theorem term_of_c : term (⟨s, 1⟩ : Node Strand) = ⊕ ⟪Na ⋅ Nb⟫_(PK A) := by
  cases hresp; rfl

include hresp in
/-- The unsigned term of the second node of `s` is `⟪Na ⋅ Nb⟫_(PK A)`
(Rocq `uns_term_of_c`). -/
theorem uns_term_of_c : unsTerm (⟨s, 1⟩ : Node Strand) = ⟪Na ⋅ Nb⟫_(PK A) := by
  cases hresp; rfl

include hresp in
/-- Lemma 4.3 of the S&P paper: `Nb` originates at the second node of `s`
(Rocq `Nb_originates_in_c`). -/
theorem Nb_originates_in_c (hdiff : (Na : 𝔸) ≠ Nb) : Originates (Nb : 𝔸) ⟨s, 1⟩ := by
  obtain ⟨i, hA, -, hNb⟩ := hresp
  apply mpti_then_originates
  simp only [Mpti, strands_simp, SignedTerm.IsPositive]
  simplify_prop in |- *

-- the Rocq name is kept for grep-ability, despite its `__`
set_option linter.style.nameCheck false in
/-- If a strand has the trace `[⊕ t]` and `Nb ⊏ t`, then `Nb` originates at its only node
(Rocq `Nb_originates_in_n__20`). -/
theorem Nb_originates_in_n__20 (t : 𝔸) (n₂ : Node Strand) (hsub : (Nb : 𝔸) ⊏ t)
    (htr : [⊕ t] = tr n₂.strand) : Originates (Nb : 𝔸) ⟨n₂.strand, 0⟩ := by
  apply mpti_then_originates
  rw [← htr]
  simpa [Mpti, SignedTerm.IsPositive] using hsub

include hresp hsC in
/-- The second node of `s` is a node of `C` (Rocq `is_node_of_s1_C`). -/
theorem is_node_of_s1_C : (⟨s, 1⟩ : Node Strand) ∈ C :=
  hsC _ rfl (by cases hresp; simp)

include hresp hsC in
/-- If `Nb` originates at most once in `C`, it originates only at the second node of `s`
(Rocq `originates_Nb_implies_c`). -/
theorem originates_Nb_implies_c (hdiff : (Na : 𝔸) ≠ Nb)
    (hNb : OriginatesAtMostOnceIn C (Nb : 𝔸)) (n : Node Strand) (hn : n ∈ C)
    (horig : Originates (Nb : 𝔸) n) : n = ⟨s, 1⟩ :=
  hNb _ _ hn (is_node_of_s1_C hresp hsC) horig (Nb_originates_in_c hresp hdiff)

include hresp hsC in
/-- If `Nb` originates at most once in `C`, it never originates on a penetrator strand
(Rocq `originates_Nb_implies_regular`). -/
theorem originates_Nb_implies_regular (KP : K → Prop) (hdiff : (Na : 𝔸) ≠ Nb)
    (hNb : OriginatesAtMostOnceIn C (Nb : 𝔸)) (n : Node Strand) (hn : n ∈ C)
    (horig : Originates (Nb : 𝔸) n) : ¬ PenetratorStrand KP n.strand := by
  rw [originates_Nb_implies_c hresp hsC hdiff hNb n hn horig]
  -- `s` is a responder strand, and no penetrator trace has its form
  cases hresp
  intro hp
  cases hp

end responder_guarantees

end Responder

end StrandsLean.Original.NSOriginal
