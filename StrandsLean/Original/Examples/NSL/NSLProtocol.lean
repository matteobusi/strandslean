/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/nsl/NSL_protocol.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances
public import StrandsLean.Original.Instances.Penetrator

@[expose] public section

/-!
# The Needham-Schroeder-Lowe protocol

The roles of the Needham-Schroeder-Lowe (NSL) public key protocol and its strand space:

```
A → B : ⟪Na ⋅ A⟫_(PK B)
B → A : ⟪Na ⋅ Nb ⋅ B⟫_(PK A)
A → B : ⟪Nb⟫_(PK B)
```

As in the original strand spaces paper, some texts are principals' names: the
predicate `Tname` says which, and the roles require the names to satisfy it and the
nonce the principal generates not to.

## Main definitions

* `NSLInitiatorStrand Tname A B Na Nb`, `NSLResponderStrand Tname A B Na Nb`: the
  initiator and responder strands (Rocq `NSL_initiator_strand`, `NSL_responder_strand`).
* `NSLStrandSpace Tname KP`: the NSL strand space, made of penetrator strands (for the
  penetrator keys `KP`) and of initiator and responder strands for all participants and
  nonces (Rocq `NSL_StrandSpace`).

## Main statements

* `disjoint_regular_strands`, `disjoint_regular_penetrator_strands`: a strand is
  classified as initiator, responder or penetrator strand by the form of its trace.
* `inv_PK_U_never_originates_regular`: private keys never originate on regular strands.

## Implementation notes

* The Rocq section variable `Tname` is an explicit first argument of every definition,
  and `K__P` is written `KP`, as in `Penetrator.lean`.
* Constructors: `NSL_Init ↦ NSLInitiatorStrand.nslInit`,
  `NSL_Resp ↦ NSLResponderStrand.nslResp`, `NSLSS_Pen ↦ NSLStrandSpace.pen`,
  `NSLSS_Init ↦ NSLStrandSpace.init`, `NSLSS_Resp ↦ NSLStrandSpace.resp`. The role
  parameters of `init`/`resp` are implicit, as with Rocq's `Set Implicit Arguments`.
* Rocq's `$t`/`#k` are coercions (`↑t`, `↑k`), `⟨m⟩_k` is written `⟪m⟫_k`.
* Rocq's `⋅` associates to the left (`$Na ⋅ $Nb ⋅ $B` is `($Na ⋅ $Nb) ⋅ $B`), and so does
  the Lean notation of `UTerms.lean` (`infixl`): `⟪Na ⋅ Nb ⋅ B⟫_(PK A)` is the very same
  term as in Rocq.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998.
* G. Lowe, *Breaking and fixing the Needham-Schroeder public-key protocol using FDR*,
  TACAS 1996.
* Rocq: `Original/Examples/nsl/NSL_protocol.v`.
-/

namespace StrandsLean.Original.NSL

open Node Bundle

section NSL

/-- The initiator strands of NSL: `A` sends `⟪Na ⋅ A⟫_(PK B)`, receives
`⟪Na ⋅ Nb ⋅ B⟫_(PK A)` and sends `⟪Nb⟫_(PK B)`; `A` and `B` are names and `Na` is not
(Rocq `NSL_initiator_strand`). -/
inductive NSLInitiatorStrand (Tname : T → Prop) (A B Na Nb : T) : Strand → Prop
  /-- Rocq `NSL_Init`. -/
  | nslInit (i : ℕ) : Tname A ∧ Tname B ∧ ¬ Tname Na →
      NSLInitiatorStrand Tname A B Na Nb
        (i, [⊕ ⟪Na ⋅ A⟫_(PK B), ⊖ ⟪Na ⋅ Nb ⋅ B⟫_(PK A), ⊕ ⟪Nb⟫_(PK B)])

/-- The responder strands of NSL: `B` receives `⟪Na ⋅ A⟫_(PK B)`, sends
`⟪Na ⋅ Nb ⋅ B⟫_(PK A)` and receives `⟪Nb⟫_(PK B)`; `A` and `B` are names and `Nb` is not
(Rocq `NSL_responder_strand`). -/
inductive NSLResponderStrand (Tname : T → Prop) (A B Na Nb : T) : Strand → Prop
  /-- Rocq `NSL_Resp`. -/
  | nslResp (i : ℕ) : Tname A ∧ Tname B ∧ ¬ Tname Nb →
      NSLResponderStrand Tname A B Na Nb
        (i, [⊖ ⟪Na ⋅ A⟫_(PK B), ⊕ ⟪Na ⋅ Nb ⋅ B⟫_(PK A), ⊖ ⟪Nb⟫_(PK B)])

/-- The NSL strand space, parameterized over the penetrator keys `KP`: penetrator strands
and initiator and responder strands, quantified over all possible participants and
nonces (Rocq `NSL_StrandSpace`). -/
inductive NSLStrandSpace (Tname : T → Prop) (KP : K → Prop) : Strand → Prop
  /-- Penetrator strands (Rocq `NSLSS_Pen`). -/
  | pen {s : Strand} : PenetratorStrand KP s → NSLStrandSpace Tname KP s
  /-- Initiator strands (Rocq `NSLSS_Init`). -/
  | init {A B Na Nb : T} {s : Strand} : NSLInitiatorStrand Tname A B Na Nb s →
      NSLStrandSpace Tname KP s
  /-- Responder strands (Rocq `NSLSS_Resp`). -/
  | resp {A B Na Nb : T} {s : Strand} : NSLResponderStrand Tname A B Na Nb s →
      NSLStrandSpace Tname KP s

/-! From the paper: "Note that given any strand `s` in `Σ`, we can uniquely classify it as
a penetrator strand, an initiator's strand, or a respondent's strand just by the form of
its trace." -/

variable (Tname : T → Prop) (A B Na Nb : T) (s : Strand) (KP : K → Prop)

/-- No strand is both an initiator and a responder strand (Rocq
`disjoint_regular_strands`). -/
theorem disjoint_regular_strands :
    ¬ (NSLInitiatorStrand Tname A B Na Nb s ∧ NSLResponderStrand Tname A B Na Nb s) := by
  rintro ⟨hi, hr⟩
  -- the first nodes have opposite signs
  cases hi; cases hr

/-- No regular strand is a penetrator strand (Rocq
`disjoint_regular_penetrator_strands`). -/
theorem disjoint_regular_penetrator_strands :
    ¬ ((NSLInitiatorStrand Tname A B Na Nb s ∨ NSLResponderStrand Tname A B Na Nb s) ∧
      PenetratorStrand KP s) := by
  -- every penetrator trace differs from the regular ones in its length or its signs
  rintro ⟨hi | hr, hp⟩
  · cases hi; cases hp
  · cases hr; cases hp

/-- In a bundle of the NSL strand space, private keys never originate on regular strands
(Rocq `inv_PK_U_never_originates_regular`). -/
theorem inv_PK_U_never_originates_regular {Tname : T → Prop} {KP : K → Prop}
    {C : Bundle Strand} (hNSL : BundleInSS C (NSLStrandSpace Tname KP)) (U : T) :
    NeverOriginatesRegular KP (PK U)⁻¹ C := by
  intro n hn horig
  unfold PenetratorNode
  obtain ⟨s, j⟩ := n
  -- a penetrator strand is fine; a regular trace contains no key in clear
  rcases hNSL _ hn with hpen | hrole | hrole
  · exact hpen
  all_goals
    dsimp only at hrole
    cases hrole
    have hm := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hm
    simplify_prop in hm

end NSL

end StrandsLean.Original.NSL
