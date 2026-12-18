/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/ns_original/NS_orig_protocol.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances
public import StrandsLean.Original.Instances.Penetrator

@[expose] public section

/-!
# The original Needham-Schroeder protocol

The roles of the original Needham-Schroeder (NS) public key protocol and its strand space:

```
A → B : ⟪Na ⋅ A⟫_(PK B)
B → A : ⟪Na ⋅ Nb⟫_(PK A)
A → B : ⟪Nb⟫_(PK B)
```

This is the Needham-Schroeder-Lowe protocol (`NSL/NSLProtocol.lean`) without Lowe's fix:
the second message does not mention the responder `B`, which allows Lowe's
man-in-the-middle attack (see `NSOrigAuthResponderSimple.lean`).

As in the original strand spaces paper, some texts are principals' names: the
predicate `Tname` says which, and the roles require the names to satisfy it and the
nonce the principal generates not to.

## Main definitions

* `NSInitiatorStrand Tname A B Na Nb`, `NSResponderStrand Tname A B Na Nb`: the
  initiator and responder strands (Rocq `NS_initiator_strand`, `NS_responder_strand`).
* `NSStrandSpace Tname KP`: the NS strand space, made of penetrator strands (for the
  penetrator keys `KP`) and of initiator and responder strands for all participants and
  nonces (Rocq `NS_StrandSpace`).

## Main statements

* `disjoint_regular_strands`, `disjoint_regular_penetrator_strands`: a strand is
  classified as initiator, responder or penetrator strand by the form of its trace.
* `inv_PK_U_never_originates_regular`: private keys never originate on regular strands.

## Implementation notes

* The Rocq section variable `Tname` is an explicit first argument of every definition,
  and `K__P` is written `KP`, as in `Penetrator.lean`.
* Constructors: `NS_Init ↦ NSInitiatorStrand.nsInit`,
  `NS_Resp ↦ NSResponderStrand.nsResp`, `NSSS_Pen ↦ NSStrandSpace.pen`,
  `NSSS_Init ↦ NSStrandSpace.init`, `NSSS_Resp ↦ NSStrandSpace.resp`. The role
  parameters of `init`/`resp` are implicit, as with Rocq's `Set Implicit Arguments`.
* Rocq's `$t`/`#k` are coercions (`↑t`, `↑k`), `⟨m⟩_k` is written `⟪m⟫_k`.
* The layout and names mirror `NSL/NSLProtocol.lean`.

## References

* R. M. Needham, M. D. Schroeder, *Using encryption for authentication in large networks
  of computers*, CACM 1978.
* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Section 4.
* G. Lowe, *Breaking and fixing the Needham-Schroeder public-key protocol using FDR*,
  TACAS 1996.
* Rocq: `Original/Examples/ns_original/NS_orig_protocol.v`.
-/

namespace StrandsLean.Original.NSOriginal

open Node Bundle

section NS

/-- The initiator strands of NS: `A` sends `⟪Na ⋅ A⟫_(PK B)`, receives
`⟪Na ⋅ Nb⟫_(PK A)` and sends `⟪Nb⟫_(PK B)`; `A` and `B` are names and `Na` is not
(Rocq `NS_initiator_strand`). -/
inductive NSInitiatorStrand (Tname : T → Prop) (A B Na Nb : T) : Strand → Prop
  /-- Rocq `NS_Init`. -/
  | nsInit (i : ℕ) : Tname A ∧ Tname B ∧ ¬ Tname Na →
      NSInitiatorStrand Tname A B Na Nb
        (i, [⊕ ⟪Na ⋅ A⟫_(PK B), ⊖ ⟪Na ⋅ Nb⟫_(PK A), ⊕ ⟪Nb⟫_(PK B)])

/-- The responder strands of NS: `B` receives `⟪Na ⋅ A⟫_(PK B)`, sends
`⟪Na ⋅ Nb⟫_(PK A)` and receives `⟪Nb⟫_(PK B)`; `A` and `B` are names and `Nb` is not
(Rocq `NS_responder_strand`). -/
inductive NSResponderStrand (Tname : T → Prop) (A B Na Nb : T) : Strand → Prop
  /-- Rocq `NS_Resp`. -/
  | nsResp (i : ℕ) : Tname A ∧ Tname B ∧ ¬ Tname Nb →
      NSResponderStrand Tname A B Na Nb
        (i, [⊖ ⟪Na ⋅ A⟫_(PK B), ⊕ ⟪Na ⋅ Nb⟫_(PK A), ⊖ ⟪Nb⟫_(PK B)])

/-- The NS strand space, parameterized over the penetrator keys `KP`: penetrator strands
and initiator and responder strands, quantified over all possible participants and
nonces (Rocq `NS_StrandSpace`). -/
inductive NSStrandSpace (Tname : T → Prop) (KP : K → Prop) : Strand → Prop
  /-- Penetrator strands (Rocq `NSSS_Pen`). -/
  | pen {s : Strand} : PenetratorStrand KP s → NSStrandSpace Tname KP s
  /-- Initiator strands (Rocq `NSSS_Init`). -/
  | init {A B Na Nb : T} {s : Strand} : NSInitiatorStrand Tname A B Na Nb s →
      NSStrandSpace Tname KP s
  /-- Responder strands (Rocq `NSSS_Resp`). -/
  | resp {A B Na Nb : T} {s : Strand} : NSResponderStrand Tname A B Na Nb s →
      NSStrandSpace Tname KP s

/-! From the paper: "Note that given any strand `s` in `Σ`, we can uniquely classify it as
a penetrator strand, an initiator's strand, or a respondent's strand just by the form of
its trace." -/

variable (Tname : T → Prop) (A B Na Nb : T) (s : Strand) (KP : K → Prop)

/-- No strand is both an initiator and a responder strand (Rocq
`disjoint_regular_strands`). -/
theorem disjoint_regular_strands :
    ¬ (NSInitiatorStrand Tname A B Na Nb s ∧ NSResponderStrand Tname A B Na Nb s) := by
  rintro ⟨hi, hr⟩
  -- the first nodes have opposite signs
  cases hi; cases hr

/-- No regular strand is a penetrator strand (Rocq
`disjoint_regular_penetrator_strands`). -/
theorem disjoint_regular_penetrator_strands :
    ¬ ((NSInitiatorStrand Tname A B Na Nb s ∨ NSResponderStrand Tname A B Na Nb s) ∧
      PenetratorStrand KP s) := by
  -- every penetrator trace differs from the regular ones in its length or its signs
  rintro ⟨hi | hr, hp⟩
  · cases hi; cases hp
  · cases hr; cases hp

/-- We also prove here general facts about private keys: in a bundle of the NS strand
space, private keys never originate on regular strands
(Rocq `inv_PK_U_never_originates_regular`). -/
theorem inv_PK_U_never_originates_regular {Tname : T → Prop} {KP : K → Prop}
    {C : Bundle Strand} (hNS : BundleInSS C (NSStrandSpace Tname KP)) (U : T) :
    NeverOriginatesRegular KP (PK U)⁻¹ C := by
  intro n hn horig
  unfold PenetratorNode
  obtain ⟨s, j⟩ := n
  -- a penetrator strand is fine; a regular trace contains no key in clear
  rcases hNS _ hn with hpen | hrole | hrole
  · exact hpen
  all_goals
    dsimp only at hrole
    cases hrole
    have hm := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hm
    simplify_prop in hm

end NS

end StrandsLean.Original.NSOriginal
