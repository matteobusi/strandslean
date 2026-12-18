/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/EmbeddedTraceStrandsFunctor.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.Strands
public import StrandsLean.Common.SimpAttrs

@[expose] public section

/-!
# Embedded-trace strands

The simplest concrete strand type: a strand is a pair `(i, α)` of an identifier `i : ℕ`
and its trace `α`, so that `tr (i, α) = α`. The identifier distinguishes strands with
the same trace (e.g. two runs of the same role with the same parameters).

## Main definitions

* `EmbeddedTraceStrand A`: `ℕ × List (SignedTerm A)` (Rocq `Σ` in
  `MakeEmbeddedTraceStrands`).
* the `StrandSig (EmbeddedTraceStrand A) A` instance, with `tr := Prod.snd`.

## Main statements

* `tr_mk`: `tr (i, α) = α` (a `simp`/`strands_simp` lemma).

## Implementation notes

* Rocq's `Σ` cannot be used as an identifier in Lean (it is the notation for
  dependent pairs), hence the name `EmbeddedTraceStrand`; the default instance
  (`Original/Instances/DefaultInstances.lean`) abbreviates it as `Strand`.
* It is an `abbrev`, so `(i, [⊕ m, ⊖ m'])` can be written directly as a strand.
* The Rocq functor `MakeEmbeddedTraceStrandSpace` (which instantiates `StrandSpace`) needs
  no counterpart: all strand-space definitions are generic over `[StrandSig S A]`, and the
  instance below makes them available.
* `Σ_eq_dec` is the derived `DecidableEq` instance of products and lists.

## References

* Rocq: `Common/EmbeddedTraceStrandsFunctor.v`.
-/

namespace StrandsLean

/-- Strands carrying their own trace: an identifier and a trace (Rocq `Σ := nat * list sT`
of `MakeEmbeddedTraceStrands`). -/
abbrev EmbeddedTraceStrand (A : Type) : Type := ℕ × List (SignedTerm A)

variable {A : Type} [DecidableEq A]

/-- Embedded-trace strands form a strand signature, the trace being the second component
(Rocq module `MakeEmbeddedTraceStrands`). -/
instance EmbeddedTraceStrand.instStrandSig : StrandSig (EmbeddedTraceStrand A) A where
  tr := Prod.snd

/-- The trace of an embedded-trace strand is its second component. -/
@[simp, strands_simp]
theorem EmbeddedTraceStrand.tr_mk (i : ℕ) (α : List (SignedTerm A)) :
    tr ((i, α) : EmbeddedTraceStrand A) = α :=
  rfl

/-- The trace of an embedded-trace strand is its second component. -/
theorem EmbeddedTraceStrand.tr_eq (s : EmbeddedTraceStrand A) : tr s = s.2 :=
  rfl

end StrandsLean
