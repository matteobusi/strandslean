/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Instances/EmbeddedTraceStrands.v` and
`Original/Instances/DefaultInstances.v` (with `Common/DefaultInstanceFunctor.v`)
from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.Bundles
public import StrandsLean.Common.StrandsTactics
public import StrandsLean.Common.EmbeddedTraceStrands
public import StrandsLean.Original.Instances.UTermsTactics
public import StrandsLean.Common.BundleInductive
public import StrandsLean.Common.MinimalMPT
public import StrandsLean.Common.SanityTactics

@[expose] public section

/-!
# Default instances

The default environment of the case studies of `Original/Examples`: terms `𝔸` of
`UTerms.lean` over the universe `ℕ`, embedded-trace strands over them, and the strand
tactics with the `UTerms` term tactics. Like Rocq's `DefaultInstanceFunctor`, it also
re-exports (imports) `BundleInductive`, `MinimalMPT` and `SanityTactics`.

```
import StrandsLean.Original.Instances.DefaultInstances
open StrandsLean Original

example (A B Na : T) : Strand := (0, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)])
```

## Main definitions

* `Original.T`, `Original.K`, `Original.𝔸`: texts, keys and terms over `ℕ`
  (Rocq `TermNat := UTerm UniverseNat`). Build texts and keys with `.text 0`,
  `.symK' 1`, … (dot notation on the expected type), or `T.text 0`, `K.symK' 1`, `𝔸.τ`:
  the constructors of `UTerms.T`/`K`/`𝔸` are exported to the abbreviations' namespaces.
* `Original.Strand`: embedded-trace strands over `𝔸` (Rocq `Σ` of
  `EmbeddedTraceStrands`, a name Lean reserves for dependent pairs).
* The `UTerms` definitions and lemmas used by the case studies (`PK`, `SK`,
  `SK_bidirectional`, `eq_then_sub`, …) are exported to `StrandsLean.Original`.

## Implementation notes

* Rocq builds the default instance with functor applications
  (`MakeEmbeddedTraceStrandSpace TermNat`, `MakeDefaultInstance UniverseNat TermNat …`).
  In Lean the instances `TermSig (UTerms.𝔸 U)` and
  `StrandSig (EmbeddedTraceStrand A) A` are found by type class resolution, and the
  tactics are extended by `UTermsTactics.lean`; this file only fixes `U := ℕ` with
  abbreviations, and imports everything the examples need.
* Rocq's `DefaultInstanceFunctor` also re-exports `BundleInductive`, `MinimalMPT` and
  `SanityTactics` (module instances `BundleInductiveInstance`, `MPTInstance`,
  `SanityTacticsInstance`): here importing them is enough, as their definitions are
  generic and Lean imports are transitive.

## References

* Rocq: `Original/Instances/EmbeddedTraceStrands.v`, `Original/Instances/DefaultInstances.v`,
  `Common/DefaultInstanceFunctor.v`.
-/

namespace StrandsLean.Original

/-- Texts over `ℕ` (Rocq `T` of `TermNat`). -/
abbrev T : Type := UTerms.T ℕ

/-- Keys over `ℕ` (Rocq `K` of `TermNat`). -/
abbrev K : Type := UTerms.K ℕ

/-- Terms over `ℕ` (Rocq `𝔸` of `TermNat`). -/
abbrev 𝔸 : Type := UTerms.𝔸 ℕ

/-- Embedded-trace strands over `𝔸`, i.e. pairs `(i, α)` of an identifier and a trace
(Rocq `Σ` of `EmbeddedTraceInstance`). -/
abbrev Strand : Type := EmbeddedTraceStrand 𝔸

export UTerms (PK SK Subterm PK_injective SK_symmetric SK_bidirectional SK_injective
  T_leb_antisymmetric T_leb_total eq_then_sub subterm_trans A_T_iff A_K_iff PKerase SKerase
  concat_iff cipher_iff)

/-! The constructors (and basic lemmas) of `UTerms.T`, `UTerms.K` and `UTerms.𝔸` are also
reachable through the abbreviations, so one can write `𝔸.τ`, `K.symK 0`, `T.text 1`,
… instead of `UTerms.𝔸.τ` or `(.τ : 𝔸)`. -/

namespace T
export UTerms.T (text val le_def)
end T

namespace K
export UTerms.K (symK symK' symKA symKP pubK privK inv inv_def inv_inv inv_inj)
end K

namespace 𝔸
export UTerms.𝔸 (τ text key encr join)
end 𝔸

/-! ### Sanity checks of the notation -/

example (A B Na : T) : Strand := (0, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)])
example (k : K) (h : 𝔸) : List (SignedTerm 𝔸) := [⊖ ↑k⁻¹, ⊖ ⟪h⟫_k, ⊕ h]
example : T := .text 0
example : K := .symK' 1
example (A : T) (k : K) : (⟪A⟫_k : 𝔸) ⊏ ⟪A⟫_k ⋅ A := by simp
example : 𝔸 := ⟪𝔸.τ⟫_(K.symK 0) ⋅ T.text 1

end StrandsLean.Original
