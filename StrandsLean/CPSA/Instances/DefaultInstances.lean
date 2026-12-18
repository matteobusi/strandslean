/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/Instances/EmbeddedTraceStrands.v` and `CPSA/Instances/DefaultInstances.v`
(with `Common/DefaultInstanceFunctor.v`) from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.Bundles
public import StrandsLean.Common.BundleInductive
public import StrandsLean.Common.MinimalMPT
public import StrandsLean.Common.StrandsTactics
public import StrandsLean.Common.EmbeddedTraceStrands
public import StrandsLean.Common.SanityTactics
public import StrandsLean.CPSA.Instances.UTermsTactics

@[expose] public section

/-!
# Default CPSA instances

The default environment of the CPSA development (`CPSA/*.v`): messages `Mesg` of
`UTerms.lean` over the universe `ℕ`, embedded-trace strands over them, and the strand
tactics with the CPSA term tactics.

```
import StrandsLean.CPSA.Instances.DefaultInstances
open StrandsLean CPSA

example (A B : Name) (t : Text) : Strand := (0, [⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)])
```

## Main definitions

* `CPSA.Name`, `CPSA.Text`, `CPSA.Data`, `CPSA.Tag`, `CPSA.Skey`, `CPSA.Akey`,
  `CPSA.Mesg`: atoms, keys and messages over `ℕ` (Rocq `TermNat := UTerm UniverseNat`).
  Build atoms and keys with `mkName 0`, `mkText 1`, `skey 0`, `ltk A B`, `pubk A`, … (the
  constructors are exported to `StrandsLean.CPSA`) or with dot notation (`.mkName 0`).
* `CPSA.Strand`: embedded-trace strands over `Mesg` (Rocq `Σ` of
  `EmbeddedTraceInstance`, a name Lean reserves for dependent pairs).
* The `UTerms` definitions and lemmas used by the CPSA development (`K`, `Ks`, `Bltk`,
  `ainv`, `IsBasic`, `Ingredient`, `eq_then_sub`, …) are exported to `StrandsLean.CPSA`.

## Implementation notes

* Rocq builds the default instance with functor applications
  (`MakeEmbeddedTraceStrandSpace TermNat`, `MakeDefaultInstance UniverseNat TermNat …`).
  In Lean the instances `TermSig (UTerms.Mesg U)` and
  `StrandSig (EmbeddedTraceStrand A) A` are found by type class resolution, and the
  tactics are extended by `UTermsTactics.lean`; this file only fixes `U := ℕ` with
  abbreviations, and imports everything the CPSA development needs (`Bundles`,
  `BundleInductive`, `MinimalMPT`, `StrandsTactics`, `SanityTactics`, as Rocq's
  `DefaultInstanceFunctor`).
* Rocq's `CPSA/Instances/EmbeddedTraceStrands.v` (the functor application
  `MakeEmbeddedTraceStrandSpace TermNat`) has no separate Lean file: it is the `Strand`
  abbreviation below.
* Rocq refers to the directional long-term key as `EmbeddedTraceStrands.TermNat.ltk`;
  here it is `CPSA.ltk` (= `UTerms.Skey.ltk`).

## References

* Rocq: `CPSA/Instances/EmbeddedTraceStrands.v`, `CPSA/Instances/DefaultInstances.v`,
  `Common/DefaultInstanceFunctor.v`.
-/

namespace StrandsLean.CPSA

/-- Atomic names over `ℕ` (Rocq `Name` of `TermNat`). -/
abbrev Name : Type := UTerms.Name ℕ

/-- Atomic texts over `ℕ` (Rocq `Text` of `TermNat`). -/
abbrev Text : Type := UTerms.Text ℕ

/-- Atomic data over `ℕ` (Rocq `Data` of `TermNat`). -/
abbrev Data : Type := UTerms.Data ℕ

/-- Atomic tags over `ℕ` (Rocq `Tag` of `TermNat`). -/
abbrev Tag : Type := UTerms.Tag ℕ

/-- Symmetric keys over `ℕ` (Rocq `Skey` of `TermNat`). -/
abbrev Skey : Type := UTerms.Skey ℕ

/-- Asymmetric keys over `ℕ` (Rocq `Akey` of `TermNat`). -/
abbrev Akey : Type := UTerms.Akey ℕ

/-- Messages over `ℕ` (Rocq `Mesg` of `TermNat`). -/
abbrev Mesg : Type := UTerms.Mesg ℕ

/-- Embedded-trace strands over `Mesg`, i.e. pairs `(i, α)` of an identifier and a trace
(Rocq `Σ` of `EmbeddedTraceInstance`). -/
abbrev Strand : Type := EmbeddedTraceStrand Mesg

export UTerms.Name (mkName)
export UTerms.Text (mkText)
export UTerms.Data (mkData)
export UTerms.Tag (mkTag)
export UTerms.Skey (skey ltk)
export UTerms.Akey (akey akeyInv pubk pubks privk privks)

export UTerms (K Ks Bltk ainv IsBasic Ingredient Name_leb_antisymmetric Name_leb_total
  ainv_involutive ainv_injective PK_injective PK_injective_s SK_bidirectional SK_injective
  Inv_injective Inv_bijective eq_then_sub ingredient_trans ingredient_of_isBasic M_Name_iff
  M_Text_iff M_Data_iff M_Tag_iff M_Skey_iff M_Akey_iff PKerase PKerase_s SKerase concat_iff
  cipher_iff hash_iff)

/-! ### Sanity checks of the notation -/

example (A B : Name) (t : Text) : Strand := (0, [⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)])
example (k h : Mesg) : List (SignedTerm Mesg) := [⊖ k⁻¹, ⊖ ⟪h⟫_k, ⊕ h, ⊕ ♯h]
example (A : Name) : (K A : Mesg)⁻¹ = (privk A : Akey) := rfl
example : Name := mkName 0
example : Skey := skey 1
example (A B : Name) : Skey := ltk A B
example (A : Name) (k : Akey) : (⟪A⟫_k : Mesg) ⊏ ⟪A⟫_k ⋅ A := by simp
example (a b c : Mesg) : a ⋅ b ⋅ c = a ⋅ (b ⋅ c) := rfl
example (a b : Mesg) : ♯a ⋅ b = (♯a) ⋅ b := rfl

end StrandsLean.CPSA
