/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_closure_improved.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.KMP.KMPClosure

@[expose] public section

/-!
# The improved closure of key management policies

An improved closure, whose clauses 5 and 6 are tighter than those of the original closure
of `KMPClosure.lean`: clause 5 moves both ends of an encryption entry along the
reachability relation at once, and clause 6 is the analogous rule for decryption. The
original clause 6, read backwards, lets data acquire the right to encrypt keys, which makes
the original closure reach `D` from every type of the secure templates policy
(`KMPPolicyExamples.lean`); the improved closure does not
(`KMPPolicyExamplesImproved.lean`).

## Main definitions

* `Improved.IsClosure π Ψ`: `Ψ` is an improved closure of `π` (Rocq `is_closure` of
  `KMP_closure_improved.v`), and its `Decidable` instance.

## Main statements

* `Improved.isClosure_iff_check`: `Improved.IsClosure` is equivalent to a bounded check,
  hence decidable.

## Implementation notes

* The closure types (`Closure`, …), their inclusion and their notation are those of
  `KMPClosure.lean`: Rocq declares them again in `KMP_closure_improved.v`, identically.
* The definition is a structure with one field per clause, as `KMP.IsClosure`, in the
  namespace `Improved` so that the two closures can be used side by side.

## References

* R. Focardi, F. L. Luccio, *Secure Key Management Policies in Strand Spaces*.
* Rocq: `Original/Examples/kmp/KMP_closure_improved.v`.
-/

namespace StrandsLean.Original.KMP.Improved

/-- `Ψ` is an improved closure of the policy `π` (Rocq `is_closure` of
`KMP_closure_improved.v`). Clauses 1 to 4 are those of `KMP.IsClosure`. -/
structure IsClosure (π : Policy) (Ψ : Closure) : Prop where
  /-- 1. `Ψ.1` includes `π`. -/
  policy_sub : ∀ KT ℓ JT, π ⊢ KT -[ℓ]-> JT → Ψ ⊢ KDn KT =[ℓ]=> JT
  /-- 2. `ℜ` is reflexive on the types the policy mentions. -/
  refl : ∀ KT, KT ∈ policyTypes π → Ψ ⊢ KT ∈ KT
  /-- 3. `(D, Enc, D)` belongs to `Ψ.1`. -/
  D_enc : Ψ ⊢ D =[Enc]=> D
  /-- 3. `(D, Dec, D)` belongs to `Ψ.1`. -/
  D_dec : Ψ ⊢ D =[Dec]=> D
  /-- 4. Enc/dec reachability rule. -/
  enc_dec : ∀ KT JT ZT, Ψ ⊢ KT =[Enc]=> JT → Ψ ⊢ KT =[Dec]=> ZT → Ψ ⊢ ZT ∈ JT
  /-- 5. Enc enable: both ends of an encryption entry move along `ℜ`. -/
  enc : ∀ KT JT ZT WT, Ψ ⊢ KT =[Enc]=> JT → Ψ ⊢ KT ∈ ZT → Ψ ⊢ JT ∈ WT →
    Ψ ⊢ ZT =[Enc]=> WT
  /-- 6. Dec enable: the source of a decryption entry moves along `ℜ`. -/
  dec : ∀ KT JT ZT, Ψ ⊢ KT =[Dec]=> JT → Ψ ⊢ KT ∈ ZT → Ψ ⊢ ZT =[Dec]=> JT

/-- The clauses of `Improved.IsClosure`, with every quantifier bounded by one of the
finite lists of `π` and `Ψ`. New definition, used to decide `Improved.IsClosure`. -/
def IsClosureCheck (π : Policy) (Ψ : Closure) : Prop :=
  (∀ e ∈ π, (KDn e.1, e.2.1, e.2.2) ∈ Ψ.1) ∧
  (∀ J ∈ policyTypes π, (J, J) ∈ Ψ.2) ∧
  (D, Enc, D) ∈ Ψ.1 ∧ (D, Dec, D) ∈ Ψ.1 ∧
  (∀ e ∈ Ψ.1, ∀ e' ∈ Ψ.1, e.2.1 = Enc → e'.1 = e.1 → e'.2.1 = Dec →
    (e'.2.2, e.2.2) ∈ Ψ.2) ∧
  (∀ e ∈ Ψ.1, ∀ r ∈ Ψ.2, ∀ r' ∈ Ψ.2, e.2.1 = Enc → r.1 = e.1 → r'.1 = e.2.2 →
    (r.2, Enc, r'.2) ∈ Ψ.1) ∧
  (∀ e ∈ Ψ.1, ∀ r ∈ Ψ.2, e.2.1 = Dec → r.1 = e.1 → (r.2, Dec, e.2.2) ∈ Ψ.1)

/-- `Improved.IsClosure` is equivalent to its bounded check `Improved.IsClosureCheck`. -/
theorem isClosure_iff_check {π : Policy} {Ψ : Closure} :
    IsClosure π Ψ ↔ IsClosureCheck π Ψ := by
  constructor
  · rintro ⟨h1, h2, h3, h3', h4, h5, h6⟩
    refine ⟨fun e he ↦ h1 _ _ _ he, h2, h3, h3', ?_, ?_, ?_⟩
    · rintro ⟨K, ℓ, J⟩ he ⟨K', ℓ', Z⟩ he' rfl rfl rfl
      exact h4 _ _ _ he he'
    · rintro ⟨K, ℓ, J⟩ he ⟨a, b⟩ hr ⟨c, d⟩ hr' rfl rfl rfl
      exact h5 _ _ _ _ he hr hr'
    · rintro ⟨K, ℓ, J⟩ he ⟨a, b⟩ hr rfl rfl
      exact h6 _ _ _ he hr
  · rintro ⟨h1, h2, h3, h3', h4, h5, h6⟩
    exact ⟨fun _ _ _ he ↦ h1 _ he, h2, h3, h3', fun _ _ _ he hd ↦ h4 _ he _ hd rfl rfl rfl,
      fun _ _ _ _ he hr hr' ↦ h5 _ he _ hr _ hr' rfl rfl rfl,
      fun _ _ _ he hr ↦ h6 _ he _ hr rfl rfl⟩

set_option synthInstance.maxSize 2048 in
/-- `Improved.IsClosure π Ψ` is decidable, through `isClosure_iff_check`. -/
instance (π : Policy) (Ψ : Closure) : Decidable (IsClosure π Ψ) :=
  have : Decidable (IsClosureCheck π Ψ) := by unfold IsClosureCheck; infer_instance
  decidable_of_iff _ isClosure_iff_check.symm

end StrandsLean.Original.KMP.Improved
