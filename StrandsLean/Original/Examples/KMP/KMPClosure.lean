/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_closure.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.KMP.KMPPolicies

@[expose] public section

/-!
# Closures of key management policies

The closure of a policy `π`, as defined by Focardi and Luccio: a pair `Ψ = (ϕ, ℜ)` of a
closed policy `ϕ`, over key data types, and a reachability relation `ℜ` between key data
types. `Ψ ⊢ K ∈ Z` reads "a key of type `Z` may end up with type `K`", and the secrecy
theorem (`KMPSecrecy.lean`) guarantees that a device key of type `K` never leaks unless
`Ψ ⊢ D ∈ K`, i.e. unless it may end up being data.

This file also declares the closure types and notation shared with the improved closure of
`KMPClosureImproved.lean`.

## Main definitions

* `ClPolicyEl`, `ClPolicy`, `ReachableEl`, `Reachable`, `Closure`: closed policies,
  reachability relations and closures (Rocq `cl_policy_el__t`, `cl_policy__t`,
  `reachable_el__t`, `reachable__t`, `closure__t`).
* `ReachableLe`, `ClosureLe` (notation `Ψ₁ ⊴ Ψ₂`): inclusion of reachability relations
  and of closures (Rocq `reachable__t_leq`, `closure__t_leq`).
* `IsClosure π Ψ`: `Ψ` is a closure of `π` (Rocq `is_closure`), and its `Decidable`
  instance.

## Notation (scoped in `StrandsLean.Original.KMP`)

* `Ψ ⊢ K =[ℓ]=> J`: the entry `(K, ℓ, J)` belongs to the closed policy `Ψ.1`;
* `Ψ ⊢ K ∈ Z`: the pair `(K, Z)` belongs to the reachability relation `Ψ.2`;
* `Ψ₁ ⊴ Ψ₂`: closure inclusion.

## Main statements

* `isClosure_iff_check`: `IsClosure` is equivalent to a check bounded by the finite lists
  of the closure, hence decidable: closures of concrete policies are checked by `decide`.

## Implementation notes

* Rocq writes closures `Π`, a reserved token in Lean: we write `Ψ`.
* `is_closure` is a conjunction of six clauses in Rocq; here it is the structure
  `IsClosure` with one named field per clause (clause 3, itself a conjunction, gives the
  two fields `D_enc` and `D_dec`), and the premises of the clauses are curried
  (`P ∧ Q → R` ↦ `P → Q → R`).
* The `*_eq_dec` lemmas are `DecidableEq` instances, inferred for the product and list
  types (so they need no declaration).
* Rocq's `KMP_closure.v` and `KMP_closure_improved.v` both declare the closure types and
  their notation, and are imported together by `KMP_policy_examples_improved.v`, the later
  declarations shadowing the earlier ones. In Lean the types and notation are declared
  once, here, and `KMPClosureImproved.lean` imports this file and only declares its
  `Improved.IsClosure`.

## References

* R. Focardi, F. L. Luccio, *Secure Key Management Policies in Strand Spaces*,
  definition of the closure.
* Rocq: `Original/Examples/kmp/KMP_closure.v`.
-/

namespace StrandsLean.Original.KMP

/-! ### Closures -/

/-- An entry of a closed policy: like a policy entry, but the source is a key data type
(Rocq `cl_policy_el__t`). -/
abbrev ClPolicyEl : Type := KeyDataT × Label × KeyDataT

/-- A closed policy (Rocq `cl_policy__t`). -/
abbrev ClPolicy : Type := List ClPolicyEl

/-- A pair of the reachability relation (Rocq `reachable_el__t`). -/
abbrev ReachableEl : Type := KeyDataT × KeyDataT

/-- A reachability relation between key data types (Rocq `reachable__t`). -/
abbrev Reachable : Type := List ReachableEl

/-- A closure: a closed policy and a reachability relation (Rocq `closure__t`). -/
abbrev Closure : Type := ClPolicy × Reachable

/-- Inclusion of reachability relations (Rocq `reachable__t_leq`). -/
def ReachableLe (ℜ ℜ' : Reachable) : Prop := ℜ ⊆ ℜ'

/-- Inclusion of closures, componentwise (Rocq `closure__t_leq`). -/
def ClosureLe (Ψ Ψ' : Closure) : Prop := Ψ.1 ⊆ Ψ'.1 ∧ Ψ.2 ⊆ Ψ'.2

/-- Closure inclusion (Rocq notation `Π1 ⊴ Π2`). -/
scoped infix:40 " ⊴ " => ClosureLe

/-- Membership in the closed policy of a closure (Rocq notation `Π ⊢ K =[ ℓ ]=> J`). -/
scoped notation:50 Ψ:51 " ⊢ " K:51 " =[" ℓ "]=> " J:51 => (K, ℓ, J) ∈ Prod.fst (Ψ : Closure)

/-- Membership in the reachability relation of a closure (Rocq notation `Π ⊢ K ∈ Z`). -/
scoped notation:50 Ψ:51 " ⊢ " K:51 " ∈ " Z:51 => (K, Z) ∈ Prod.snd (Ψ : Closure)

/-- `Ψ` is a closure of the policy `π` (Rocq `is_closure`). This definition is taken as-is
from the closure definition in the paper. -/
structure IsClosure (π : Policy) (Ψ : Closure) : Prop where
  /-- 1. `Ψ.1` includes `π`. -/
  policy_sub : ∀ KT ℓ JT, π ⊢ KT -[ℓ]-> JT → Ψ ⊢ KDn KT =[ℓ]=> JT
  /-- 2. `ℜ` is reflexive on the types the policy mentions. -/
  refl : ∀ KT, KT ∈ policyTypes π → Ψ ⊢ KT ∈ KT
  /-- 3. `(D, Enc, D)` belongs to `Ψ.1`. -/
  D_enc : Ψ ⊢ D =[Enc]=> D
  /-- 3. `(D, Dec, D)` belongs to `Ψ.1`. -/
  D_dec : Ψ ⊢ D =[Dec]=> D
  /-- 4. Enc/dec reachability rule: what a key type decrypts reaches what it encrypts. -/
  enc_dec : ∀ KT JT ZT, Ψ ⊢ KT =[Enc]=> JT → Ψ ⊢ KT =[Dec]=> ZT → Ψ ⊢ ZT ∈ JT
  /-- 5. Enc head enable: a type related to an encrypting type encrypts the same. -/
  enc_head : ∀ KT JT ZT, Ψ ⊢ KT =[Enc]=> JT → (Ψ ⊢ KT ∈ ZT ∨ Ψ ⊢ ZT ∈ KT) →
    Ψ ⊢ ZT =[Enc]=> JT
  /-- 6. Enc tail enable: what encrypts a type encrypts the types related to it. -/
  enc_tail : ∀ KT JT ZT, Ψ ⊢ JT =[Enc]=> KT → (Ψ ⊢ KT ∈ ZT ∨ Ψ ⊢ ZT ∈ KT) →
    Ψ ⊢ JT =[Enc]=> ZT

/-! ### Decidability -/

/-- The clauses of `IsClosure`, with every quantifier bounded by one of the finite lists
of `π` and `Ψ`. New definition (no Rocq counterpart, where closures are checked by case
analysis), used to decide `IsClosure`. -/
def IsClosureCheck (π : Policy) (Ψ : Closure) : Prop :=
  (∀ e ∈ π, (KDn e.1, e.2.1, e.2.2) ∈ Ψ.1) ∧
  (∀ J ∈ policyTypes π, (J, J) ∈ Ψ.2) ∧
  (D, Enc, D) ∈ Ψ.1 ∧ (D, Dec, D) ∈ Ψ.1 ∧
  (∀ e ∈ Ψ.1, ∀ e' ∈ Ψ.1, e.2.1 = Enc → e'.1 = e.1 → e'.2.1 = Dec →
    (e'.2.2, e.2.2) ∈ Ψ.2) ∧
  (∀ e ∈ Ψ.1, ∀ r ∈ Ψ.2, e.2.1 = Enc →
    (r.1 = e.1 → (r.2, Enc, e.2.2) ∈ Ψ.1) ∧ (r.2 = e.1 → (r.1, Enc, e.2.2) ∈ Ψ.1)) ∧
  (∀ e ∈ Ψ.1, ∀ r ∈ Ψ.2, e.2.1 = Enc →
    (r.1 = e.2.2 → (e.1, Enc, r.2) ∈ Ψ.1) ∧ (r.2 = e.2.2 → (e.1, Enc, r.1) ∈ Ψ.1))

/-- `IsClosure` is equivalent to its bounded check `IsClosureCheck`. -/
theorem isClosure_iff_check {π : Policy} {Ψ : Closure} :
    IsClosure π Ψ ↔ IsClosureCheck π Ψ := by
  constructor
  · rintro ⟨h1, h2, h3, h3', h4, h5, h6⟩
    refine ⟨fun e he ↦ h1 _ _ _ he, h2, h3, h3', ?_, ?_, ?_⟩
    · rintro ⟨K, ℓ, J⟩ he ⟨K', ℓ', Z⟩ he' rfl rfl rfl
      exact h4 _ _ _ he he'
    · rintro ⟨K, ℓ, J⟩ he ⟨a, b⟩ hr rfl
      exact ⟨by rintro rfl; exact h5 _ _ _ he (.inl hr),
        by rintro rfl; exact h5 _ _ _ he (.inr hr)⟩
    · rintro ⟨K, ℓ, J⟩ he ⟨a, b⟩ hr rfl
      exact ⟨by rintro rfl; exact h6 _ _ _ he (.inl hr),
        by rintro rfl; exact h6 _ _ _ he (.inr hr)⟩
  · rintro ⟨h1, h2, h3, h3', h4, h5, h6⟩
    refine ⟨fun KT ℓ JT he ↦ h1 _ he, h2, h3, h3', ?_, ?_, ?_⟩
    · exact fun KT JT ZT he hd ↦ h4 _ he _ hd rfl rfl rfl
    · rintro KT JT ZT he (hr | hr)
      · exact (h5 _ he _ hr rfl).1 rfl
      · exact (h5 _ he _ hr rfl).2 rfl
    · rintro KT JT ZT he (hr | hr)
      · exact (h6 _ he _ hr rfl).1 rfl
      · exact (h6 _ he _ hr rfl).2 rfl

set_option synthInstance.maxSize 2048 in
/-- `IsClosure π Ψ` is decidable, through `isClosure_iff_check`. -/
instance (π : Policy) (Ψ : Closure) : Decidable (IsClosure π Ψ) :=
  have : Decidable (IsClosureCheck π Ψ) := by unfold IsClosureCheck; infer_instance
  decidable_of_iff _ isClosure_iff_check.symm

end StrandsLean.Original.KMP
