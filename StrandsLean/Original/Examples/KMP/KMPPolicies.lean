/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_policies.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances
public import StrandsLean.Original.Instances.Penetrator

@[expose] public section

/-!
# Key management policies

Key types, key data types and policies of the key management case study of Focardi and
Luccio, *Secure Key Management Policies in Strand Spaces*. A policy is a finite set of
entries `(K, ℓ, J)`, read "a key of type `K` may `ℓ` (encrypt or decrypt) a payload of
key data type `J`", where `J` is either a key type or the data type `D`.

## Main definitions

* `KeyT`: key types, which are texts (Rocq `KEY_T`).
* `KeyDataT`: key data types, either the data type `D` or a key type `KDn KT`
  (Rocq `KEY_DATA_T`); key types coerce into key data types, as in Rocq.
* `Label`: the two labels `Enc` and `Dec` (Rocq `label__t`).
* `PolicyEl`, `Policy`: policy entries and policies (Rocq `policy_el__t`, `policy__t`).
* `policyTypes π`: the key data types mentioned by `π`, plus `D` (Rocq `policy_types`).

## Notation (scoped in `StrandsLean.Original.KMP`)

* `π ⊢ K -[ℓ]-> J`: the entry `(K, ℓ, J)` belongs to the policy `π`.

## Main statements

None: this file only defines the policies; results about them are in the later KMP files.

## Implementation notes

* Rocq's `set` (`ListSet`) is `List`, and `set_In` is `∈`.
* Rocq's left-nested triples `(K, ℓ, J) : KEY_T * label__t * KEY_DATA_T` become Lean's
  right-nested `KeyT × Label × KeyDataT`; the written form `(K, ℓ, J)` is the same, only
  the projections change (`fst (fst e)` ↦ `e.1`, `snd (fst e)` ↦ `e.2.1`,
  `snd e` ↦ `e.2.2`).
* The `*_eq_dec` lemmas and `dec_setIn_policy__t` are `DecidableEq` instances, derived
  or inferred (membership in a list is decidable).
* The constructors `D`, `KDn`, `Enc` and `Dec` are exported to `StrandsLean.Original.KMP`,
  so they are written unqualified, as in Rocq.

## References

* R. Focardi, F. L. Luccio, *Secure Key Management Policies in Strand Spaces*.
* Rocq: `Original/Examples/kmp/KMP_policies.v`.
-/

namespace StrandsLean.Original.KMP

/-! ### Key types and policies -/

/-- Key types are texts (Rocq `KEY_T`). -/
abbrev KeyT : Type := T

/-- Key data types: the data type `D`, or a key type (Rocq `KEY_DATA_T`). -/
inductive KeyDataT where
  /-- The data type (Rocq `D`). -/
  | D : KeyDataT
  /-- A key type, as a key data type (Rocq `KDn`, a coercion). -/
  | KDn : KeyT → KeyDataT
  deriving DecidableEq, Repr

/-- The labels of policy entries: encryption and decryption (Rocq `label__t`). -/
inductive Label where
  /-- Encryption (Rocq `Enc`). -/
  | Enc : Label
  /-- Decryption (Rocq `Dec`). -/
  | Dec : Label
  deriving DecidableEq, Repr

export KeyDataT (D KDn)
export Label (Enc Dec)

attribute [coe] KeyDataT.KDn

/-- Key types are key data types (Rocq `Coercion KDn : KEY_T >-> KEY_DATA_T`). -/
instance : Coe KeyT KeyDataT := ⟨KDn⟩

/-- `KDn` is injective (Rocq `KDn_injective`). -/
theorem KDn_injective {K0 K1 : KeyT} (h : KDn K0 = KDn K1) : K0 = K1 :=
  KeyDataT.KDn.inj h

/-- A policy entry `(K, ℓ, J)`: keys of type `K` may `ℓ` payloads of type `J`
(Rocq `policy_el__t`). -/
abbrev PolicyEl : Type := KeyT × Label × KeyDataT

/-- A policy: a finite set of entries (Rocq `policy__t`). -/
abbrev Policy : Type := List PolicyEl

/-- The key data types the policy mentions, plus `D`. A policy is a finite list, so this
is finite too, which is what lets the closure be a finite object (Rocq `policy_types`). -/
def policyTypes (π : Policy) : List KeyDataT :=
  D :: π.flatMap fun e ↦ [KDn e.1, e.2.2]

/-- Membership in `policyTypes`: `D`, and the source and target types of the entries. -/
theorem mem_policyTypes {π : Policy} {J : KeyDataT} :
    J ∈ policyTypes π ↔ J = D ∨ ∃ e ∈ π, J = KDn e.1 ∨ J = e.2.2 := by
  simp [policyTypes]

/-- Membership in a policy (Rocq notation `π ⊢ K -[ ℓ ]-> J`). -/
scoped notation:50 π:51 " ⊢ " K:51 " -[" ℓ "]-> " J:51 => (K, ℓ, J) ∈ (π : Policy)

/-! ### Sanity checks of the notation -/

example (K1 K2 : KeyT) : [(K1, Enc, KDn K2)] ⊢ K1 -[Enc]-> KDn K2 := by simp
example (K1 : KeyT) : ¬ [(K1, Enc, D)] ⊢ K1 -[Dec]-> D := by simp
example : D ∈ policyTypes [] := by simp [policyTypes]

end StrandsLean.Original.KMP
