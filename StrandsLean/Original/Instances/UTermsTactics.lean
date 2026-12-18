/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Instances/UTermsTactics.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.StrandsTactics
public import StrandsLean.Original.Instances.UTerms

@[expose] public section

/-!
# Term tactics for `UTerms`

The term-dependent part of `simplify_prop` for the terms `𝔸 U` of `UTerms.lean`: it
decomposes equations between terms (Rocq module `UTermsTactics`, an instance of
`TermTacticsSig`).

## Main statements

* `A_T_iff`, `A_K_iff`, `PKerase`, `SKerase`, `concat_iff`, `cipher_iff`: injectivity of
  the term constructors and of `PK`/`SK`.
* `PK_ne_symK`, `SK_ne_pubK`, …: `PK a` and `SK a b` differ from the other key
  constructors (and from each other).

## Main tactics

The rules below extend the hooks `term_tactic_in h` and `term_tactic` of
`StrandsTactics.lean`: they rewrite with the lemmas above, constructor injectivity and
constructor disjointness (`reduceCtorEq`).

## Implementation notes

Rocq matches the two sides `X = Y` of an equation and rewrites with the corresponding
lemma, or, for two terms of `𝔸`, tries to prove `X = Y ↔ False` by `easy`
(i.e. `discriminate`). In Lean, a single `simp only` call does all of this on the whole
hypothesis. Unlike Rocq's `discriminate`, which can unfold `PK` but not `SK`, the
explicit lemmas `PK_ne_*`/`SK_ne_*` also separate `SK a b` from the other keys.

## References

* Rocq: `Original/Instances/UTermsTactics.v`.
-/

namespace StrandsLean.Original.UTerms

open K

variable {U : Type}

/-! ### Injectivity -/

/-- Texts are equal as terms iff they are equal (Rocq `A_T_iff`, on `$a = $b`). -/
theorem A_T_iff (a b : T U) : (a : 𝔸 U) = b ↔ a = b := by
  simp only [𝔸.text.injEq]

/-- Keys are equal as terms iff they are equal (Rocq `A_K_iff`, on `#a = #b`). -/
theorem A_K_iff (a b : K U) : (a : 𝔸 U) = b ↔ a = b := by
  simp only [𝔸.key.injEq]

/-- Public keys are equal iff their owners are (Rocq `PKerase`). -/
theorem PKerase (a b : T U) : PK a = PK b ↔ a = b :=
  ⟨PK_injective, fun h ↦ h ▸ rfl⟩

/-- Shared keys are equal iff they are shared by the same principals, in any order
(Rocq `SKerase`). -/
theorem SKerase [LinearOrder U] (a b a' b' : T U) :
    SK a b = SK a' b' ↔ (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  refine ⟨SK_injective, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · exact SK_bidirectional _ _

/-- Pairs are equal iff their components are (Rocq `concat_iff`). -/
theorem concat_iff (a b c d : 𝔸 U) : a ⋅ b = c ⋅ d ↔ a = c ∧ b = d := by
  simp only [𝔸.join.injEq]

/-- Ciphertexts are equal iff their plaintexts and keys are (Rocq `cipher_iff`). -/
theorem cipher_iff (a a' : 𝔸 U) (k k' : K U) : ⟪a⟫_k = ⟪a'⟫_k' ↔ a = a' ∧ k = k' := by
  rw [𝔸.encr.injEq, and_comm]

/-! ### Disjointness of `PK` and `SK` from the other keys -/

/-- A public key `PK a` is not a `symK` key. -/
@[simp] theorem PK_ne_symK (a : T U) (u : U) : PK a ≠ symK u := by simp [PK]

/-- A public key `PK a` is not a `symK` key. -/
@[simp] theorem symK_ne_PK (a : T U) (u : U) : symK u ≠ PK a := by simp [PK]

/-- A public key `PK a` is not a `symK'` key. -/
@[simp] theorem PK_ne_symK' (a : T U) (u : U) : PK a ≠ symK' u := by simp [PK]

/-- A public key `PK a` is not a `symK'` key. -/
@[simp] theorem symK'_ne_PK (a : T U) (u : U) : symK' u ≠ PK a := by simp [PK]

/-- A public key `PK a` is not a `symKA` key. -/
@[simp] theorem PK_ne_symKA (a : T U) (u : U) : PK a ≠ symKA u := by simp [PK]

/-- A public key `PK a` is not a `symKA` key. -/
@[simp] theorem symKA_ne_PK (a : T U) (u : U) : symKA u ≠ PK a := by simp [PK]

/-- A public key `PK a` is not a `symKP` key. -/
@[simp] theorem PK_ne_symKP (a : T U) (c d : T U) : PK a ≠ symKP c d := by simp [PK]

/-- A public key `PK a` is not a `symKP` key. -/
@[simp] theorem symKP_ne_PK (a : T U) (c d : T U) : symKP c d ≠ PK a := by simp [PK]

/-- A public key `PK a` is not a `privK` key. -/
@[simp] theorem PK_ne_privK (a : T U) (c : T U) : PK a ≠ privK c := by simp [PK]

/-- A public key `PK a` is not a `privK` key. -/
@[simp] theorem privK_ne_PK (a : T U) (c : T U) : privK c ≠ PK a := by simp [PK]

section SharedKeys

variable [LinearOrder U]

/-- A shared key `SK a b` is not a `symK` key. -/
@[simp] theorem SK_ne_symK (a b : T U) (u : U) : SK a b ≠ symK u := by
  unfold SK; split <;> simp

/-- A shared key `SK a b` is not a `symK` key. -/
@[simp] theorem symK_ne_SK (a b : T U) (u : U) : symK u ≠ SK a b := by
  unfold SK; split <;> simp

/-- A shared key `SK a b` is not a `symK'` key. -/
@[simp] theorem SK_ne_symK' (a b : T U) (u : U) : SK a b ≠ symK' u := by
  unfold SK; split <;> simp

/-- A shared key `SK a b` is not a `symK'` key. -/
@[simp] theorem symK'_ne_SK (a b : T U) (u : U) : symK' u ≠ SK a b := by
  unfold SK; split <;> simp

/-- A shared key `SK a b` is not a `symKA` key. -/
@[simp] theorem SK_ne_symKA (a b : T U) (u : U) : SK a b ≠ symKA u := by
  unfold SK; split <;> simp

/-- A shared key `SK a b` is not a `symKA` key. -/
@[simp] theorem symKA_ne_SK (a b : T U) (u : U) : symKA u ≠ SK a b := by
  unfold SK; split <;> simp

/-- A shared key `SK a b` is not a `pubK` key. -/
@[simp] theorem SK_ne_pubK (a b : T U) (c : T U) : SK a b ≠ pubK c := by
  unfold SK; split <;> simp

/-- A shared key `SK a b` is not a `pubK` key. -/
@[simp] theorem pubK_ne_SK (a b : T U) (c : T U) : pubK c ≠ SK a b := by
  unfold SK; split <;> simp

/-- A shared key `SK a b` is not a `privK` key. -/
@[simp] theorem SK_ne_privK (a b : T U) (c : T U) : SK a b ≠ privK c := by
  unfold SK; split <;> simp

/-- A shared key `SK a b` is not a `privK` key. -/
@[simp] theorem privK_ne_SK (a b : T U) (c : T U) : privK c ≠ SK a b := by
  unfold SK; split <;> simp

/-- A public key is not a shared key. -/
@[simp] theorem PK_ne_SK (a b c : T U) : PK a ≠ SK b c := by
  unfold PK SK; split <;> simp

/-- A shared key is not a public key. -/
@[simp] theorem SK_ne_PK (a b c : T U) : SK b c ≠ PK a := by
  unfold PK SK; split <;> simp

end SharedKeys

/-! ### Extension of the term tactics -/

/-- `term_tactic_in h` on `UTerms`: decompose the equations between terms in `h`
(Rocq `term_tactic_in` of `UTermsTactics`). -/
macro_rules
  | `(tactic| term_tactic_in $h) => `(tactic| simp only [A_T_iff, A_K_iff, PKerase, SKerase,
      concat_iff, cipher_iff, T.text.injEq, K.symK.injEq, K.symK'.injEq, K.symKA.injEq,
      K.symKP.injEq, K.pubK.injEq, K.privK.injEq, K.inv_inj, reduceCtorEq,
      PK_ne_symK, symK_ne_PK, PK_ne_symK', symK'_ne_PK, PK_ne_symKA, symKA_ne_PK,
      PK_ne_symKP, symKP_ne_PK, PK_ne_privK, privK_ne_PK, SK_ne_symK, symK_ne_SK,
      SK_ne_symK', symK'_ne_SK, SK_ne_symKA, symKA_ne_SK, SK_ne_pubK, pubK_ne_SK,
      SK_ne_privK, privK_ne_SK, PK_ne_SK, SK_ne_PK] at $h:ident)

/-- `term_tactic` on `UTerms`: decompose the equations between terms in the goal
(Rocq `term_tactic` of `UTermsTactics`). -/
macro_rules
  | `(tactic| term_tactic) => `(tactic| simp only [A_T_iff, A_K_iff, PKerase, SKerase,
      concat_iff, cipher_iff, T.text.injEq, K.symK.injEq, K.symK'.injEq, K.symKA.injEq,
      K.symKP.injEq, K.pubK.injEq, K.privK.injEq, K.inv_inj, reduceCtorEq,
      PK_ne_symK, symK_ne_PK, PK_ne_symK', symK'_ne_PK, PK_ne_symKA, symKA_ne_PK,
      PK_ne_symKP, symKP_ne_PK, PK_ne_privK, privK_ne_PK, SK_ne_symK, symK_ne_SK,
      SK_ne_symK', symK'_ne_SK, SK_ne_symKA, symKA_ne_SK, SK_ne_pubK, pubK_ne_SK,
      SK_ne_privK, privK_ne_SK, PK_ne_SK, SK_ne_PK])

end StrandsLean.Original.UTerms
