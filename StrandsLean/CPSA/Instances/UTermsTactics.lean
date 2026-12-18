/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/Instances/UTermsTactics.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.StrandsTactics
public import StrandsLean.CPSA.Instances.UTerms

@[expose] public section

/-!
# Term tactics for the CPSA messages

The term-dependent part of `simplify_prop` for the messages `Mesg U` of `UTerms.lean`: it
decomposes equations between messages (Rocq module `UTermsTactics`, an instance of
`TermTacticsSig`).

## Main statements

* `M_Name_iff`, `M_Text_iff`, `M_Data_iff`, `M_Tag_iff`, `M_Skey_iff`, `M_Akey_iff`,
  `PKerase`, `PKerase_s`, `SKerase`, `concat_iff`, `cipher_iff`, `hash_iff`: injectivity
  of the message constructors and of `K`, `Ks` and `Bltk`.
* `Bltk_ne_skey`, `skey_ne_Bltk`: `Bltk a b` is not an atomic symmetric key.

## Main tactics

The rules below extend the hooks `term_tactic_in h` and `term_tactic` of
`StrandsTactics.lean`: they rewrite with the lemmas above, constructor injectivity and
constructor disjointness (`reduceCtorEq`).

## Implementation notes

Rocq matches the two sides `X = Y` of an equation and rewrites with the corresponding
lemma, or, for two messages, tries to prove `X = Y ↔ False` by `easy`
(i.e. `discriminate`). In Lean, a single `simp only` call does all of this on the whole
hypothesis. `K` and `Ks` are reducible, so the constructor lemmas of `pubk`/`pubks`
apply to them directly; `Bltk` is an `if`, hence the explicit lemmas `Bltk_ne_skey` (which
Rocq's `discriminate` cannot prove). As in `Original/Instances/UTermsTactics.lean`, the
inverse injectivity lemmas (`Inv_bijective`, `Akey.inv_inj`), commented out in Rocq, are
included.

## References

* Rocq: `CPSA/Instances/UTermsTactics.v`.
-/

namespace StrandsLean.CPSA.UTerms

open scoped StrandsLean.CPSA

open Akey Skey

variable {U : Type}

/-! ### Injectivity -/

/-- Names are equal as messages iff they are equal (Rocq `M_Name_iff`). -/
theorem M_Name_iff (a b : Name U) : (a : Mesg U) = b ↔ a = b := by
  simp only [Mesg.name.injEq]

/-- Texts are equal as messages iff they are equal (Rocq `M_Text_iff`). -/
theorem M_Text_iff (a b : Text U) : (a : Mesg U) = b ↔ a = b := by
  simp only [Mesg.text.injEq]

/-- Data are equal as messages iff they are equal (Rocq `M_Data_iff`). -/
theorem M_Data_iff (a b : Data U) : (a : Mesg U) = b ↔ a = b := by
  simp only [Mesg.data.injEq]

/-- Tags are equal as messages iff they are equal (Rocq `M_Tag_iff`). -/
theorem M_Tag_iff (a b : Tag U) : (a : Mesg U) = b ↔ a = b := by
  simp only [Mesg.tag.injEq]

/-- Symmetric keys are equal as messages iff they are equal (Rocq `M_Skey_iff`). -/
theorem M_Skey_iff (a b : Skey U) : (a : Mesg U) = b ↔ a = b := by
  simp only [Mesg.skey.injEq]

/-- Asymmetric keys are equal as messages iff they are equal (Rocq `M_Akey_iff`). -/
theorem M_Akey_iff (a b : Akey U) : (a : Mesg U) = b ↔ a = b := by
  simp only [Mesg.akey.injEq]

/-- Public keys are equal iff their owners are (Rocq `PKerase`). -/
theorem PKerase (a b : Name U) : K a = K b ↔ a = b :=
  ⟨PK_injective, fun h ↦ h ▸ rfl⟩

/-- Public s-keys with the same tag are equal iff their owners are (Rocq `PKerase_s`). -/
theorem PKerase_s (a b : Name U) (t : Tag U) : Ks t a = Ks t b ↔ a = b :=
  ⟨PK_injective_s, fun h ↦ h ▸ rfl⟩

/-- Bidirectional long-term keys are equal iff they are shared by the same names, in any
order (Rocq `SKerase`). -/
theorem SKerase [LinearOrder U] (a b a' b' : Name U) :
    Bltk a b = Bltk a' b' ↔ (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  refine ⟨SK_injective, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · exact SK_bidirectional _ _

/-- Pairs are equal iff their components are (Rocq `concat_iff`). -/
theorem concat_iff (a b c d : Mesg U) : a ⋅ b = c ⋅ d ↔ a = c ∧ b = d := by
  simp only [Mesg.pair.injEq]

/-- Ciphertexts are equal iff their plaintexts and keys are (Rocq `cipher_iff`). -/
theorem cipher_iff (a a' k k' : Mesg U) : ⟪a⟫_k = ⟪a'⟫_k' ↔ a = a' ∧ k = k' := by
  rw [Mesg.encr.injEq, and_comm]

/-- Hashes are equal iff the hashed messages are (Rocq `hash_iff`). -/
theorem hash_iff (a a' : Mesg U) : ♯a = ♯a' ↔ a = a' := by
  simp only [Mesg.hash.injEq]

/-! ### Disjointness of `Bltk` from atomic symmetric keys -/

section SharedKeys

variable [LinearOrder U]

/-- A bidirectional long-term key is not an atomic symmetric key. -/
@[simp] theorem Bltk_ne_skey (a b : Name U) (u : U) : Bltk a b ≠ skey u := by
  unfold Bltk; split <;> simp

/-- A bidirectional long-term key is not an atomic symmetric key. -/
@[simp] theorem skey_ne_Bltk (a b : Name U) (u : U) : skey u ≠ Bltk a b := by
  unfold Bltk; split <;> simp

end SharedKeys

/-! ### Extension of the term tactics -/

/-- `term_tactic_in h` on the CPSA messages: decompose the equations between messages in
`h` (Rocq `term_tactic_in` of `CPSA/Instances/UTermsTactics`). -/
macro_rules
  | `(tactic| term_tactic_in $h) => `(tactic| simp only [M_Name_iff, M_Text_iff, M_Data_iff,
      M_Tag_iff, M_Skey_iff, M_Akey_iff, PKerase, PKerase_s, SKerase, concat_iff, cipher_iff,
      hash_iff, Inv_bijective, Akey.inv_inj, Name.mkName.injEq, Text.mkText.injEq,
      Data.mkData.injEq, Tag.mkTag.injEq, Skey.skey.injEq, Skey.ltk.injEq, Akey.akey.injEq,
      Akey.akeyInv.injEq, Akey.pubk.injEq, Akey.pubks.injEq, Akey.privk.injEq,
      Akey.privks.injEq, reduceCtorEq, Bltk_ne_skey, skey_ne_Bltk] at $h:ident)

/-- `term_tactic` on the CPSA messages: decompose the equations between messages in the
goal (Rocq `term_tactic` of `CPSA/Instances/UTermsTactics`). -/
macro_rules
  | `(tactic| term_tactic) => `(tactic| simp only [M_Name_iff, M_Text_iff, M_Data_iff,
      M_Tag_iff, M_Skey_iff, M_Akey_iff, PKerase, PKerase_s, SKerase, concat_iff, cipher_iff,
      hash_iff, Inv_bijective, Akey.inv_inj, Name.mkName.injEq, Text.mkText.injEq,
      Data.mkData.injEq, Tag.mkTag.injEq, Skey.skey.injEq, Skey.ltk.injEq, Akey.akey.injEq,
      Akey.akeyInv.injEq, Akey.pubk.injEq, Akey.pubks.injEq, Akey.privk.injEq,
      Akey.privks.injEq, reduceCtorEq, Bltk_ne_skey, skey_ne_Bltk])

end StrandsLean.CPSA.UTerms
