/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Instances/UTerms.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.Strands
public import StrandsLean.Common.SimpAttrs

@[expose] public section

/-!
# Terms of the original strand spaces paper

Concrete implementation of terms, following the original Strand Spaces paper
[IEEE S&P'98]. We assume a universe `U` with a decidable linear order. Atomic terms
`T U` (texts) and keys `K U` are built from `U`; `k⁻¹` is the inverse of key `k`. Terms
`𝔸 U` are defined inductively from texts and keys using an encryption and a pairing
constructor. Recall that `τ` (from `Strands.lean`) represents a void term which never
appears in actual protocol traces.

_Note_: terms can be extended as needed. Proofs over strands, bundles and minimality
(i.e., proof techniques) are independent of terms and do not need to be modified or
reproved if terms are modified.

## Main definitions

* `UTerms.T U`: texts, `T.text u` (Rocq `T`, `Text`).
* `UTerms.K U`: keys: three disjoint classes of symmetric keys `symK`, `symK'`, `symKA`
  (the last one always available to the penetrator), shared keys `symKP a b`, and
  public/private keys `pubK a`/`privK a` (Rocq `SymK`, `SymK'`, `SymKA`, `SymKP`, `PubK`,
  `PrivK`).
* `K.inv`, written `k⁻¹` (an `Inv` instance), `PK a`, `SK a b` (with `SK a b = SK b a`).
* `UTerms.𝔸 U`: terms (Rocq `𝔸`, constructors `A_τ`, `A_T`, `A_K`, `A_encr`, `A_join`
  ↦ `τ`, `text`, `key`, `encr`, `join`).
* `UTerms.Subterm`: the subterm relation (it does not enter keys).
* the `TermSig (𝔸 U)` instance.

## Notation (scoped in `StrandsLean.Original`)

| Rocq | Lean |
|---|---|
| `$t`, `#k` | `t`, `k` (coercions `T U → 𝔸 U`, `K U → 𝔸 U`), or `↑t`, `↑k` |
| `k⁻¹` | `k⁻¹` (`Inv (K U)`); as a term: `↑k⁻¹` (= `𝔸.key k⁻¹`) |
| `⟨ m ⟩_ k` | `⟪m⟫_k` (write `⟪m⟫_(SK A B)` for compound keys) |
| `a ⋅ b` | `a ⋅ b` (left associative, level 60, as in Rocq: `a ⋅ b ⋅ c = (a ⋅ b) ⋅ c`) |

So a trace is written `[⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)]`.

## Main statements

* `SK_symmetric`, `SK_bidirectional`, `SK_injective`, `PK_injective`, `eq_then_sub`.
* `subterm_τ`, `subterm_text`, `subterm_key`, `subterm_encr`, `subterm_join`: the
  equations of `⊏` (simp lemmas, also in `term_simps`).

## Implementation notes

* The Rocq universe module type `UniverseSig` (`U`, `U_leb` total and antisymmetric,
  decidable equality; `Common/Universe.v`) becomes `[LinearOrder U]`, and
  `UniverseNat` (`Common/UniverseNat.v`) becomes `ℕ`: neither needs a Lean file.
* The Rocq module `UTerm (Un : UniverseSig)` becomes the namespace `UTerms` with types
  parameterized by `U`. The default instance (`DefaultInstances.lean`) fixes `U := ℕ` and
  provides the abbreviations `T`, `K`, `𝔸` used by the case studies.
* `$t`/`#k` clash with Lean syntax: texts and keys coerce into terms instead (`@[coe]`
  constructors, so they are displayed as `↑t`). `⟨m⟩_K` clashes with anonymous
  constructors, hence `⟪m⟫_K`. `inv` is the `Inv` instance of keys, so `k⁻¹` is
  Mathlib's notation.
* The notation `⋅`, `⟪m⟫_k` is scoped in `StrandsLean.Original`, not `StrandsLean`:
  the CPSA terms (`CPSA/Instances/UTerms.lean`) have their own `⋅` and `⟪m⟫_k`, so
  `open StrandsLean` alone activates neither; write `open StrandsLean Original`.
* `T_leb` becomes the order `a ≤ b ↔ a.val ≤ b.val` on texts.
* The `*_eq_dec`, `A_subterm_dec` and `dec_*` lemmas become `DecidableEq`/`Decidable`
  instances; the `Terms_decidability` hint database is not needed (Lean is classical).
* `free_encr` (commented out in Rocq) is the constructor injectivity `𝔸.encr.injEq`.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998.
* Rocq: `Original/Instances/UTerms.v`, `Common/Universe.v`, `Common/UniverseNat.v`.
-/

namespace StrandsLean.Original.UTerms

/-! ### Texts and keys -/

/-- Atomic terms (texts) built on the universe `U` (Rocq `T`, constructor `Text`). -/
structure T (U : Type) where
  /-- A text from an element of the universe (Rocq `Text`). -/
  text ::
  /-- The underlying element of the universe. -/
  val : U
  deriving DecidableEq, Repr

variable {U : Type}

section Order

variable [LinearOrder U]

/-- Texts are ordered by their underlying element (Rocq `T_leb`). -/
instance : LE (T U) := ⟨fun a b ↦ a.val ≤ b.val⟩

/-- The order on texts is decidable. -/
instance (a b : T U) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))

/-- Texts are compared by their underlying element. -/
theorem T.le_def {a b : T U} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- The order on texts is antisymmetric (Rocq `T_leb_antisymmetric`). -/
theorem T_leb_antisymmetric {a b : T U} (h : a ≤ b) (h' : b ≤ a) : a = b := by
  cases a; cases b; simp only [T.le_def] at h h'; congr; exact le_antisymm h h'

/-- The order on texts is total (Rocq `T_leb_total`). -/
theorem T_leb_total (a b : T U) : a ≤ b ∨ b ≤ a := le_total a.val b.val

end Order

/-- Keys. We have three disjoint classes of symmetric keys, which is useful, e.g., in the
KMP example (Rocq `K`). -/
inductive K (U : Type) where
  /-- Symmetric keys, first class (Rocq `SymK`). -/
  | symK : U → K U
  /-- Symmetric keys, second class (Rocq `SymK'`). -/
  | symK' : U → K U
  /-- Symmetric keys always available to the penetrator (Rocq `SymKA`). -/
  | symKA : U → K U
  /-- Symmetric keys shared by two principals; use `SK` (Rocq `SymKP`). -/
  | symKP : T U → T U → K U
  /-- Public keys; use `PK` (Rocq `PubK`). -/
  | pubK : T U → K U
  /-- Private keys (Rocq `PrivK`). -/
  | privK : T U → K U
  deriving DecidableEq, Repr

namespace K

/-- The inverse of a key: symmetric keys are their own inverse, public and private keys
are each other's inverse (Rocq `inv`, notation `k⁻¹`). -/
def inv : K U → K U
  | symK a => symK a
  | symK' a => symK' a
  | symKA a => symKA a
  | symKP a b => symKP a b
  | pubK a => privK a
  | privK a => pubK a

/-- `k⁻¹` is the inverse key `K.inv k`. -/
instance : Inv (K U) := ⟨inv⟩

/-- `k⁻¹` unfolds to `K.inv k`. -/
theorem inv_def (k : K U) : k⁻¹ = k.inv := rfl

/-- Symmetric keys are their own inverse. -/
@[simp, term_simps] theorem inv_symK (a : U) : (symK a)⁻¹ = symK a := rfl
/-- Symmetric keys are their own inverse. -/
@[simp, term_simps] theorem inv_symK' (a : U) : (symK' a)⁻¹ = symK' a := rfl
/-- Symmetric keys are their own inverse. -/
@[simp, term_simps] theorem inv_symKA (a : U) : (symKA a)⁻¹ = symKA a := rfl
/-- Shared keys are their own inverse. -/
@[simp, term_simps] theorem inv_symKP (a b : T U) : (symKP a b)⁻¹ = symKP a b := rfl
/-- The inverse of a public key is the private key. -/
@[simp, term_simps] theorem inv_pubK (a : T U) : (pubK a)⁻¹ = privK a := rfl
/-- The inverse of a private key is the public key. -/
@[simp, term_simps] theorem inv_privK (a : T U) : (privK a)⁻¹ = pubK a := rfl

/-- Key inversion is an involution. -/
@[simp] theorem inv_inv (k : K U) : k⁻¹⁻¹ = k := by cases k <;> rfl

/-- Key inversion is injective. -/
@[simp] theorem inv_inj {k k' : K U} : k⁻¹ = k'⁻¹ ↔ k = k' :=
  ⟨fun h ↦ by rw [← inv_inv k, h, inv_inv], fun h ↦ h ▸ rfl⟩

end K

open K

/-- The public key of a principal (Rocq `PK`). -/
def PK (a : T U) : K U := pubK a

/-- `PK` is injective (Rocq `PK_injective`). -/
theorem PK_injective {a b : T U} (h : PK a = PK b) : a = b := by
  simpa [PK] using h

section SharedKeys

variable [LinearOrder U]

/-- The symmetric key shared by `a` and `b`, normalized so that `SK a b = SK b a`
(Rocq `SK`). -/
def SK (a b : T U) : K U := if a ≤ b then symKP a b else symKP b a

/-- Shared keys are symmetric: they are their own inverse (Rocq `SK_symmetric`). -/
theorem SK_symmetric (a b : T U) : SK a b = (SK a b)⁻¹ := by
  unfold SK; split <;> rfl

/-- Shared keys do not depend on the order of the principals (Rocq `SK_bidirectional`). -/
theorem SK_bidirectional (a b : T U) : SK a b = SK b a := by
  unfold SK
  by_cases hab : a ≤ b <;> by_cases hba : b ≤ a <;> simp only [hab, hba, ite_true, ite_false]
  · rw [T_leb_antisymmetric hab hba]
  · exact absurd (T_leb_total a b) (by tauto)

/-- `SK` is injective up to the order of the principals (Rocq `SK_injective`). -/
theorem SK_injective {a b a' b' : T U} (h : SK a b = SK a' b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  unfold SK at h; split at h <;> split at h <;> simp_all [and_comm]

end SharedKeys

/-! ### Terms -/

/-- Terms, generated inductively from texts and keys by encryption and pairing
(Rocq `𝔸`). -/
inductive 𝔸 (U : Type) where
  /-- The void term `τ`, which never appears in protocol traces (Rocq `A_τ`). -/
  | τ : 𝔸 U
  /-- A text as a term, written `↑t` or just `t` (Rocq `A_T`, notation `$t`). -/
  | text : T U → 𝔸 U
  /-- A key as a term, written `↑k` or just `k` (Rocq `A_K`, notation `#k`). -/
  | key : K U → 𝔸 U
  /-- Encryption of `m` with key `k`, written `⟪m⟫_k` (Rocq `A_encr`, notation `⟨m⟩_k`). -/
  | encr : K U → 𝔸 U → 𝔸 U
  /-- Pairing, written `a ⋅ b` (Rocq `A_join`). -/
  | join : 𝔸 U → 𝔸 U → 𝔸 U
  deriving DecidableEq, Repr

attribute [coe] 𝔸.text 𝔸.key

/-- Texts are terms (Rocq notation `$t`). -/
instance : Coe (T U) (𝔸 U) := ⟨𝔸.text⟩
/-- Keys are terms (Rocq notation `#k`). -/
instance : Coe (K U) (𝔸 U) := ⟨𝔸.key⟩

end StrandsLean.Original.UTerms

namespace StrandsLean.Original

open UTerms

@[inherit_doc] scoped infixl:60 " ⋅ " => 𝔸.join
@[inherit_doc] scoped notation:max "⟪" m "⟫_" k:max => 𝔸.encr k m

end StrandsLean.Original

namespace StrandsLean.Original.UTerms

variable {U : Type}

/-! ### Subterms -/

/-- The subterm relation: `a` is a subterm of `a'`. Encryption keys are not entered
(Rocq `subterm`). -/
def Subterm (a : 𝔸 U) : 𝔸 U → Prop
  | .τ => a = .τ
  | .text t => a = .text t
  | .key k => a = .key k
  | .encr k g => a = .encr k g ∨ Subterm a g
  | .join g h => a = .join g h ∨ Subterm a g ∨ Subterm a h

/-- The subterm relation is decidable (Rocq `A_subterm_dec`). -/
instance instDecidableSubterm [DecidableEq U] (a : 𝔸 U) : (a' : 𝔸 U) → Decidable (Subterm a a')
  | .τ | .text _ | .key _ => inferInstanceAs (Decidable (a = _))
  | .encr _ g =>
    have := instDecidableSubterm a g
    inferInstanceAs (Decidable (_ ∨ _))
  | .join g h =>
    have := instDecidableSubterm a g
    have := instDecidableSubterm a h
    inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Terms `𝔸 U` form a term signature: the subterm relation is `Subterm` and the void
term is `𝔸.τ` (Rocq: `UTermSig <: TermSig` with `A := 𝔸`, `τ := A_τ`). -/
instance instTermSig [DecidableEq U] : TermSig (𝔸 U) where
  subterm := Subterm
  τ := .τ

variable [DecidableEq U]

/-- The void term of `𝔸 U` is `𝔸.τ`. -/
@[simp, term_simps] theorem τ_eq : (τ : 𝔸 U) = 𝔸.τ := rfl

/-- `⊏` on `𝔸 U` is `Subterm`. -/
theorem subterm_iff {a a' : 𝔸 U} : a ⊏ a' ↔ Subterm a a' := Iff.rfl

/-- Only `τ` is a subterm of `τ`. -/
@[simp, term_simps] theorem subterm_τ {a : 𝔸 U} : a ⊏ 𝔸.τ ↔ a = .τ := Iff.rfl
/-- Only a text is a subterm of itself. -/
@[simp, term_simps] theorem subterm_text {a : 𝔸 U} {t : T U} :
    a ⊏ (t : 𝔸 U) ↔ a = t := Iff.rfl
/-- Only a key is a subterm of itself. -/
@[simp, term_simps] theorem subterm_key {a : 𝔸 U} {k : K U} :
    a ⊏ (k : 𝔸 U) ↔ a = k := Iff.rfl
/-- The subterms of `⟪g⟫_k` are itself and the subterms of `g` (not of `k`). -/
@[simp, term_simps] theorem subterm_encr {a g : 𝔸 U} {k : K U} :
    a ⊏ ⟪g⟫_k ↔ a = ⟪g⟫_k ∨ a ⊏ g := Iff.rfl
/-- The subterms of `g ⋅ h` are itself and the subterms of `g` and `h`. -/
@[simp, term_simps] theorem subterm_join {a g h : 𝔸 U} :
    a ⊏ g ⋅ h ↔ a = g ⋅ h ∨ a ⊏ g ∨ a ⊏ h := Iff.rfl

/-- Subterm is reflexive (Rocq `eq_then_sub`). -/
theorem eq_then_sub (a : 𝔸 U) : a ⊏ a := by
  cases a <;> simp

/-- Subterm is transitive. -/
theorem subterm_trans {a b c : 𝔸 U} (hab : a ⊏ b) (hbc : b ⊏ c) : a ⊏ c := by
  induction c with
  | τ | text | key => simp_all
  | encr k g ih => simp only [subterm_encr] at hbc ⊢; rcases hbc with rfl | h <;> simp_all
  | join g h ihg ihh =>
    simp only [subterm_join] at hbc ⊢; rcases hbc with rfl | h | h <;> simp_all

end StrandsLean.Original.UTerms
