/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/Instances/Penetrator.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.CPSA.Instances.DefaultInstances

@[expose] public section

/-!
# CPSA penetrator strands

The penetrator (attacker) over the CPSA message algebra, and the penetrator bound: basic
values that are not known to the penetrator and never originate on regular strands never
occur in a bundle.

## Main definitions

* `PenetratorStrand KP s`: `s` is a penetrator strand for the set `KP` of basic values
  initially known to the penetrator (Rocq `penetrator_strand`), with constructors `ptM`,
  `ptC`, `ptS`, `ptE`, `ptD`, `ptH` (Rocq `PT_M`, …, `PT_H`).
* `PenetratorNode`, `NeverOriginatesRegular`, `OriginatesRegular`.

## Main statements

* `penetrator_bound_set`, `penetrator_bound`: the penetrator bound.
* `penetrator_never_learn_secure_decryption_key`,
  `penetrator_never_learn_secure_encryption_key`: corollaries for D and E strands.

## Implementation notes

* Rocq's section variable `K__P` is an explicit argument `KP` of the definitions, as in
  `Original/Instances/Penetrator.lean`.
* Unlike the original penetrator, CPSA's has no flush or tee strands, a single `M` strand
  emitting any known basic value (names, texts, data, tags and keys alike), and a hashing
  strand `H`; encryption keys are arbitrary messages.
* The case analysis on penetrator strands uses `simplify_prop` on the `Mpt`
  characterization of `MinimalMPT.lean`, as in Rocq.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Def. 2.7 and Prop. 3.3.
* Rocq: `CPSA/Instances/Penetrator.v`.
-/

namespace StrandsLean.CPSA

open Node Bundle

/-! ### Penetrator strands -/

section PenetratorStrands

variable (KP : Mesg → Prop)

/-- Penetrator traces, parameterized by the set `KP` of basic values known to the
penetrator (Rocq `penetrator_strand`). -/
inductive PenetratorStrand : Strand → Prop
  /-- Emit a basic value known to the penetrator (Rocq `PT_M`). -/
  | ptM (m : Mesg) (i : ℕ) : IsBasic m → KP m → PenetratorStrand (i, [⊕ m])
  /-- Concatenation (Rocq `PT_C`). -/
  | ptC (g h : Mesg) (i : ℕ) : PenetratorStrand (i, [⊖ g, ⊖ h, ⊕ g ⋅ h])
  /-- Separation (Rocq `PT_S`). -/
  | ptS (g h : Mesg) (i : ℕ) : PenetratorStrand (i, [⊖ g ⋅ h, ⊕ g, ⊕ h])
  /-- Encryption (Rocq `PT_E`). -/
  | ptE (k h : Mesg) (i : ℕ) : PenetratorStrand (i, [⊖ k, ⊖ h, ⊕ ⟪h⟫_k])
  /-- Decryption (Rocq `PT_D`). -/
  | ptD (k h : Mesg) (i : ℕ) : PenetratorStrand (i, [⊖ k⁻¹, ⊖ ⟪h⟫_k, ⊕ h])
  /-- Hashing (Rocq `PT_H`). -/
  | ptH (m : Mesg) (i : ℕ) : PenetratorStrand (i, [⊖ m, ⊕ ♯m])

/-- An embedded-trace strand `(i, α)` has trace `α` (Rocq `strand_trace`). -/
theorem strand_trace {i : ℕ} {α : List (SignedTerm Mesg)} {s : Strand} (h : (i, α) = s) :
    α = tr s := by
  subst h; rfl

/-- A node of a penetrator strand (Rocq `penetrator_node`). -/
def PenetratorNode (n : Node Strand) : Prop := PenetratorStrand KP n.strand

/-- Message `m` only originates on penetrator nodes of `C`
(Rocq `never_originates_regular`). -/
def NeverOriginatesRegular (m : Mesg) (C : Bundle Strand) : Prop :=
  ∀ n, n ∈ C → Originates m n → PenetratorNode KP n

/-- Message `m` originates on a regular node of `C` (Rocq `originates_regular`). -/
def OriginatesRegular (m : Mesg) (C : Bundle Strand) : Prop :=
  ∃ n, n ∈ C ∧ Originates m n ∧ ¬ PenetratorNode KP n

end PenetratorStrands

/-! ### The penetrator bound -/

section PenetratorBound

variable {B : Bundle Strand} (hB : IsBundle B)
include hB

/-- If the basic value `k_R` is not known to the penetrator and never originates on regular
strands, no node of the bundle contains it (Rocq `penetrator_bound_set`). -/
theorem penetrator_bound_set (KP : Mesg → Prop) (k_R : Mesg) (hbasic : IsBasic k_R)
    (hnpen : ¬ KP k_R) (hknreg : NeverOriginatesRegular KP k_R B) : nsubt B k_R = [] := by
  by_contra hne
  -- by Lemma 2.6 the set of nodes containing `k_R` has a minimal element `m` ...
  obtain ⟨m, hin, hmin⟩ := exists_minimal_bundle hB hne
  -- ... where `k_R` originates (Lemma 2.8) ...
  have horig := minimal_then_originates hB hin hmin
  -- ... so `m` is a penetrator node by assumption
  have hpen := hknreg m (Nsubtiff_inC_p.mp hin).1 horig
  obtain ⟨s, j⟩ := m
  -- on each penetrator trace, a basic `k_R` can only originate on an `M` strand
  unfold PenetratorNode at hpen
  cases hpen with
  | ptM t i ht hKP =>
    have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt
    -- `k_R ⊏ t` with `t` basic, so `k_R = t`, which is known to the penetrator
    exact hnpen (ingredient_of_isBasic ht Hand ▸ hKP)
  | _ =>
    have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt

/-- Nodes of penetrator strands never contain a basic value that is not known to the
penetrator and never originates on regular strands (Rocq `penetrator_bound`). -/
theorem penetrator_bound (KP : Mesg → Prop) (k_R : Mesg) (hbasic : IsBasic k_R)
    (hnpen : ¬ KP k_R) (hknreg : NeverOriginatesRegular KP k_R B) (p : Node Strand)
    (hp : p ∈ B) (_ : PenetratorNode KP p) : ¬ k_R ⊏ unsTerm p := fun hsub ↦ by
  have hin : p ∈ nsubt B k_R := Nsubtiff_inC_p.mpr ⟨hp, hsub⟩
  rw [penetrator_bound_set hB KP k_R hbasic hnpen hknreg] at hin
  simp at hin

/-- As a corollary of the penetrator bound, a decryption key that is basic, not known to
the penetrator and never originates on regular strands can never be learned by the
penetrator: a `D` strand cannot use it
(Rocq `penetrator_never_learn_secure_decryption_key`). -/
theorem penetrator_never_learn_secure_decryption_key (KP : Mesg → Prop) (s : Strand)
    (h k k' : Mesg) (hnever : NeverOriginatesRegular KP k'⁻¹ B)
    (hpen : PenetratorStrand KP s) (htr : [⊖ k⁻¹, ⊖ ⟪h⟫_k, ⊕ h] = tr s)
    (hin : ⟨s, 0⟩ ∈ B)
    (hbasic : IsBasic k'⁻¹) (hnpen : ¬ KP k'⁻¹) : k ≠ k' := by
  have hbound := penetrator_bound hB KP _ hbasic hnpen hnever _ hin hpen
  rintro rfl
  simp only [unsTerm, term, ← htr, strands_simp] at hbound
  exact hbound (eq_then_sub _)

/-- As a corollary of the penetrator bound, an encryption key that is basic, not known to
the penetrator and never originates on regular strands can never be learned by the
penetrator: an `E` strand cannot use it
(Rocq `penetrator_never_learn_secure_encryption_key`). -/
theorem penetrator_never_learn_secure_encryption_key (KP : Mesg → Prop) (s : Strand)
    (h k k' : Mesg) (hnever : NeverOriginatesRegular KP k' B) (hpen : PenetratorStrand KP s)
    (htr : [⊖ k, ⊖ h, ⊕ ⟪h⟫_k] = tr s) (hin : ⟨s, 0⟩ ∈ B) (hbasic : IsBasic k')
    (hnpen : ¬ KP k') : k ≠ k' := by
  have hbound := penetrator_bound hB KP _ hbasic hnpen hnever _ hin hpen
  rintro rfl
  simp only [unsTerm, term, ← htr, strands_simp] at hbound
  exact hbound (eq_then_sub _)

end PenetratorBound

end StrandsLean.CPSA
