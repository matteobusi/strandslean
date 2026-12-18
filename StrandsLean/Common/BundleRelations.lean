/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/BundleRelations.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.Strands

@[expose] public section

/-!
# The causal orders `≺` and `⪯` of an edge set

For any edge set `E` (not necessarily the edges of a bundle) we define
`E ⊢ n ≺ n'` as the transitive closure and `E ⊢ n ⪯ n'` as the reflexive-transitive
closure of `E`. Rocq defines them as inductive types; here they are Mathlib's
`Relation.TransGen` and `Relation.ReflTransGen`, so the whole Mathlib API applies.

## Main definitions

* `EdgeRel E n n'`: the relation "`(n, n')` is an edge of `E`".
* `BundleLt E`, notation `E ⊢ n₁ ≺ n₂`: the transitive closure of `EdgeRel E`
  (Rocq `bundle_lt`).
* `BundleLe E`, notation `E ⊢ n₁ ⪯ n₂`: the reflexive-transitive closure of `EdgeRel E`
  (Rocq `bundle_le`).

## Main statements

* `bundle_lt_one`, `bundle_lt_multi`, `bundle_le_zero`, `bundle_le_one`,
  `bundle_le_multi`: the Rocq constructors of `≺` and `⪯`, as theorems.
* `bundle_le_iff`, `bundle_lt_iff`: decomposition of `≺` and `⪯` for an edge added
  in front of an edge set.
* `bundleLeDec`, `bundleLtDec`: `⪯` and `≺` are decidable on finite edge sets.
* `bundle_le_antisymm_acyclic`: `⪯` is antisymmetric on acyclic edge sets.

## Implementation notes

* The Rocq inductive types `bundle_lt` and `bundle_le` are replaced by Mathlib's
  `Relation.TransGen` and `Relation.ReflTransGen`, so their API (`.single`, `.tail`,
  `.trans`, `.mono`, …) applies. The Rocq constructors are kept as theorems
  (`bundle_lt_one`, …) for grep-ability.
* `≺` is decidable on any edge set. Rocq derives this from acyclicity (`bundle_lt_dec`);
  here the decision procedure of `bundleLtDec` only inspects the first step of a path, so
  no acyclicity hypothesis is needed.
* The decidability lemmas are instances (`bundleLeDec`, `bundleLtDec`, and the
  `DecidableRel (EdgeRel E)` instance), defined by recursion on the edge list.
* Antisymmetry of `⪯` needs acyclicity, so it is stated with an explicit hypothesis
  `∀ n, ¬ E ⊢ n ≺ n`.

## References

* *Strands Rocq: Why is a Security Protocol Correct, Mechanically?*,
  CSF 2025, Section 2 (causal orders of bundles).
* F. J. Thayer, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security Protocol
  Correct?*, IEEE S&P 1998.
* Rocq file `Common/BundleRelations.v` of StrandsRocq.
-/

namespace StrandsLean

set_option linter.unusedSectionVars false

variable {S : Type} [DecidableEq S]

/-- The relation induced by an edge set. -/
def EdgeRel (E : EdgeSet S) (n n' : Node S) : Prop := (n, n') ∈ E

/-- `EdgeRel E` is decidable, as membership in the list `E`. -/
instance (E : EdgeSet S) : DecidableRel (EdgeRel E) := fun _ _ ↦ by
  unfold EdgeRel; infer_instance

/-- `≺`: transitive closure of `E` (Rocq `bundle_lt`). -/
abbrev BundleLt (E : EdgeSet S) : Node S → Node S → Prop := Relation.TransGen (EdgeRel E)

/-- `⪯`: reflexive-transitive closure of `E` (Rocq `bundle_le`). -/
abbrev BundleLe (E : EdgeSet S) : Node S → Node S → Prop := Relation.ReflTransGen (EdgeRel E)

@[inherit_doc] scoped notation:70 E:71 " ⊢ " n₁:71 " ≺ " n₂:71 => BundleLt E n₁ n₂
@[inherit_doc] scoped notation:70 E:71 " ⊢ " n₁:71 " ⪯ " n₂:71 => BundleLe E n₁ n₂

/-! ### The Rocq constructors -/

/-- Rocq constructor `bundle_lt_one`: a single edge of `E` is a `≺` path. -/
theorem bundle_lt_one {E : EdgeSet S} {n n' : Node S} (h : (n, n') ∈ E) : E ⊢ n ≺ n' :=
  .single h

/-- Rocq constructor `bundle_lt_multi`: `≺` is transitive. -/
theorem bundle_lt_multi {E : EdgeSet S} {n n' n'' : Node S}
    (h₁ : E ⊢ n ≺ n') (h₂ : E ⊢ n' ≺ n'') : E ⊢ n ≺ n'' :=
  h₁.trans h₂

/-- Rocq constructor `bundle_le_zero`: `⪯` is reflexive. -/
theorem bundle_le_zero (E : EdgeSet S) (n : Node S) : E ⊢ n ⪯ n := .refl

/-- Rocq constructor `bundle_le_one`: a single edge of `E` is a `⪯` path. -/
theorem bundle_le_one {E : EdgeSet S} {n n' : Node S} (h : (n, n') ∈ E) : E ⊢ n ⪯ n' :=
  .single h

/-- Rocq constructor `bundle_le_multi`: `⪯` is transitive. -/
theorem bundle_le_multi {E : EdgeSet S} {n n' n'' : Node S}
    (h₁ : E ⊢ n ⪯ n') (h₂ : E ⊢ n' ⪯ n'') : E ⊢ n ⪯ n'' :=
  h₁.trans h₂

/-! ### Basic facts -/

/-- With no edges, `⪯` is equality. -/
theorem bundle_le_inv_empty {n₁ n₂ : Node S} (h : [] ⊢ n₁ ⪯ n₂) : n₁ = n₂ := by
  induction h with
  | refl => rfl
  | tail _ h => simp [EdgeRel] at h

/-- `⪯` is monotone in the edge set: enlarging `E` preserves `⪯`. -/
theorem bundle_le_sub {m₁ m₂ : Node S} {E D : EdgeSet S} (hsub : ∀ x, x ∈ E → x ∈ D)
    (h : E ⊢ m₁ ⪯ m₂) : D ⊢ m₁ ⪯ m₂ :=
  Relation.ReflTransGen.mono (fun _ _ h ↦ hsub _ h) _ _ h

/-- Adding an edge in front of an edge set preserves `⪯`. -/
theorem bundle_le_cons (e : Edge S) {m₁ m₂ : Node S} {E : EdgeSet S}
    (h : E ⊢ m₁ ⪯ m₂) : (e :: E) ⊢ m₁ ⪯ m₂ :=
  bundle_le_sub (fun _ ↦ List.mem_cons_of_mem _) h

/-- A `⪯` relation of `D` persists in `E ∪ D`. -/
theorem bundle_le_union {m₁ m₂ : Node S} (E : EdgeSet S) {D : EdgeSet S}
    (h : D ⊢ m₁ ⪯ m₂) : (E ∪ D) ⊢ m₁ ⪯ m₂ :=
  bundle_le_sub (fun _ hx ↦ List.mem_union_right _ hx) h

/-- If `n₁ ⪯ n₂` in `E`, then either `n₁ = n₂` or both are incident to `E`. -/
theorem bundle_le_incident_to {E : EdgeSet S} {n₁ n₂ : Node S} (h : E ⊢ n₁ ⪯ n₂) :
    n₁ = n₂ ∨ (IncidentTo n₁ E ∧ IncidentTo n₂ E) := by
  induction h with
  | refl => exact .inl rfl
  | @tail b c _ hbc ih =>
    have hinc := edge_of_implies_incident_to (n := b) (n' := c) hbc
    rcases ih with rfl | ⟨h₁, _⟩
    · exact .inr hinc
    · exact .inr ⟨h₁, hinc.2⟩

/-- `≺` is monotone in the edge set. -/
theorem bundle_lt_incl {E E' : EdgeSet S} {n₁ n₂ : Node S} (hincl : ∀ e, e ∈ E → e ∈ E')
    (h : E ⊢ n₁ ≺ n₂) : E' ⊢ n₁ ≺ n₂ :=
  Relation.TransGen.mono (fun _ _ h ↦ hincl _ h) _ _ h

/-- Adding an edge in front of an edge set preserves `≺`. -/
theorem bundle_lt_cons (e : Edge S) {m₁ m₂ : Node S} {E : EdgeSet S}
    (h : E ⊢ m₁ ≺ m₂) : (e :: E) ⊢ m₁ ≺ m₂ :=
  bundle_lt_incl (fun _ ↦ List.mem_cons_of_mem _) h

/-- `≺` depends only on the edge set up to permutation. -/
theorem bundle_lt_permute {m₁ m₂ : Node S} {E E' : EdgeSet S} (hperm : E.Perm E')
    (h : E ⊢ m₁ ≺ m₂) : E' ⊢ m₁ ≺ m₂ :=
  bundle_lt_incl (fun _ ↦ hperm.mem_iff.mp) h

/-- `≺` implies `⪯`. -/
theorem bundle_lt_then_le {E : EdgeSet S} {n₁ n₂ : Node S} (h : E ⊢ n₁ ≺ n₂) : E ⊢ n₁ ⪯ n₂ :=
  h.to_reflTransGen

/-- `⪯` is either equality or `≺`. -/
theorem bundle_le_then_lt {E : EdgeSet S} {n₁ n₂ : Node S} (h : E ⊢ n₁ ⪯ n₂) :
    n₁ = n₂ ∨ E ⊢ n₁ ≺ n₂ := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
  · exact .inl h.symm
  · exact .inr h

/-- `n₁ ⪯ n₂` holds iff `n₁ = n₂` or `n₁ ≺ n₂`. -/
theorem bundle_le_iff_eq_or_lt {E : EdgeSet S} {n₁ n₂ : Node S} :
    E ⊢ n₁ ⪯ n₂ ↔ n₁ = n₂ ∨ E ⊢ n₁ ≺ n₂ :=
  ⟨bundle_le_then_lt, fun h ↦ h.elim (· ▸ .refl) bundle_lt_then_le⟩

/-- Decomposition of `⪯` for the edge set `(n₁, n₂) :: E`: `⪯` holds in `E`, or it
uses the new edge. -/
theorem bundle_le_iff {m₁ m₂ n₁ n₂ : Node S} {E : EdgeSet S} :
    ((n₁, n₂) :: E) ⊢ m₁ ⪯ m₂ ↔ E ⊢ m₁ ⪯ m₂ ∨ (E ⊢ m₁ ⪯ n₁ ∧ E ⊢ n₂ ⪯ m₂) := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl .refl
    | @tail b c _ hbc ih =>
      simp only [EdgeRel, List.mem_cons, Prod.mk.injEq] at hbc
      rcases hbc with ⟨rfl, rfl⟩ | hbc
      · rcases ih with ih | ⟨_, ih⟩
        · exact .inr ⟨ih, .refl⟩
        · exact .inr ⟨‹_›, .refl⟩
      · rcases ih with ih | ⟨h₁, h₂⟩
        · exact .inl (ih.tail hbc)
        · exact .inr ⟨h₁, h₂.tail hbc⟩
  · rintro (h | ⟨h₁, h₂⟩)
    · exact bundle_le_cons _ h
    · exact ((bundle_le_cons _ h₁).tail (List.mem_cons_self ..)).trans (bundle_le_cons _ h₂)

/-- Decomposition of `≺` for the edge set `(n₁, n₂) :: E`, as in `bundle_le_iff`. -/
theorem bundle_lt_iff {m₁ m₂ n₁ n₂ : Node S} {E : EdgeSet S} :
    ((n₁, n₂) :: E) ⊢ m₁ ≺ m₂ ↔ E ⊢ m₁ ≺ m₂ ∨ (E ⊢ m₁ ⪯ n₁ ∧ E ⊢ n₂ ⪯ m₂) := by
  constructor
  · intro h
    induction h with
    | @single c hc =>
      simp only [EdgeRel, List.mem_cons, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩ | hc
      · exact .inr ⟨.refl, .refl⟩
      · exact .inl (.single hc)
    | @tail b c _ hbc ih =>
      simp only [EdgeRel, List.mem_cons, Prod.mk.injEq] at hbc
      rcases hbc with ⟨rfl, rfl⟩ | hbc
      · rcases ih with ih | ⟨h₁, _⟩
        · exact .inr ⟨bundle_lt_then_le ih, .refl⟩
        · exact .inr ⟨h₁, .refl⟩
      · rcases ih with ih | ⟨h₁, h₂⟩
        · exact .inl (ih.tail hbc)
        · exact .inr ⟨h₁, h₂.tail hbc⟩
  · have hin : ((n₁, n₂) :: E) ⊢ n₁ ≺ n₂ := .single (List.mem_cons_self ..)
    rintro (h | ⟨h₁, h₂⟩)
    · exact bundle_lt_cons _ h
    · exact Relation.TransGen.trans_left (Relation.TransGen.trans_right
        (bundle_le_cons _ h₁) hin) (bundle_le_cons _ h₂)

/-- `⪯` is decidable on finite edge sets (Rocq `bundle_le_dec`). -/
instance bundleLeDec : (E : EdgeSet S) → (m₁ m₂ : Node S) → Decidable (E ⊢ m₁ ⪯ m₂)
  | [], m₁, m₂ =>
    decidable_of_iff (m₁ = m₂) ⟨(· ▸ .refl), bundle_le_inv_empty⟩
  | (n₁, n₂) :: E, m₁, m₂ =>
    haveI := bundleLeDec E
    decidable_of_iff (E ⊢ m₁ ⪯ m₂ ∨ (E ⊢ m₁ ⪯ n₁ ∧ E ⊢ n₂ ⪯ m₂)) bundle_le_iff.symm

/-- `≺` is decidable on finite edge sets. Rocq derives this from acyclicity
(`bundle_lt_dec`); here it holds for any edge set. -/
instance bundleLtDec (E : EdgeSet S) (m₁ m₂ : Node S) : Decidable (E ⊢ m₁ ≺ m₂) :=
  decidable_of_iff (∃ e ∈ E, e.1 = m₁ ∧ E ⊢ e.2 ⪯ m₂) (by
    unfold BundleLt; rw [Relation.TransGen.head'_iff]
    constructor
    · rintro ⟨⟨a, c⟩, he, rfl, hc⟩; exact ⟨c, he, hc⟩
    · rintro ⟨c, he, hc⟩; exact ⟨_, he, rfl, hc⟩)

/-- `⪯` is reflexive. -/
theorem bundle_le_refl (E : EdgeSet S) (n : Node S) : E ⊢ n ⪯ n := .refl

/-- `⪯` is transitive. -/
theorem bundle_le_trans (E : EdgeSet S) {n n' n'' : Node S} :
    E ⊢ n ⪯ n' → E ⊢ n' ⪯ n'' → E ⊢ n ⪯ n'' := .trans

/-- Transitivity of `⪯`, with the hypotheses in reverse order. -/
theorem bundle_le_rev_trans (E : EdgeSet S) {n n' n'' : Node S} :
    E ⊢ n' ⪯ n → E ⊢ n'' ⪯ n' → E ⊢ n'' ⪯ n :=
  fun h₁ h₂ ↦ h₂.trans h₁

/-- If the edges are acyclic (no `≺`-loop), `⪯` is antisymmetric. -/
theorem bundle_le_antisymm_acyclic {E : EdgeSet S} (hacyclic : ∀ n, ¬ E ⊢ n ≺ n)
    {n n' : Node S} (h : E ⊢ n ⪯ n') (h' : E ⊢ n' ⪯ n) : n = n' := by
  rcases bundle_le_then_lt h with rfl | hlt
  · rfl
  rcases bundle_le_then_lt h' with rfl | hlt'
  · rfl
  exact absurd (hlt.trans hlt') (hacyclic n)

/-- Antisymmetry of `⪯` under acyclicity, with the hypotheses in reverse order. -/
theorem bundle_le_rev_antisymm {E : EdgeSet S} (hacyclic : ∀ n, ¬ E ⊢ n ≺ n)
    {n n' : Node S} (h : E ⊢ n' ⪯ n) (h' : E ⊢ n ⪯ n') : n = n' :=
  bundle_le_antisymm_acyclic hacyclic h' h

end StrandsLean
