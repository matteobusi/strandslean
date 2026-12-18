/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/Enumerate.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.Common

@[expose] public section

/-!
# Finite enumerations compatible with a causal ordering

A function `f : ℕ → A` *enumerates* a list `l : List A` up to `n` iff

1. for all `i < n`, `f i ∈ l`,
2. for all `a ∈ l`, there is `i < n` with `f i = a`, and
3. `f` is injective on `[0, n)`.

That is, `f` is a bijection between `[0, n)` and the members of `l`. A *compatible*
enumeration additionally lists `R`-smaller elements first; these are used to give an
enumeration (linearization) semantics of bundles in `CPSA/EnumerationSemantics`.

## Main definitions

* `InjectiveFrom`, `InjectiveIntoList`, `SurjectiveOntoList`: injectivity of `f` on
  `[0, n)`, with values in / covering a list.
* `Enumerates f l n`: `f` is a bijection between `[0, n)` and the members of `l`.
* `listOfEnum f n`, `enumOfList l d`: conversions between enumerations and lists.
* `omitAt f i`, `shift f a`: dropping an index from / prepending a value to an enumeration.
* `IsCompatible R f n`, `CompatEnum R f l`: enumerations listing `R`-smaller elements first.
* `OrderingAgrees`, `MonotoneUpTo`: order-preserving sub-enumerations.

## Main statements

* `injective_into_length`, `surjective_onto_length`: pigeonhole bounds.
* `enumerates_length`: the bound of an enumeration is the number of distinct members.
* `enum_to_length_nodup`: a list enumerated up to its length is duplicate-free.
* `enumerates_omit_at_any`, `compat_enum_omit`: omitting an index of a (compatible)
  enumeration enumerates the list without the corresponding element.

## Implementation notes

* The Rocq section hypothesis `eq_dec` becomes `[DecidableEq A]`, required only by the
  declarations that use it.
* Rocq's `remove eq_dec a l` (removal of *all* occurrences) is `Enumerate.remove a l`,
  defined as `l.filter (· != a)` so that it matches Mathlib's `List.Nodup.erase_eq_filter`;
  Rocq's `set_remove` is `List.erase`; Rocq's `nodup eq_dec l` is Mathlib's `List.dedup l`;
  `nth i l d` is `l.getD i d`; `NoDup` is `List.Nodup`; `S n` is `n + 1`.
* Predicates are kept as conjunctions / unfolded `∀` statements (not structures), so
  that downstream Rocq proofs destructing them port 1:1.
* Rocq `monotone` is renamed `MonotoneUpTo` to avoid a clash with Mathlib's `Monotone`.
* The section hypotheses `R_dec`, `R_asymmetric`, `R_transitive` of
  `CompatibleEnumerate` are used by no lemma (Rocq discards them on section close), so
  they are omitted. Rocq's `In_dec` is the core `Decidable (a ∈ l)` instance.
* Arguments determined by hypotheses are implicit.
* The cardinality proofs (`injective_into_length`, `surjective_onto_length`) go through
  `List.Subperm` and `listOfEnum f n = (List.range n).map f` instead of the Rocq
  inductions; the commented-out Rocq examples `elle`/`leel` are dropped.

## References

* Rocq: `Common/Enumerate.v`.
-/

namespace StrandsLean

namespace Enumerate

section Card

variable {A : Type}

/-! ### Injections into a list -/

/-- `f` is injective on `[0, n)` (Rocq `injective_from`). -/
def InjectiveFrom (f : ℕ → A) (n : ℕ) : Prop :=
  ∀ i j, i < n → j < n → f i = f j → i = j

/-- `f` is injective on `[0, n)` with values in `l` (Rocq `injective_into_list`). -/
def InjectiveIntoList (f : ℕ → A) (n : ℕ) (l : List A) : Prop :=
  InjectiveFrom f n ∧ ∀ i, i < n → f i ∈ l

/-- Removes all occurrences of `a` from `l` (Rocq `List.remove eq_dec`). -/
def remove [DecidableEq A] (a : A) (l : List A) : List A :=
  l.filter (· != a)

/-- Membership in `remove a l`: the members of `l` different from `a`. -/
theorem mem_remove_iff [DecidableEq A] {a b : A} {l : List A} :
    b ∈ remove a l ↔ b ∈ l ∧ b ≠ a := by
  simp [remove]

/-- The values of an injection into `l` lie in `l`. -/
theorem injective_into_list_in {f : ℕ → A} {n : ℕ} {l : List A} {i : ℕ}
    (h : InjectiveIntoList f n l) (hi : i < n) : f i ∈ l :=
  h.2 i hi

/-- An injection into `l` is injective on `[0, n)`. -/
theorem injective_into_list_eq {f : ℕ → A} {n : ℕ} {l : List A} {i j : ℕ}
    (h : InjectiveIntoList f n l) (hi : i < n) (hj : j < n) (heq : f i = f j) : i = j :=
  h.1 i j hi hj heq

/-- Injections into `l1` are injections into any superset `l2`. -/
theorem injective_into_list_preserved {f : ℕ → A} {n : ℕ} {l1 l2 : List A}
    (hsub : ∀ a, a ∈ l1 → a ∈ l2) (h : InjectiveIntoList f n l1) :
    InjectiveIntoList f n l2 :=
  ⟨h.1, fun i hi ↦ hsub _ (h.2 i hi)⟩

/-- Membership in an append does not depend on the order of the two parts. -/
theorem app_in_invariant {B : Type} (l1 l2 : List B) (a : B) :
    a ∈ l1 ++ l2 ↔ a ∈ l2 ++ l1 := by
  simp [or_comm]

/-- Injections into `l1 ++ l2` are injections into `l2 ++ l1`. -/
theorem injective_into_list_app {f : ℕ → A} {n : ℕ} {l1 l2 : List A}
    (h : InjectiveIntoList f n (l1 ++ l2)) : InjectiveIntoList f n (l2 ++ l1) :=
  injective_into_list_preserved (fun a ↦ (app_in_invariant l1 l2 a).mp) h

/-- Injectivity on `[0, n + 1)` implies injectivity on `[0, n)`. -/
theorem injective_from_pred {f : ℕ → A} {n : ℕ} (h : InjectiveFrom f (n + 1)) :
    InjectiveFrom f n :=
  fun i j hi hj heq ↦ h i j (by omega) (by omega) heq

/-- An injection of `[0, n + 1)` into `l` restricts to `[0, n)`. -/
theorem injective_into_list_pred {f : ℕ → A} {n : ℕ} {l : List A}
    (h : InjectiveIntoList f (n + 1) l) : InjectiveIntoList f n l :=
  ⟨injective_from_pred h.1, fun i hi ↦ h.2 i (by omega)⟩

/-- The head of a duplicate-free list does not occur in its tail. -/
theorem NoDup_cons_notin_tail {a : A} {l : List A} (h : (a :: l).Nodup) : a ∉ l :=
  (List.nodup_cons.mp h).1

/-- The tail of a duplicate-free list is duplicate-free. -/
theorem NoDup_cons_NoDup_tail {a : A} {l : List A} (h : (a :: l).Nodup) : l.Nodup :=
  (List.nodup_cons.mp h).2

/-- On duplicate-free lists, removing all occurrences is removing the first one
(Rocq `list_remove_eq_set_remove`, with `set_remove` ↦ `List.erase`). -/
theorem list_remove_eq_set_remove [DecidableEq A] (x : A) {l : List A} (h : l.Nodup) :
    remove x l = l.erase x :=
  (h.erase_eq_filter x).symm

/-- Removing a member of a duplicate-free list decreases its length by one. -/
theorem remove_length_pred [DecidableEq A] {l : List A} {x : A} (h : l.Nodup)
    (hx : x ∈ l) : (remove x l).length + 1 = l.length := by
  rw [list_remove_eq_set_remove x h, List.length_erase_of_mem hx]
  have := List.length_pos_of_mem hx
  omega

/-- Dropping the last index `n` of an injection removes `f n` from the target list. -/
theorem injective_into_remove [DecidableEq A] {n : ℕ} {f : ℕ → A} {l : List A}
    (h : InjectiveIntoList f (n + 1) l) : InjectiveIntoList f n (remove (f n) l) := by
  refine ⟨injective_from_pred h.1, fun i hi ↦ mem_remove_iff.mpr ⟨h.2 i (by omega), ?_⟩⟩
  intro heq
  have := h.1 i n (by omega) (by omega) heq
  omega

/-- The empty range injects into the empty list. -/
theorem injective_into_list_nil (f : ℕ → A) : InjectiveIntoList f 0 [] :=
  ⟨fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- An injection into `l` extends to `[0, n + 1)` into `f n :: l` when `f n ∉ l`. -/
theorem injective_into_successor {n : ℕ} {f : ℕ → A} {l : List A}
    (h : InjectiveIntoList f n l) (hnotin : f n ∉ l) :
    InjectiveIntoList f (n + 1) (f n :: l) := by
  refine ⟨fun i j hi hj heq ↦ ?_, fun i hi ↦ ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h.1 i j hi hj heq
    · exact absurd (heq ▸ h.2 i hi) hnotin
    · exact absurd (heq ▸ h.2 j hj) hnotin
    · rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact List.mem_cons_of_mem _ (h.2 i hi)
    · exact List.mem_cons_self

/-- The values `f 0, …, f (n-1)` as a list (used internally to count). -/
private theorem injective_from_nodup_map {f : ℕ → A} {n : ℕ} (h : InjectiveFrom f n) :
    ((List.range n).map f).Nodup :=
  List.Nodup.map_on (fun i hi j hj heq ↦ h i j (List.mem_range.mp hi) (List.mem_range.mp hj) heq)
    List.nodup_range

/-- Pigeonhole: if `[0, n)` injects into `l` then `n ≤ l.length`. -/
theorem injective_into_length {n : ℕ} {f : ℕ → A} {l : List A}
    (h : InjectiveIntoList f n l) : n ≤ l.length := by
  have hsub : List.Subperm ((List.range n).map f) l :=
    List.subperm_of_subset (injective_from_nodup_map h.1) fun a ha ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact h.2 i (List.mem_range.mp hi)
  simpa using hsub.length_le

/-- Injections into `l` are injections into `l.dedup`. -/
theorem injective_into_list_nodup [DecidableEq A] {f : ℕ → A} {n : ℕ} {l : List A}
    (h : InjectiveIntoList f n l) : InjectiveIntoList f n l.dedup :=
  injective_into_list_preserved (fun _ ↦ List.mem_dedup.mpr) h

/-- Special case of `injective_into_list_in` with `n = l.length`. -/
theorem injective_into_list_value_in_list {f : ℕ → A} {l : List A} {i : ℕ}
    (h : InjectiveIntoList f l.length l) (hi : i < l.length) : f i ∈ l :=
  h.2 i hi

/-! ### Surjections onto a list -/

/-- Every member of `l` is some `f i` with `i < n` (Rocq `surjective_onto_list`). -/
def SurjectiveOntoList (f : ℕ → A) (n : ℕ) (l : List A) : Prop :=
  ∀ a, a ∈ l → ∃ i, i < n ∧ f i = a

/-- Unfolding lemma for `SurjectiveOntoList`. -/
theorem surjective_onto_list_exists {f : ℕ → A} {n : ℕ} {l : List A} {a : A}
    (h : SurjectiveOntoList f n l) (ha : a ∈ l) : ∃ i, i < n ∧ f i = a :=
  h a ha

/-- Folding lemma for `SurjectiveOntoList`. -/
theorem surjective_onto_list_if_exists {f : ℕ → A} {n : ℕ} {l : List A}
    (h : ∀ a, a ∈ l → ∃ i, i < n ∧ f i = a) : SurjectiveOntoList f n l :=
  h

/-- A surjection onto `a :: l` is a surjection onto `l`. -/
theorem surjective_onto_tail {f : ℕ → A} {n : ℕ} {a : A} {l : List A}
    (h : SurjectiveOntoList f n (a :: l)) : SurjectiveOntoList f n l :=
  fun b hb ↦ h b (List.mem_cons_of_mem _ hb)

/-- A surjection onto `l1` is a surjection onto any subset `l2`. -/
theorem surjective_onto_list_reflected {f : ℕ → A} {n : ℕ} {l1 l2 : List A}
    (hsub : ∀ a, a ∈ l2 → a ∈ l1) (h : SurjectiveOntoList f n l1) :
    SurjectiveOntoList f n l2 :=
  fun a ha ↦ h a (hsub a ha)

/-- A surjection onto `l` is a surjection onto `l.dedup`. -/
theorem surjective_onto_list_nodup [DecidableEq A] {f : ℕ → A} {n : ℕ} {l : List A}
    (h : SurjectiveOntoList f n l) : SurjectiveOntoList f n l.dedup :=
  surjective_onto_list_reflected (fun _ ↦ List.mem_dedup.mp) h

/-- A surjection onto `l1 ++ l2` is a surjection onto `l2 ++ l1`. -/
theorem surjective_onto_list_app {f : ℕ → A} {n : ℕ} {l1 l2 : List A}
    (h : SurjectiveOntoList f n (l1 ++ l2)) : SurjectiveOntoList f n (l2 ++ l1) :=
  surjective_onto_list_reflected (fun a ↦ (app_in_invariant l1 l2 a).mpr) h

/-- A surjection from `[0, n)` is a surjection from `[0, n + 1)`. -/
theorem surjective_onto_successor {f : ℕ → A} {n : ℕ} {l : List A}
    (h : SurjectiveOntoList f n l) : SurjectiveOntoList f (n + 1) l := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := h a ha
  exact ⟨i, by omega, rfl⟩

/-! ### Omitting an index -/

/-- Skip index `i`: `omitAt f i j = f j` for `j < i` and `f (j + 1)` otherwise
(Rocq `omit_at`). -/
def omitAt (f : ℕ → A) (i : ℕ) : ℕ → A :=
  fun j ↦ if j < i then f j else f (j + 1)

/-- Below the omitted index, `omitAt f i` agrees with `f`. -/
theorem omitAt_of_lt {f : ℕ → A} {i j : ℕ} (h : j < i) : omitAt f i j = f j := by
  simp [omitAt, h]

/-- From the omitted index on, `omitAt f i` is `f` shifted by one. -/
theorem omitAt_of_ge {f : ℕ → A} {i j : ℕ} (h : i ≤ j) : omitAt f i j = f (j + 1) := by
  simp [omitAt, Nat.not_lt.mpr h]

/-- Every index `j ≠ i` below `n + 1` is hit by `omitAt f i` below `n`. -/
private theorem omitAt_exists {f : ℕ → A} {n i j : ℕ} (hi : i < n + 1) (hj : j < n + 1)
    (hne : j ≠ i) :
    ∃ k, k < n ∧ omitAt f i k = f j := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨j, by omega, omitAt_of_lt h⟩
  · exact ⟨j - 1, by omega, by rw [omitAt_of_ge (by omega)]; congr 1; omega⟩

/-- `omitAt f i` is `f` composed with the index map `j ↦ if j < i then j else j + 1`. -/
private theorem omitAt_eq {f : ℕ → A} {i j : ℕ} :
    omitAt f i j = f (if j < i then j else j + 1) := by
  unfold omitAt; split_ifs <;> rfl

/-- Omitting an index preserves injectivity. -/
private theorem omitAt_injective {f : ℕ → A} {n : ℕ} {l : List A} {i : ℕ}
    (h : InjectiveIntoList f (n + 1) l) : InjectiveFrom (omitAt f i) n := by
  intro j k hj hk heq
  rw [omitAt_eq, omitAt_eq] at heq
  have := h.1 _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) heq
  split_ifs at this <;> omega

/-- The value `omitAt f i j` (for `j < n`) is `f` at an index different from `i`. -/
private theorem omitAt_ne {f : ℕ → A} {n : ℕ} {l : List A} {i j : ℕ}
    (h : InjectiveIntoList f (n + 1) l) (hi : i < n + 1) (hj : j < n) :
    omitAt f i j ≠ f i ∧ omitAt f i j ∈ l := by
  rw [omitAt_eq]
  refine ⟨fun heq ↦ ?_, h.2 _ (by split_ifs <;> omega)⟩
  have := h.1 _ _ (by split_ifs <;> omega) hi heq
  split_ifs at this <;> omega

/-- Omitting the index `i` with `f i = a` gives an injection into `remove a l`. -/
theorem injective_into_sublist_any [DecidableEq A] {l : List A} {n i : ℕ} {a : A}
    {f : ℕ → A} (h : InjectiveIntoList f (n + 1) l) (hi : i < n + 1) (hval : f i = a) :
    InjectiveIntoList (omitAt f i) n (remove a l) := by
  subst hval
  exact ⟨omitAt_injective h, fun j hj ↦
    mem_remove_iff.mpr ⟨(omitAt_ne h hi hj).2, (omitAt_ne h hi hj).1⟩⟩

/-- Omitting the index `i` with `f i = a` gives an injection into the tail of `a :: l`. -/
theorem injective_into_sublist {l : List A} {n i : ℕ} {a : A} {f : ℕ → A}
    (h : InjectiveIntoList f (n + 1) (a :: l)) (hi : i < n + 1) (hval : f i = a) :
    InjectiveIntoList (omitAt f i) n l := by
  subst hval
  refine ⟨omitAt_injective h, fun j hj ↦ ?_⟩
  obtain ⟨hne, hmem⟩ := omitAt_ne h hi hj
  exact (List.mem_cons.mp hmem).resolve_left hne

/-- Omitting the index `i` with `f i = a` gives a surjection onto `remove a l`. The
duplicate-freeness hypothesis is unused but kept from Rocq. -/
theorem surjective_onto_sublist_any [DecidableEq A] {l : List A} {n i : ℕ} {a : A}
    {f : ℕ → A} (h : SurjectiveOntoList f (n + 1) l) (hi : i < n + 1) (hval : f i = a)
    (_hnodup : l.Nodup) : SurjectiveOntoList (omitAt f i) n (remove a l) := by
  intro b hb
  obtain ⟨hb, hne⟩ := mem_remove_iff.mp hb
  obtain ⟨j, hj, rfl⟩ := h b hb
  exact omitAt_exists hi hj (by rintro rfl; exact hne hval)

/-- Omitting the index `i` with `f i = a` gives a surjection onto `l` when `a ∉ l`. -/
theorem surjective_onto_sublist {l : List A} {n i : ℕ} {a : A} {f : ℕ → A}
    (h : SurjectiveOntoList f (n + 1) (a :: l)) (hi : i < n + 1) (hval : f i = a)
    (hnotin : a ∉ l) : SurjectiveOntoList (omitAt f i) n l := by
  intro b hb
  obtain ⟨j, hj, rfl⟩ := h b (List.mem_cons_of_mem _ hb)
  exact omitAt_exists hi hj (by rintro rfl; exact hnotin (hval ▸ hb))

/-- A surjection onto `l` from `[0, n)` extends to `f n :: l`. -/
theorem surjective_onto_successor_cons {n : ℕ} {f : ℕ → A} {l : List A}
    (h : SurjectiveOntoList f n l) : SurjectiveOntoList f (n + 1) (f n :: l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨n, by omega, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := h a ha
    exact ⟨i, by omega, rfl⟩

/-- A duplicate-free list covered by `[0, n)` has length at most `n`. -/
theorem surjective_onto_length {l : List A} {n : ℕ} {f : ℕ → A} (hnodup : l.Nodup)
    (h : SurjectiveOntoList f n l) : l.length ≤ n := by
  have hsub : List.Subperm l ((List.range n).map f) :=
    List.subperm_of_subset hnodup fun a ha ↦ by
      obtain ⟨i, hi, rfl⟩ := h a ha
      exact List.mem_map_of_mem (List.mem_range.mpr hi)
  simpa using hsub.length_le

/-- Decomposition of `(a :: l).Nodup`. -/
theorem NoDup_remove_first {a : A} {l : List A} (h : (a :: l).Nodup) : l.Nodup ∧ a ∉ l :=
  (List.nodup_cons.mp h).symm

/-- A list longer than `n` covered by `[0, n)` has duplicates. -/
theorem surjective_onto_less_length {l : List A} {n : ℕ} {f : ℕ → A}
    (h : SurjectiveOntoList f n l) (hlt : n < l.length) : ¬ l.Nodup := fun hnodup ↦
  absurd (surjective_onto_length hnodup h) (by omega)

/-- If `[0, n)` covers `l`, then `l.dedup.length ≤ n`. -/
theorem surjective_onto_length_nodup [DecidableEq A] {l : List A} {n : ℕ} {f : ℕ → A}
    (h : SurjectiveOntoList f n l) : l.dedup.length ≤ n :=
  surjective_onto_length (List.nodup_dedup l) (surjective_onto_list_nodup h)

/-! ### Enumerations -/

/-- `f` is a bijection between `[0, n)` and the members of `l` (Rocq `enumerates`). -/
def Enumerates (f : ℕ → A) (l : List A) (n : ℕ) : Prop :=
  InjectiveIntoList f n l ∧ SurjectiveOntoList f n l

/-- The list `[f 0, …, f (n-1)]` (Rocq `list_of_enum`). -/
def listOfEnum (f : ℕ → A) : ℕ → List A
  | 0 => []
  | n + 1 => listOfEnum f n ++ [f n]

/-- `listOfEnum f 0` is empty. -/
theorem list_of_enum_zero (f : ℕ → A) : listOfEnum f 0 = [] := rfl

/-- `listOfEnum f (n + 1)` appends `f n` to `listOfEnum f n`. -/
theorem list_of_enum_successor (f : ℕ → A) (n : ℕ) :
    listOfEnum f (n + 1) = listOfEnum f n ++ [f n] := rfl

/-- `listOfEnum` is `List.map` over `List.range` (not in Rocq). -/
theorem list_of_enum_eq_map (f : ℕ → A) (n : ℕ) : listOfEnum f n = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [list_of_enum_successor, ih, List.range_succ]

/-- `listOfEnum f n` only depends on the values of `f` below `n`. -/
theorem list_of_enum_ext {f g : ℕ → A} {n : ℕ} (h : ∀ i, i < n → f i = g i) :
    listOfEnum f n = listOfEnum g n := by
  simp only [list_of_enum_eq_map]
  exact List.map_congr_left fun i hi ↦ h i (List.mem_range.mp hi)

/-- Omitting index `k` does not change the first `k` values. -/
theorem list_of_enum_omit_last (f : ℕ → A) (k : ℕ) :
    listOfEnum (omitAt f k) k = listOfEnum f k :=
  list_of_enum_ext fun _ hi ↦ omitAt_of_lt hi

/-- `listOfEnum` over `[0, i + n)` splits at `i`. -/
theorem list_of_enum_sum (f : ℕ → A) (n i : ℕ) :
    listOfEnum f (i + n) = listOfEnum f i ++ listOfEnum (fun j ↦ f (i + j)) n := by
  induction n with
  | zero => simp [list_of_enum_zero]
  | succ n ih => rw [← Nat.add_assoc, list_of_enum_successor, ih, list_of_enum_successor,
      List.append_assoc]

/-- `listOfEnum f n` has length `n`. -/
theorem list_of_enum_length (f : ℕ → A) (n : ℕ) : (listOfEnum f n).length = n := by
  simp [list_of_enum_eq_map]

/-- `listOfEnum f (n + 1)` starts with `f 0`. -/
theorem list_of_enum_head (f : ℕ → A) (n : ℕ) :
    listOfEnum f (n + 1) = f 0 :: listOfEnum (fun i ↦ f (i + 1)) n := by
  simp [list_of_enum_eq_map, List.range_succ_eq_map, Function.comp_def]

/-- The members of `listOfEnum f n` are the values `f i` with `i < n`. -/
theorem list_of_enum_in (f : ℕ → A) (n : ℕ) (a : A) :
    a ∈ listOfEnum f n ↔ ∃ i, i < n ∧ f i = a := by
  simp [list_of_enum_eq_map]

/-! ### From lists to enumerations -/

/-- Read a list as a function, with a default past its end (Rocq `enum_of_list`). -/
def enumOfList (l : List A) (default : A) (i : ℕ) : A :=
  l.getD i default

/-- `enumOfList` on a cons at a successor index reads the tail. -/
theorem enum_of_list_successor (a : A) (l : List A) (default : A) (i : ℕ) :
    enumOfList (a :: l) default (i + 1) = enumOfList l default i := rfl

/-- Past the end of the list, `enumOfList` returns the default. -/
theorem enum_of_list_default {l : List A} (default : A) {i : ℕ} (h : l.length ≤ i) :
    enumOfList l default i = default :=
  List.getD_eq_default _ _ h

/-- `enumOfList` on a cons at index `0` returns the head. -/
theorem enum_of_list_zero (a : A) (l : List A) (default : A) :
    enumOfList (a :: l) default 0 = a := rfl

/-- Inside the list, the default value is irrelevant. -/
theorem enum_of_list_default_irrelevance {l : List A} (default default' : A) {i : ℕ}
    (h : i < l.length) : enumOfList l default i = enumOfList l default' i := by
  simp only [enumOfList, List.getD_eq_getElem _ _ h]

/-- `enumOfList (l1 ++ l2)` agrees with `enumOfList l1` below `l1.length`. -/
theorem enum_of_list_app_fst {l1 : List A} (l2 : List A) (default : A) {i : ℕ}
    (h : i < l1.length) : enumOfList (l1 ++ l2) default i = enumOfList l1 default i :=
  List.getD_append _ _ _ _ h

/-- `enumOfList (l1 ++ l2)` reads `l2` from index `l1.length` on. -/
theorem enum_of_list_app_snd {l1 : List A} (l2 : List A) (default : A) {i : ℕ}
    (h : l1.length ≤ i) :
    enumOfList (l1 ++ l2) default i = enumOfList l2 default (i - l1.length) :=
  List.getD_append_right _ _ _ _ h

/-- Rocq states this as `forall default (i : nat), forall i, …` (the first `i` is
shadowed and unused); here the unused binder is dropped. -/
theorem enum_of_list_nil (default : A) (i : ℕ) : enumOfList [] default i = default := by
  simp [enumOfList]

/-- `enumOfList (a :: l1)` is `shift`-like: `a` at `0`, the tail after. -/
theorem enum_of_list_cons (a : A) (l1 : List A) (default : A) :
    enumOfList (a :: l1) default = fun i ↦ match i with
      | 0 => a
      | i' + 1 => enumOfList l1 default i' := by
  funext i
  cases i <;> rfl

/-- Reading a duplicate-free list is an injection of `[0, l.length)` into it. -/
theorem enum_of_list_injective_into {l : List A} (d : A) (h : l.Nodup) :
    InjectiveIntoList (enumOfList l d) l.length l := by
  refine ⟨fun i j hi hj heq ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [enumOfList, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
    exact (List.Nodup.getElem_inj_iff h).mp heq
  · simp only [enumOfList, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi

/-- Reading a list covers all its members. -/
theorem enum_of_list_surjective_onto (l : List A) (d : A) :
    SurjectiveOntoList (enumOfList l d) l.length l := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩

/-- Reading back `listOfEnum f n` gives `f` below `n`. -/
theorem enum_of_list_list_of_enum (f : ℕ → A) (d : A) {n i : ℕ} (h : i < n) :
    enumOfList (listOfEnum f n) d i = f i := by
  simp [enumOfList, list_of_enum_eq_map, h]

/-- Listing the reading of `l` gives back `l`. -/
theorem list_of_enum_enum_of_list (l : List A) (d : A) :
    listOfEnum (enumOfList l d) l.length = l := by
  apply List.ext_getElem (by simp [list_of_enum_length])
  intro i h1 h2
  simp [list_of_enum_eq_map, enumOfList, h2]

/-! ### Properties of enumerations -/

/-- An enumeration of `l` is an enumeration of `l.dedup`. -/
theorem enumerates_nodup [DecidableEq A] {f : ℕ → A} {l : List A} {n : ℕ}
    (h : Enumerates f l n) : Enumerates f l.dedup n :=
  ⟨injective_into_list_nodup h.1, surjective_onto_list_nodup h.2⟩

/-- Every member of an enumerated list has an index. -/
theorem enumerates_exists_index {f : ℕ → A} {l : List A} {a : A} {n : ℕ}
    (h : Enumerates f l n) (ha : a ∈ l) : ∃ i : ℕ, i < n ∧ f i = a :=
  h.2 a ha

/-- Every value of an enumeration below `n` is in the list. -/
theorem enumerates_in {f : ℕ → A} {l : List A} {n i : ℕ} (h : Enumerates f l n)
    (hi : i < n) : f i ∈ l :=
  h.1.2 i hi

/-- If `f` enumerates `l` up to `n`, then `n` is the number of distinct members of `l`. -/
theorem enumerates_length [DecidableEq A] {f : ℕ → A} {l : List A} {n : ℕ}
    (h : Enumerates f l n) : l.dedup.length = n :=
  le_antisymm (surjective_onto_length_nodup h.2)
    (injective_into_length (injective_into_list_nodup h.1))

/-- Any function enumerates `[]` up to `0`. -/
theorem enumerates_nil_zero (f : ℕ → A) : Enumerates f [] 0 :=
  ⟨injective_into_list_nil f, fun _ ha ↦ absurd ha List.not_mem_nil⟩

/-- A list with no distinct members is empty. -/
theorem nodups_length_0 [DecidableEq A] {l : List A} (h : l.dedup.length = 0) : l = [] :=
  (List.dedup_eq_nil l).mp (List.length_eq_zero_iff.mp h)

/-- A list without members is empty. -/
theorem nothing_in_list_is_nil {B : Type} {l : List B} (h : ∀ b, b ∉ l) : l = [] :=
  List.eq_nil_iff_forall_not_mem.mpr h

/-- Only `[]` is enumerated up to `0`. -/
theorem enumerates_zero_nil {f : ℕ → A} {l : List A} (h : Enumerates f l 0) : l = [] :=
  nothing_in_list_is_nil fun b hb ↦ by
    obtain ⟨i, hi, -⟩ := h.2 b hb
    omega

/-- `[]` is only enumerated up to `0`. -/
theorem enumerates_nil_only_zero {f : ℕ → A} {n : ℕ} (h : Enumerates f [] n) : n = 0 := by
  rcases n with _ | n
  · rfl
  · exact absurd (h.1.2 0 (by omega)) List.not_mem_nil

/-- `f` enumerates `[f 0]` up to `1`. -/
theorem enumerates_one_single (f : ℕ → A) : Enumerates f [f 0] 1 :=
  ⟨⟨fun i j hi hj _ ↦ by omega, fun i hi ↦ by simp [show i = 0 by omega]⟩,
    fun a ha ↦ ⟨0, by omega, (List.mem_singleton.mp ha).symm⟩⟩

/-- Extending an enumeration of `l` by the fresh value `f n`. -/
theorem enumerates_cons_successor {n : ℕ} {f : ℕ → A} {l : List A}
    (h : Enumerates f l n) (hnotin : f n ∉ l) : Enumerates f (f n :: l) (n + 1) :=
  ⟨injective_into_successor h.1 hnotin, surjective_onto_successor_cons h.2⟩

/-- Enumerations only depend on the set of members of the list. -/
theorem enumerates_is_a_set_property {f : ℕ → A} {l1 l2 : List A} {n : ℕ}
    (hiff : ∀ a : A, a ∈ l1 ↔ a ∈ l2) (h : Enumerates f l1 n) : Enumerates f l2 n :=
  ⟨injective_into_list_preserved (fun a ↦ (hiff a).mp) h.1,
    surjective_onto_list_reflected (fun a ↦ (hiff a).mpr) h.2⟩

/-- An enumeration of `l1 ++ l2` is an enumeration of `l2 ++ l1`. -/
theorem enumerates_app {f : ℕ → A} {l1 l2 : List A} {n : ℕ}
    (h : Enumerates f (l1 ++ l2) n) : Enumerates f (l2 ++ l1) n :=
  enumerates_is_a_set_property (app_in_invariant l1 l2) h

/-- Prepending or appending `f n` gives the same enumerations. -/
theorem enumerates_cons_append (n : ℕ) (f : ℕ → A) (l : List A) :
    Enumerates f (f n :: l) (n + 1) ↔ Enumerates f (l ++ [f n]) (n + 1) :=
  ⟨enumerates_is_a_set_property (by simp [or_comm]),
    enumerates_is_a_set_property (by simp [or_comm])⟩

/-- Same as `enumerates_length` (duplicate kept from Rocq). -/
theorem enumerates_nodup_length [DecidableEq A] {f : ℕ → A} {l : List A} {n : ℕ}
    (h : Enumerates f l n) : l.dedup.length = n :=
  enumerates_length h

/-- An injective `f` enumerates `listOfEnum f n` up to `n`. -/
theorem enumerates_list_of_enum {n : ℕ} {f : ℕ → A} (h : InjectiveFrom f n) :
    Enumerates f (listOfEnum f n) n :=
  ⟨⟨h, fun i hi ↦ (list_of_enum_in f n _).mpr ⟨i, hi, rfl⟩⟩,
    fun a ha ↦ (list_of_enum_in f n a).mp ha⟩

/-- Reading a duplicate-free list enumerates it up to its length. -/
theorem enum_of_list_enumerates {l : List A} (d : A) (h : l.Nodup) :
    Enumerates (enumOfList l d) l l.length :=
  ⟨enum_of_list_injective_into d h, enum_of_list_surjective_onto l d⟩

/-- Prepend `a` to the enumeration `f` (Rocq `shift`). -/
def shift (f : ℕ → A) (a : A) : ℕ → A
  | 0 => a
  | i + 1 => f i

/-- `shift f a` enumerates `a :: l` when `f` enumerates `l` and `a ∉ l`. -/
theorem enum_to_length_cons {f : ℕ → A} {l : List A} {a : A}
    (h : Enumerates f l l.length) (hnotin : a ∉ l) :
    Enumerates (shift f a) (a :: l) (l.length + 1) := by
  refine ⟨⟨fun i j hi hj heq ↦ ?_, fun i hi ↦ ?_⟩, fun b hb ↦ ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j <;> simp only [shift] at heq
    · rfl
    · exact absurd (heq ▸ h.1.2 j (by omega)) hnotin
    · exact absurd (heq ▸ h.1.2 i (by omega)) hnotin
    · rw [h.1.1 i j (by omega) (by omega) heq]
  · rcases i with _ | i
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.1.2 i (by omega))
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := h.2 b hb
      exact ⟨i + 1, by omega, rfl⟩

/-- Reading `l1.dedup` enumerates `l1` up to the length of `l1.dedup`. -/
theorem enumerates_nodup_list [DecidableEq A] {l1 l2 : List A} (d : A)
    (h : l2 = l1.dedup) : Enumerates (enumOfList l2 d) l1 l2.length := by
  subst h
  exact enumerates_is_a_set_property (fun _ ↦ List.mem_dedup)
    (enum_of_list_enumerates d (List.nodup_dedup l1))

/-- The bound of an enumeration of `l` is unique. -/
theorem enumerates_n [DecidableEq A] {f1 f2 : ℕ → A} {l : List A} {n1 n2 : ℕ}
    (h1 : Enumerates f1 l n1) (h2 : Enumerates f2 l n2) : n1 = n2 :=
  (enumerates_length h1).symm.trans (enumerates_length h2)

/-- Removing duplicates does not increase the length. -/
theorem nodup_length_nonincreasing [DecidableEq A] (l : List A) :
    l.dedup.length ≤ l.length :=
  (List.dedup_sublist l).length_le

/-- A list whose length is unchanged by `dedup` is duplicate-free. -/
theorem nodup_length_unchanged_NoDup [DecidableEq A] {l : List A}
    (h : l.dedup.length = l.length) : l.Nodup :=
  (List.dedup_sublist l).eq_of_length h ▸ List.nodup_dedup l

/-- A list enumerated up to its length is duplicate-free. -/
theorem enum_to_length_nodup {f : ℕ → A} {l : List A} (h : Enumerates f l l.length) :
    l.Nodup := by
  classical
  exact nodup_length_unchanged_NoDup (enumerates_length h)

/-- Reading `listOfEnum f n` at `i < n` gives `f i` (Rocq `nth` ↦ `List.getD`). The enumeration
hypothesis is unused but kept from Rocq. -/
theorem list_of_enum_from_enumeration_nth {f : ℕ → A} {l : List A} {n : ℕ} (d : A)
    (_h : Enumerates f l n) (i : ℕ) (hi : i < n) : (listOfEnum f n).getD i d = f i :=
  enum_of_list_list_of_enum f d hi

/-- Members of `l` occur in the list of an enumeration of `l` up to its length. -/
theorem list_of_enum_from_enumeration_In {l : List A} {f : ℕ → A}
    (h : Enumerates f l l.length) (a : A) (ha : a ∈ l) : a ∈ listOfEnum f l.length :=
  (list_of_enum_in f _ a).mpr (h.2 a ha)

/-- Omitting the index of the head of `a :: l` enumerates the tail `l`. -/
theorem enumerates_omit_at {f : ℕ → A} {l : List A} {a : A} {i : ℕ}
    (hi : i < (a :: l).length) (hval : f i = a) (h : Enumerates f (a :: l) (a :: l).length) :
    Enumerates (omitAt f i) l l.length :=
  ⟨injective_into_sublist h.1 hi hval,
    surjective_onto_sublist h.2 hi hval (List.nodup_cons.mp (enum_to_length_nodup h)).1⟩

/-- Omitting the index of `a` enumerates `remove a l`. -/
theorem enumerates_omit_at_any [DecidableEq A] {f : ℕ → A} {l : List A} {a : A} {i : ℕ}
    (hi : i < l.length) (hval : f i = a) (h : Enumerates f l l.length) :
    Enumerates (omitAt f i) (remove a l) (remove a l).length := by
  have hnodup := enum_to_length_nodup h
  have hlen := remove_length_pred hnodup (hval ▸ h.1.2 i hi)
  rw [← hlen] at h hi
  exact ⟨injective_into_sublist_any h.1 hi hval, surjective_onto_sublist_any h.2 hi hval hnodup⟩

/-- If `a :: l` is enumerated up to its length, so is `l`. -/
theorem enumerates_tail {l : List A} {f : ℕ → A} {a : A}
    (h : Enumerates f (a :: l) (a :: l).length) : ∃ f', Enumerates f' l l.length := by
  obtain ⟨i, hi, hval⟩ := h.2 a List.mem_cons_self
  exact ⟨_, enumerates_omit_at hi hval h⟩

/-- The list of an enumeration of `l` up to its length only contains members of `l`. -/
theorem list_of_enum_from_enumeration_In_converse {l : List A} {f : ℕ → A}
    (h : Enumerates f l l.length) (a : A) (ha : a ∈ listOfEnum f l.length) : a ∈ l := by
  obtain ⟨i, hi, rfl⟩ := (list_of_enum_in f _ a).mp ha
  exact h.1.2 i hi

/-! ### Enumerations compatible with a relation -/

section CompatibleEnumerate

variable (R : A → A → Prop)

/-- `S` is asymmetric: `S a b` and `S b a` never both hold (Rocq `asymmetric`). -/
def Asymmetric {B : Type} (S : B → B → Prop) : Prop :=
  ∀ a b, S a b → S b a → False

/-- The enumeration `f` lists `R`-smaller elements first (Rocq `is_compatible`). -/
def IsCompatible (f : ℕ → A) (n : ℕ) : Prop :=
  ∀ i j, i < n → j < n → R (f i) (f j) → i < j

/-- `f` is strictly increasing on `[0, n]` (Rocq `monotone`; renamed to avoid
Mathlib's `Monotone`). -/
def MonotoneUpTo (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ n → f i < f j

variable {R}

/-- A strictly increasing `f : ℕ → ℕ` satisfies `i ≤ f i` (for `i ≤ n`). -/
theorem monotone_increases {f : ℕ → ℕ} {n i : ℕ} (hmono : MonotoneUpTo f n) (hi : i ≤ n) :
    i ≤ f i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := hmono i (i + 1) (by omega) hi
    have := ih (by omega)
    omega

/-- A strictly increasing `f` reflects `<` on `[0, n]`. The hypothesis `j ≤ n` is unused but kept
from Rocq. -/
theorem monotone_conv {f : ℕ → ℕ} {n i j : ℕ} (hmono : MonotoneUpTo f n) (hi : i ≤ n)
    (_hj : j ≤ n) (hf : f i < f j) : i < j := by
  by_contra hcon
  rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hcon) with hlt | rfl
  · exact absurd (hmono j i hlt hi) (by omega)
  · omega

/-- `f` on `[0, n)` is a subsequence of `g` on `[0, m)` (Rocq `ordering_agrees`). -/
def OrderingAgrees (f : ℕ → A) (n : ℕ) (g : ℕ → A) (m : ℕ) : Prop :=
  ∃ up, MonotoneUpTo up n ∧ (∀ i, i < n → up i < m) ∧ (∀ i, i < n → f i = g (up i))

/-- Compatibility is inherited by order-preserving sub-enumerations. -/
theorem compatible_preserved {f : ℕ → A} {n : ℕ} {g : ℕ → A} {m : ℕ}
    (hagree : OrderingAgrees f n g m) (hg : IsCompatible R g m) : IsCompatible R f n := by
  obtain ⟨up, hmono, hbound, hval⟩ := hagree
  intro i j hi hj hR
  rw [hval i hi, hval j hj] at hR
  exact monotone_conv hmono hi.le hj.le (hg _ _ (hbound i hi) (hbound j hj) hR)

variable (R) in
/-- `f` enumerates `l` compatibly with `R` (Rocq `compat_enum`). -/
def CompatEnum (f : ℕ → A) (l : List A) : Prop :=
  IsCompatible R f l.length ∧ Enumerates f l l.length

/-- Omitting the index `k` of the head of `f k :: l` gives a compatible enumeration of `l`. -/
theorem compat_enum_tail {f : ℕ → A} {l : List A} {k : ℕ} (hk : k < (f k :: l).length)
    (h : CompatEnum R f (f k :: l)) : CompatEnum R (omitAt f k) l := by
  obtain ⟨hcompat, henum⟩ := h
  refine ⟨fun i j hi hj hR ↦ ?_, enumerates_omit_at hk rfl henum⟩
  rw [omitAt_eq, omitAt_eq] at hR
  have := hcompat _ _ (by simp; split_ifs <;> omega) (by simp; split_ifs <;> omega) hR
  split_ifs at this <;> omega

/-- A list with a compatible enumeration is duplicate-free. -/
theorem compat_enum_nodups {l : List A} {f : ℕ → A} (h : CompatEnum R f l) : l.Nodup :=
  enum_to_length_nodup h.2

/-- Omitting any index `k` gives a compatible enumeration of `remove (f k) l`. -/
theorem compat_enum_omit [DecidableEq A] {l : List A} {f : ℕ → A} {k : ℕ}
    (h : CompatEnum R f l) (hk : k < l.length) :
    CompatEnum R (omitAt f k) (remove (f k) l) := by
  obtain ⟨hcompat, henum⟩ := h
  have hlen := remove_length_pred (enum_to_length_nodup henum) (henum.1.2 k hk)
  refine ⟨compatible_preserved ?_ hcompat, enumerates_omit_at_any hk rfl henum⟩
  refine ⟨fun j ↦ if j < k then j else j + 1, fun i j hij _ ↦ ?_, fun i hi ↦ ?_,
    fun i _ ↦ omitAt_eq⟩
  · dsimp only
    split_ifs <;> omega
  · dsimp only
    split_ifs <;> omega

end CompatibleEnumerate

end Card

end Enumerate

end StrandsLean
