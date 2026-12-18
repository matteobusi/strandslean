/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/RelMinimal.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Common

@[expose] public section

/-!
# Minimal elements of finite sets

A small library about minimal elements of a list w.r.t. a decidable relation `R`.

## Main definitions

* `minimal R N`: computes a minimal element of the list `N`, if `N` is nonempty
  (Rocq `minimal`).
* `IsMinimal R m N`: `m` is minimal in `N`, i.e. no other element of `N` is below it
  (Rocq `is_minimal`).

## Main statements

* `minimal_in_N`: the element computed by `minimal` belongs to `N`.
* `no_minimal_nil`: `minimal R N` is `none` exactly when `N` is empty.
* `m_is_minimal`: the element computed by `minimal` is minimal.
* `exists_minimal`: every nonempty list has a minimal element.

## Implementation notes

The Rocq section hypotheses (`R_dec`, `R_antisymmetric`, `R_transitive`) become instance
arguments (`[DecidableRel R]`) and explicit hypotheses (antisymmetry and transitivity
of `R` as `∀` statements). Only `exists_minimal` needs `[DecidableEq α]`, for the
case analysis on the computed element.

## References

* *Strands Rocq: Why is a Security Protocol Correct, Mechanically?*,
  CSF 2025. The minimal-element argument is the one of Lemmas 2.6 and 2.7.
* F. J. Thayer, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security Protocol
  Correct?*, IEEE S&P 1998.
* Rocq file `Common/RelMinimal.v` of StrandsRocq.
-/

namespace StrandsLean

section RelMinimal

variable {α : Type} (R : α → α → Prop)

/-- Computes a minimal element of `N`, if `N` is nonempty (Rocq `minimal`). -/
def minimal [DecidableRel R] : List α → Option α
  | [] => none
  | n :: N =>
    match minimal N with
    | none => some n
    | some m => if R n m then some n else some m

/-- `m` is minimal in `N`: no other element of `N` is below it (Rocq `is_minimal`). -/
def IsMinimal (m : α) (N : List α) : Prop :=
  m ∈ N → ∀ n ∈ N, n ≠ m → ¬ R n m

variable {R}

/-- `minimal N` is an element of `N` (Rocq `minimal_in_N`). -/
theorem minimal_in_N [DecidableRel R] :
    ∀ {N : List α} {m : α}, minimal R N = some m → m ∈ N
  | [], _, h => by simp [minimal] at h
  | n :: N, m, h => by
    unfold minimal at h
    split at h
    · cases h; simp
    · rename_i m' hm'
      split at h <;> cases h
      · simp
      · exact List.mem_cons_of_mem _ (minimal_in_N hm')

/-- `minimal R N` is `none` exactly when `N` is empty. -/
theorem no_minimal_nil [DecidableRel R] (N : List α) : minimal R N = none ↔ N = [] := by
  cases N with
  | nil => simp [minimal]
  | cons n N =>
    simp only [minimal, reduceCtorEq, iff_false]
    split <;> [simp; split <;> simp]

/-- The element computed by `minimal` is minimal (Rocq `m_is_minimal`). -/
theorem m_is_minimal [DecidableEq α] [DecidableRel R]
    (antisymm : ∀ a b, R a b → R b a → a = b) (trans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {N : List α} {m : α}, minimal R N = some m → IsMinimal R m N
  | [], _, h => by simp [minimal] at h
  | n' :: N', m, h => by
    intro _ n hn hne
    unfold minimal at h
    split at h
    · rename_i hnone
      rw [no_minimal_nil] at hnone
      subst hnone; cases h
      simp_all
    · rename_i m' hm'
      have ih := m_is_minimal antisymm trans hm' (minimal_in_N hm')
      by_cases hR : R n' m' <;>
        simp only [hR, ite_true, ite_false, Option.some.injEq] at h <;> subst h
      · rcases List.mem_cons.mp hn with rfl | hn
        · exact absurd rfl hne
        · intro hcontra
          by_cases heq : n = m'
          · subst heq; exact hne (antisymm _ _ hcontra hR)
          · exact ih n hn heq (trans _ _ _ hcontra hR)
      · rcases List.mem_cons.mp hn with rfl | hn
        · exact hR
        · exact ih n hn hne

/-- Every nonempty list has a minimal element (Rocq `exists_minimal`). -/
theorem exists_minimal [DecidableEq α] [DecidableRel R]
    (antisymm : ∀ a b, R a b → R b a → a = b) (trans : ∀ a b c, R a b → R b c → R a c)
    {N : List α} (hN : N ≠ []) : ∃ m ∈ N, IsMinimal R m N := by
  cases hm : minimal R N with
  | none => exact absurd ((no_minimal_nil N).mp hm) hN
  | some m => exact ⟨m, minimal_in_N hm, m_is_minimal antisymm trans hm⟩

end RelMinimal

end StrandsLean
