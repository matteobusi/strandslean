/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/Strands.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Lattice
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# Strands, nodes and edges

This is the entry point of the strand space formalization. It defines signed terms,
strands, nodes, the communication edges `⟶` and strand-succession edges `⟹` of a strand
space, and origination of terms at nodes.

## Main definitions

* `SignedTerm A`: a term `⊕ m` (transmitted) or `⊖ m` (received) over the term algebra `A`.
* `Node S`: a node `⟨s, i⟩` of strand `s` at position `i`; `Node.term` is its signed term.
* `Node.unsTerm`, `Node.IsPositive`, `Node.IsNegative`: the unsigned term and the sign
  of a node.
* `Edge S`, `EdgeSet S`: pairs of nodes and finite lists of such pairs.
* `Interstrand` (`⟶`), `Intrastrand` (`⟹`): communication and strand-succession edges.
* `InterstrandTrans` (`⟶+`), `IntrastrandTrans` (`⟹+`): their transitive closures.
* `Occurs t n`, `Originates t n`: `t` occurs in node `n`, and `t` originates at `n`.
* `IsEdgeOf`, `IncidentTo`: membership of an edge in an edge set, and incidence of a node.

## Main statements

* `node_neg_pos_neq`: a positive node and a negative node are distinct.
* `isPositive_iff`, `isNegative_iff`, `not_isPositive_iff`: characterizations of signs.
* `interstrand_sign`: an edge `n ⟶ n'` goes from a positive node to a negative node.
* `intrastrand_iff`, `intrastrand_trans_iff`: characterizations of `⟹` and `⟹+`.
* `intrastrand_unique`: each node has at most one `⟹`-predecessor.
* `index_0_positive_originates`: a positive node at index `0` where `t` occurs
  originates `t`.

## Implementation notes

### From Rocq module functors to Lean type classes

StrandsRocq threads the term algebra and the strand type through module functors
(`TermSig`, `StrandSig`, `StrandSpaceSig`). In Lean we use type classes instead:

* `TermSig A` – a term algebra `A` with a decidable subterm relation `⊏` and a
  distinguished empty term `τ`;
* `StrandSig S A` – a type of strands `S` together with their traces `tr : S → List (SignedTerm A)`.

Every definition of the Rocq `StrandSpaceSig` lives in the `StrandsLean` namespace
and is generic over `[TermSig A] [StrandSig S A]`.

### Other design choices

* `Node` is a structure with fields `strand` and `index`, where Rocq uses the pair
  `Σ * nat`. The structure gives named projections and derived `DecidableEq`;
  `node_as_pair` recovers the pair view.
* Rocq sets of edges are lists (`EdgeSet`), so membership is `List` membership.
* `⟶+` and `⟹+` are Mathlib's `Relation.TransGen` of the one-step relations.
* Decidability lemmas of the Rocq development are type class instances
  (`DecidableRel Interstrand`, `Decidable (IncidentTo n E)`, …), so `decide` and
  `if … then` work on them directly.
* Relation properties are spelled out as `∀` statements rather than as Rocq predicates
  on relations.

### Naming

Theorem names are kept identical to the Rocq ones (they are already `snake_case`).
Definitions follow Lean conventions (`lowerCamelCase` for data, `UpperCamelCase` for
`Prop`-valued predicates); the Rosetta table in `README.md` lists every renaming, e.g.
`uns_term ↦ Node.unsTerm`, `is_positive ↦ Node.IsPositive`, `originates ↦ Originates`.

## References

* *Strands Rocq: Why is a Security Protocol Correct, Mechanically?*,
  CSF 2025, Section 2 (strand space definitions).
* F. J. Thayer, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security Protocol
  Correct?*, IEEE S&P 1998.
* Rocq file `Common/Strands.v` of StrandsRocq.
-/

namespace StrandsLean

set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false

/-! ### Terms -/

/-- Term signature: a set `A` with a subterm relation and a special empty term `τ`
(Rocq `TermSig`). Equality and the subterm relation must be decidable. -/
class TermSig (A : Type) where
  /-- The subterm relation, written `a ⊏ a'`. -/
  subterm : A → A → Prop
  /-- A special element representing an empty term, never appearing in protocol traces. -/
  τ : A
  [decEq : DecidableEq A]
  [decSubterm : DecidableRel subterm]

attribute [instance] TermSig.decEq TermSig.decSubterm

export TermSig (subterm τ)

@[inherit_doc] scoped infix:50 " ⊏ " => TermSig.subterm

/-- Signed terms carry a sign indicating whether a term is transmitted (`⊕ m`)
or received (`⊖ m`) (Rocq `sT`). -/
inductive SignedTerm (A : Type) where
  /-- Transmission (Rocq `Plus`, notation `⊕ m`). -/
  | plus : A → SignedTerm A
  /-- Reception (Rocq `Minus`, notation `⊖ m`). -/
  | minus : A → SignedTerm A
  deriving DecidableEq, Repr, Inhabited

@[inherit_doc] scoped notation:60 "⊕ " m:60 => SignedTerm.plus m
@[inherit_doc] scoped notation:60 "⊖ " m:60 => SignedTerm.minus m

namespace SignedTerm

variable {A : Type}

/-- Forget the sign (Rocq `uns`). -/
def uns : SignedTerm A → A
  | .plus m | .minus m => m

/-- Rocq `is_positive_term`. -/
def IsPositive : SignedTerm A → Prop
  | .plus _ => True
  | .minus _ => False

/-- Positivity of signed terms is decidable. -/
instance : DecidablePred (@IsPositive A) := fun t ↦ by
  cases t <;> simp only [IsPositive] <;> infer_instance

/-- `uns` of a transmitted term is the term itself. -/
@[simp] theorem uns_plus (m : A) : uns (.plus m) = m := rfl
/-- `uns` of a received term is the term itself. -/
@[simp] theorem uns_minus (m : A) : uns (.minus m) = m := rfl

end SignedTerm

/-! ### Strands -/

/-- A type of strands `S` whose traces are lists of signed terms over `A`
(Rocq `StrandSig`). -/
class StrandSig (S : Type) (A : outParam Type) where
  /-- The trace of a strand. -/
  tr : S → List (SignedTerm A)
  [decEq : DecidableEq S]

attribute [instance] StrandSig.decEq

export StrandSig (tr)

/-- A node is a pair `⟨s, i⟩` of a strand `s` and an index `i` into its trace
(Rocq `node__t := Σ * nat`). -/
structure Node (S : Type) where
  /-- The strand of the node (Rocq `strand`). -/
  strand : S
  /-- The position of the node in the trace of its strand (Rocq `index`). -/
  index : ℕ
  deriving DecidableEq, Repr

/-- An edge between two nodes (Rocq `edge__t`). -/
abbrev Edge (S : Type) := Node S × Node S

/-- A finite set of edges, represented as a list (Rocq `edge_set__t := set edge__t`). -/
abbrev EdgeSet (S : Type) := List (Edge S)

variable {A : Type} [TermSig A] {S : Type} [StrandSig S A]

namespace Node

/-- Rocq `node_as_pair`. -/
theorem node_as_pair (n : Node S) : n = ⟨n.strand, n.index⟩ := rfl

/-- The signed term at a node; out-of-range indices yield `⊖ τ` (Rocq `term`). -/
def term (n : Node S) : SignedTerm A :=
  (tr n.strand).getD n.index (⊖ τ)

/-- The term at a node, without sign (Rocq `uns_term`). -/
def unsTerm (n : Node S) : A := (term n).uns

/-- Rocq `is_positive`. -/
def IsPositive (n : Node S) : Prop :=
  match term n with
  | .plus _ => True
  | .minus _ => False

/-- Rocq `is_negative`. -/
def IsNegative (n : Node S) : Prop :=
  match term n with
  | .plus _ => False
  | .minus _ => True

/-- Positivity of nodes is decidable. -/
instance : DecidablePred (IsPositive (S := S)) := fun n ↦ by
  unfold IsPositive; split <;> infer_instance

/-- Negativity of nodes is decidable. -/
instance : DecidablePred (IsNegative (S := S)) := fun n ↦ by
  unfold IsNegative; split <;> infer_instance

end Node

open Node

/-! ### Node properties -/

section NodeProperties

/-- A positive node and a negative node are distinct. -/
theorem node_neg_pos_neq {n n' : Node S} (hpos : IsPositive n) (hneg : IsNegative n') :
    n ≠ n' := by
  rintro rfl
  unfold IsPositive at hpos; unfold IsNegative at hneg
  split at hpos <;> simp_all

/-- The term at a node whose index lies within its trace belongs to that trace. -/
theorem term_in_trace (n : Node S) (h : n.index < (tr n.strand).length) :
    term n ∈ tr n.strand := by
  simp [term, List.getElem?_eq_getElem h, List.getElem_mem]

/-- A node whose index lies beyond its trace carries the placeholder `⊖ τ`. -/
theorem term_overflow (n : Node S) (h : (tr n.strand).length ≤ n.index) :
    term n = ⊖ τ := by
  simp [term, List.getElem?_eq_none h]

/-- A node whose index lies beyond its trace has unsigned term `τ`. -/
theorem term_uns_overflow (n : Node S) (h : (tr n.strand).length ≤ n.index) :
    unsTerm n = τ := by
  simp [unsTerm, term_overflow n h]

/-- A positive node has an index strictly within its trace. -/
theorem node_positive_lt {n : Node S} (hpos : IsPositive n) :
    n.index < (tr n.strand).length := by
  by_contra h
  simp [IsPositive, term_overflow n (Nat.le_of_not_lt h)] at hpos

/-- The term of a positive node belongs to the trace of its strand. -/
theorem node_pos_in_trace {n : Node S} (hpos : IsPositive n) : term n ∈ tr n.strand :=
  term_in_trace n (node_positive_lt hpos)

/-- A node is positive iff its term is `⊕ t` for some `t`. -/
theorem isPositive_iff {n : Node S} : IsPositive n ↔ ∃ t, term n = ⊕ t := by
  unfold IsPositive; split <;> simp_all

/-- A node is negative iff its term is `⊖ t` for some `t`. -/
theorem isNegative_iff {n : Node S} : IsNegative n ↔ ∃ t, term n = ⊖ t := by
  unfold IsNegative; split <;> simp_all

/-- A node is not positive iff it is negative. -/
theorem not_isPositive_iff {n : Node S} : ¬ IsPositive n ↔ IsNegative n := by
  unfold IsPositive IsNegative; split <;> simp_all

end NodeProperties

/-! ### Edges -/

/-- Communication edge `n₁ ⟶ n₂`: `n₁` sends what `n₂` receives (Rocq `interstrand`). -/
def Interstrand (n₁ n₂ : Node S) : Prop :=
  match term n₁, term n₂ with
  | .plus t₁, .minus t₂ => t₁ = t₂
  | _, _ => False

/-- Strand succession `n₁ ⟹ n₂`: `n₂` immediately follows `n₁` on the same strand
(Rocq `intrastrand`). -/
def Intrastrand (n₁ n₂ : Node S) : Prop :=
  (⟨n₁.strand, n₁.index + 1⟩ : Node S) = n₂

@[inherit_doc] scoped infix:60 " ⟶ " => Interstrand
@[inherit_doc] scoped infix:60 " ⟹ " => Intrastrand

/-- Transitive closure of `⟶` (Rocq `interstrand_trans`). -/
abbrev InterstrandTrans : Node S → Node S → Prop := Relation.TransGen Interstrand
/-- Transitive closure of `⟹` (Rocq `intrastrand_trans`). -/
abbrev IntrastrandTrans : Node S → Node S → Prop := Relation.TransGen Intrastrand

@[inherit_doc] scoped infix:60 " ⟶+ " => InterstrandTrans
@[inherit_doc] scoped infix:50 " ⟹+ " => IntrastrandTrans

/-- `t` occurs in (is a subterm of the term of) node `n` (Rocq `occurs`). -/
def Occurs (t : A) (n : Node S) : Prop := t ⊏ unsTerm n

/-- `t` originates at `n`: `n` is positive, `t` occurs at `n`, and `t` does not
occur earlier on the strand (Rocq `originates`). -/
def Originates (t : A) (n : Node S) : Prop :=
  IsPositive n ∧ Occurs t n ∧ ∀ n', n' ⟹+ n → ¬ Occurs t n'

/-- Rocq `is_edge_of`. -/
def IsEdgeOf (n₁ n₂ : Node S) (C : EdgeSet S) : Prop := (n₁, n₂) ∈ C

/-- `n` is an endpoint of some edge of `E` (Rocq `incident_to`). -/
def IncidentTo (n : Node S) (E : EdgeSet S) : Prop :=
  ∃ n', (n, n') ∈ E ∨ (n', n) ∈ E

/-! ### Decidability -/

section Decidability

/-- The communication relation `⟶` is decidable. -/
instance : DecidableRel (Interstrand (S := S)) := fun n n' ↦ by
  -- Case on the two signed terms rather than `split`: `split` goes through the match
  -- splitter, a private auxiliary that kernel `decide` cannot see from other modules.
  unfold Interstrand
  generalize term n = a; generalize term n' = b
  cases a <;> cases b <;> dsimp only <;> infer_instance

/-- The strand-succession relation `⟹` is decidable. -/
instance : DecidableRel (Intrastrand (S := S)) := fun n n' ↦ by
  unfold Intrastrand; infer_instance

/-- Membership of an edge in an edge set is decidable. -/
instance (n₁ n₂ : Node S) (C : EdgeSet S) : Decidable (IsEdgeOf n₁ n₂ C) := by
  unfold IsEdgeOf; infer_instance

/-- Occurrence of a term in a node is decidable. -/
instance (t : A) (n : Node S) : Decidable (Occurs t n) := by
  unfold Occurs; infer_instance

/-- Incidence of a node to an edge set is decidable. -/
instance (n : Node S) (E : EdgeSet S) : Decidable (IncidentTo n E) :=
  decidable_of_iff (∃ e ∈ E, e.1 = n ∨ e.2 = n) (by
    constructor
    · rintro ⟨⟨a, b⟩, he, rfl | rfl⟩
      · exact ⟨b, .inl he⟩
      · exact ⟨a, .inr he⟩
    · rintro ⟨n', h | h⟩
      · exact ⟨_, h, .inl rfl⟩
      · exact ⟨_, h, .inr rfl⟩)

end Decidability

/-! ### `IncidentTo` -/

section IncidentToProperties

/-- Both endpoints of an edge of `E` are incident to `E`. -/
theorem edge_of_implies_incident_to {n n' : Node S} {E : EdgeSet S} (h : IsEdgeOf n n' E) :
    IncidentTo n E ∧ IncidentTo n' E :=
  ⟨⟨n', .inl h⟩, ⟨n, .inr h⟩⟩

/-- A node incident to `L ∪ E` is incident to `L` or to `E`. -/
theorem incident_to_union {n : Node S} {L E : EdgeSet S} (h : IncidentTo n (L ∪ E)) :
    IncidentTo n L ∨ IncidentTo n E := by
  obtain ⟨m, hm | hm⟩ := h <;> rcases List.mem_union_iff.mp hm with hm | hm
  · exact .inl ⟨m, .inl hm⟩
  · exact .inr ⟨m, .inl hm⟩
  · exact .inl ⟨m, .inr hm⟩
  · exact .inr ⟨m, .inr hm⟩

/-- A node incident to `(n₁, n₂) :: E` is `n₁`, `n₂`, or incident to `E`. -/
theorem incident_to_cons_inv {n n₁ n₂ : Node S} {E : EdgeSet S}
    (h : IncidentTo n ((n₁, n₂) :: E)) : n = n₁ ∨ n = n₂ ∨ IncidentTo n E := by
  obtain ⟨m, hm | hm⟩ := h <;> simp only [List.mem_cons, Prod.mk.injEq] at hm
  · rcases hm with ⟨rfl, -⟩ | hm
    · exact .inl rfl
    · exact .inr (.inr ⟨m, .inl hm⟩)
  · rcases hm with ⟨-, rfl⟩ | hm
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨m, .inr hm⟩)

end IncidentToProperties

/-! ### `⟶` -/

section InterstrandProperties

/-- An edge `n ⟶ n'` goes from a positive node `n` to a negative node `n'`. -/
theorem interstrand_sign {n n' : Node S} (h : n ⟶ n') : IsPositive n ∧ IsNegative n' := by
  unfold Interstrand at h
  unfold IsPositive IsNegative
  split at h <;> simp_all

/-- If all edges of `C` are `⟶` edges, no edge of `C` enters a positive node. -/
theorem no_inter_to_positive {C : EdgeSet S} {n : Node S}
    (hsub : ∀ n₁ n₂, (n₁, n₂) ∈ C → n₁ ⟶ n₂) (hpos : IsPositive n) (p : Node S) :
    (p, n) ∉ C := fun hin ↦
  node_neg_pos_neq hpos (interstrand_sign (hsub _ _ hin)).2 rfl

end InterstrandProperties

/-! ### `⟹` -/

section IntrastrandProperties

/-- `n ⟹ n'` iff `n` and `n'` lie on the same strand and `n'` has index `n.index + 1`. -/
@[simp] theorem intrastrand_iff {n n' : Node S} :
    n ⟹ n' ↔ n.strand = n'.strand ∧ n.index + 1 = n'.index := by
  obtain ⟨s, i⟩ := n; obtain ⟨s', i'⟩ := n'
  simp [Intrastrand]

/-- On a fixed strand `s`, `⟨s, i⟩ ⟹+ ⟨s, i'⟩` whenever `i < i'`. -/
theorem lt_intrastrand_index_0 {i i' : ℕ} (s : S) (h : i < i') :
    (⟨s, i⟩ : Node S) ⟹+ ⟨s, i'⟩ := by
  induction i', h using Nat.le_induction with
  | base => exact .single (by simp)
  | succ k _ ih => exact .tail ih (by simp)

/-- Two nodes on the same strand with `n.index < n'.index` are related by `⟹+`. -/
theorem lt_intrastrand_index {n n' : Node S} (hlt : n.index < n'.index)
    (hs : n.strand = n'.strand) : n ⟹+ n' := by
  obtain ⟨s, i⟩ := n; obtain ⟨s', i'⟩ := n'
  simp only at hs hlt; subst hs
  exact lt_intrastrand_index_0 s hlt

/-- A `⟹+` path strictly increases the index. -/
theorem intrastrand_index_lt {n n' : Node S} (h : n ⟹+ n') : n.index < n'.index := by
  induction h with
  | single h => simp at h; omega
  | tail _ h ih => simp at h; omega

/-- A `⟹+` path stays on a single strand. -/
theorem intrastrand_same {n n' : Node S} (h : n ⟹+ n') : n.strand = n'.strand := by
  induction h with
  | single h => exact (intrastrand_iff.mp h).1
  | tail _ h ih => exact ih.trans (intrastrand_iff.mp h).1

/-- `⟹+` is irreflexive. -/
theorem intrastrand_irreflexive {n n' : Node S} (h : n ⟹+ n') : n ≠ n' := by
  rintro rfl; exact (intrastrand_index_lt h).false

/-- Each node has at most one `⟹`-predecessor: if `n ⟹ n''` and `n' ⟹ n''`, then `n = n'`. -/
theorem intrastrand_unique {n n' n'' : Node S} (h : n ⟹ n'') (h' : n' ⟹ n'') : n = n' := by
  obtain ⟨s, i⟩ := n; obtain ⟨s', i'⟩ := n'
  simp only [intrastrand_iff] at h h'
  obtain ⟨s'', i''⟩ := n''
  simp only at h h'
  obtain ⟨rfl, _⟩ := h; obtain ⟨rfl, _⟩ := h'
  simp only [Node.mk.injEq, true_and]; omega

/-- If all edges of `L` are `⟹` edges, no edge of `L` enters the node `⟨s, 0⟩`. -/
theorem no_intra_to_zero {L : EdgeSet S} (hsub : ∀ n₁ n₂, (n₁, n₂) ∈ L → n₁ ⟹ n₂) (s : S)
    (p : Node S) : (p, ⟨s, 0⟩) ∉ L := fun hin ↦ by
  have := hsub _ _ hin; simp at this

/-- `n ⟹+ n'` iff `n` and `n'` lie on the same strand and `n.index < n'.index`. -/
theorem intrastrand_trans_iff {n n' : Node S} :
    n ⟹+ n' ↔ n.strand = n'.strand ∧ n.index < n'.index :=
  ⟨fun h ↦ ⟨intrastrand_same h, intrastrand_index_lt h⟩,
   fun ⟨h₁, h₂⟩ ↦ lt_intrastrand_index h₂ h₁⟩

end IntrastrandProperties

/-! ### Origination -/

section OriginatesProperties

/-- A node at which `t` originates lies strictly within its trace. -/
theorem originates_lt {n : Node S} {t : A} (h : Originates t n) :
    n.index < (tr n.strand).length :=
  node_positive_lt h.1

/-- A positive node at index `0` at which `t` occurs originates `t`. -/
theorem index_0_positive_originates {n : Node S} {t : A} (hsub : t ⊏ unsTerm n)
    (hpos : IsPositive n) (h0 : n.index = 0) : Originates t n :=
  ⟨hpos, hsub, fun _ h ↦ absurd (intrastrand_index_lt h) (by omega)⟩

end OriginatesProperties

end StrandsLean
