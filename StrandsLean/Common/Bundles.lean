/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/Bundles.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.BundleRelations
public import StrandsLean.Common.RelMinimal

@[expose] public section

/-!
# Bundles

A bundle is a finite graph of nodes with strand-succession (`intra`) and
communication (`inter`) edges (Rocq `bundle_type`). `IsBundle B` collects the
conditions of the strand space papers as named fields instead of a conjunction.

Membership `n ∈ B` replaces Rocq's `is_node_of n B`.

## Main definitions

* `Bundle S`: a list of nodes with lists of `intra` and `inter` edges; `Bundle.edges`
  is the union of the two edge lists.
* `IsSub B`: the `intra` and `inter` edges of `B` are `⟹` and `⟶` edges between nodes of `B`.
* `IsBundle B`: `B` is a sub-bundle with unique senders for negative nodes, closure
  under `⟹`-predecessors, and acyclicity.
* `OriginatesAtMostOnceIn C t`, `UniquelyOriginatesIn C t`: origination of `t` within `C`.
* `IsStrandOf s B`: all nodes of strand `s` belong to `B`.
* `SignClosed B N`, `SignClosedWeak B N`: sign-closure properties of a list of nodes `N`.
* `StrandspaceBundle B SSp`: a bundle whose strands all lie in the strand space `SSp`.

## Main statements

* `bundle_le_po`: `⪯` is a partial order on the edges of a bundle (Lemma 2.6).
* `bundle_le_antisymm`: antisymmetry of `⪯` on a bundle (Lemma 2.6).
* `minimal_is_positive`: the `⪯`-minimal element of a sign-closed set of nodes is
  positive (Lemma 2.7).
* `minimal_is_positive_weak`: the same, for weakly sign-closed sets.
* `exists_minimal_bundle`: every nonempty set of nodes of a bundle has a `⪯`-minimal
  element.
* `index_lt_strand_implies_is_node_of`, `mem_of_mem_of_index_lt`: a bundle contains
  the earlier nodes of each of its strands.
* `last_node_implies_is_strand_of`: a bundle containing the last node of a strand
  contains the whole strand.
* `interstrand_exists_prec_positive_lt_uns`: every negative node has a positive
  `≺`-predecessor with the same unsigned term.

## Implementation notes

* `Bundle` is a structure with named fields `nodes`, `intra`, `inter` (Rocq record
  `bundle_type`), so each component is accessed by name.
* `IsBundle` is a structure extending `IsSub` with named fields `inter_unique`,
  `intra_closed` and `acyclic` (Rocq `is_bundle`, a conjunction of four clauses), instead
  of a conjunction. The inherited part is accessed as `hB.toIsSub`, and the clauses
  as `hB.inter_unique`, `hB.acyclic`, …
* Finiteness of bundles, a Rocq clause, is free here, because bundles are lists.
* `n ∈ B` is a `Membership` instance (Rocq `is_node_of n B`); decidability comes from
  membership in the node list.
* Relation properties are spelled out as `∀` statements, e.g. `acyclic` is
  `∀ n, ¬ (B.edges ⊢ n ≺ n)`, and `bundle_le_po` states reflexivity, antisymmetry and
  transitivity explicitly (Rocq `partialorder`).
* `≺` and `⪯` are the Mathlib closures of `BundleRelations`.
* Origination uniqueness comes in two forms. `OriginatesAtMostOnceIn` is the one the
  development uses: it needs no witness, and it can be assumed over a class of terms.
  `UniquelyOriginatesIn` also asks for an origination node.
* Lemma 2.7 is proved twice: for `SignClosed`, and for the weaker `SignClosedWeak`,
  which the S&P argument needs. The original paper missed this property
  (see the docstring of `SignClosedWeak`).

## References

* *Strands Rocq: Why is a Security Protocol Correct, Mechanically?*,
  CSF 2025, Section 2 (Lemmas 2.6 and 2.7).
* F. J. Thayer, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security Protocol
  Correct?*, IEEE S&P 1998, Lemmas 2.6 and 2.7.
* Rocq file `Common/Bundles.v` of StrandsRocq.
-/

namespace StrandsLean

set_option linter.unusedSectionVars false

open Node

/-- A (candidate) bundle: a set of nodes with `⟹` edges `intra` and `⟶` edges `inter`
(Rocq `bundle_type`). -/
structure Bundle (S : Type) where
  /-- The nodes. -/
  nodes : List (Node S)
  /-- Strand-succession edges, `n₁ ⟹ n₂`. -/
  intra : EdgeSet S
  /-- Communication edges, `n₁ ⟶ n₂`. -/
  inter : EdgeSet S
  deriving DecidableEq, Repr

variable {A : Type} [TermSig A] {S : Type} [StrandSig S A]

namespace Bundle

/-- `n ∈ B` is Rocq's `is_node_of n B`. -/
instance : Membership (Node S) (Bundle S) := ⟨fun B n ↦ n ∈ B.nodes⟩

/-- Membership in a bundle unfolds to membership in its list of nodes. -/
theorem mem_def {n : Node S} {B : Bundle S} : n ∈ B ↔ n ∈ B.nodes := Iff.rfl

/-- Membership of a node in a bundle is decidable, as membership in its node list. -/
instance (n : Node S) (B : Bundle S) : Decidable (n ∈ B) :=
  inferInstanceAs (Decidable (n ∈ B.nodes))

/-- All edges of a bundle (Rocq `edges`). -/
def edges (B : Bundle S) : EdgeSet S := B.intra ∪ B.inter

end Bundle

open Bundle

/-- `t` originates at no more than one node of `C`: uniqueness without existence.
This is the form the development actually uses: every site applies it to two
origination proofs to identify the nodes, and none needs a witness. It is also the
only one of the two that can be assumed uniformly over a class of terms, since
`UniquelyOriginatesIn` would additionally demand that every term of the class
originate in `C` (Rocq `originates_at_most_once_in`). -/
def OriginatesAtMostOnceIn (C : Bundle S) (t : A) : Prop :=
  ∀ n n', n ∈ C → n' ∈ C → Originates t n → Originates t n' → n = n'

/-- Unique origination as in the strand space papers: `t` originates in `C`, and at
exactly one node. Prefer `OriginatesAtMostOnceIn` unless a witness is genuinely
needed. Both are relative to `C`: over all strands the property is unsatisfiable,
as `(0, [⊕ t])` and `(1, [⊕ t])` both originate `t` (Rocq `uniquely_originates_in`). -/
def UniquelyOriginatesIn (C : Bundle S) (t : A) : Prop :=
  (∃ n, n ∈ C ∧ Originates t n) ∧ OriginatesAtMostOnceIn C t

/-- All nodes of strand `s` belong to `B` (Rocq `is_strand_of`). -/
def IsStrandOf (s : S) (B : Bundle S) : Prop :=
  ∀ n : Node S, n.strand = s → n.index < (tr n.strand).length → n ∈ B

/-- Rocq `node_subset_of`. -/
def NodeSubsetOf (N : List (Node S)) (B : Bundle S) : Prop := ∀ n ∈ N, n ∈ B

/-- `B` is a sub-graph of the strand space graph (Rocq `is_sub`). -/
structure IsSub (B : Bundle S) : Prop where
  /-- `intra` edges are `⟹` edges. -/
  intra_sub : ∀ n₁ n₂, IsEdgeOf n₁ n₂ B.intra → n₁ ⟹ n₂
  /-- `inter` edges are `⟶` edges. -/
  inter_sub : ∀ n₁ n₂, IsEdgeOf n₁ n₂ B.inter → n₁ ⟶ n₂
  /-- `intra` edges only relate nodes of `B`. -/
  intra_nodes : ∀ n, IncidentTo n B.intra → n ∈ B
  /-- `inter` edges only relate nodes of `B`. -/
  inter_nodes : ∀ n, IncidentTo n B.inter → n ∈ B

/-- `B` is a bundle (Rocq `is_bundle`). Finiteness comes for free from lists. -/
structure IsBundle (B : Bundle S) : Prop extends IsSub B where
  /-- Every negative node receives from exactly one node. Membership of the sender in
  `B` is implied by `inter_nodes`. -/
  inter_unique : ∀ n₁ ∈ B.nodes, IsNegative n₁ → ∃! n₂, IsEdgeOf n₂ n₁ B.inter
  /-- If `n₁ ∈ B` and `n₂ ⟹ n₁`, then `(n₂, n₁)` is an `intra` edge of `B`. -/
  intra_closed : ∀ n₁ n₂, n₁ ∈ B.nodes → n₂ ⟹ n₁ → IsEdgeOf n₂ n₁ B.intra
  /-- The graph is acyclic: the transitive closure of the edges is irreflexive. -/
  acyclic : ∀ n, ¬ (B.edges ⊢ n ≺ n)

/-- All strands of `B` belong to the strand space `SSp` (Rocq `bundle_in_SS`). -/
def BundleInSS (B : Bundle S) (SSp : S → Prop) : Prop := ∀ n ∈ B, SSp n.strand

/-- Rocq `strandspace_bundle`. -/
def StrandspaceBundle (B : Bundle S) (SSp : S → Prop) : Prop :=
  IsBundle B ∧ BundleInSS B SSp

/-! ### Bundle properties -/

section BundleProperties

variable {B : Bundle S} (hB : IsBundle B)
include hB

/-- A bundle is closed under `⟹+`-predecessors: if `n' ∈ B` and `n ⟹+ n'`, then `n ∈ B`. -/
theorem bundle_intrastrand_prefix_closed {n n' : Node S} (hn' : n' ∈ B) (h : n ⟹+ n') :
    n ∈ B := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact hB.intra_nodes _ (edge_of_implies_incident_to (hB.intra_closed _ _ hn' h)).1
  | head h _ ih => exact hB.intra_nodes _ (edge_of_implies_incident_to (hB.intra_closed _ _ ih h)).1

/-- If `n` and `n'` lie on the same strand, `n.index < n'.index`, and `n' ∈ B`, then `n ∈ B`. -/
theorem index_lt_strand_implies_is_node_of {n n' : Node S} (hlt : n.index < n'.index)
    (hs : n.strand = n'.strand) (hn' : n' ∈ B) : n ∈ B :=
  bundle_intrastrand_prefix_closed hB hn' (lt_intrastrand_index hlt hs)

/-- Convenience form of `index_lt_strand_implies_is_node_of`: if `⟨s, j⟩ ∈ B` and
`i < j`, then `⟨s, i⟩ ∈ B` (same strand, index below `j`). -/
theorem mem_of_mem_of_index_lt {s : S} {i j : ℕ} (hin : (⟨s, j⟩ : Node S) ∈ B) (h : i < j) :
    (⟨s, i⟩ : Node S) ∈ B :=
  index_lt_strand_implies_is_node_of (n := ⟨s, i⟩) (n' := ⟨s, j⟩) hB h rfl hin

/-- If a node of `B` is the last node of its strand, then every node of that strand is in `B`. -/
theorem last_node_implies_is_strand_of {n : Node S}
    (hlast : n.index = (tr n.strand).length - 1) (hn : n ∈ B) : IsStrandOf n.strand B := by
  intro m hs hlt
  by_cases hi : m.index = (tr n.strand).length - 1
  · obtain ⟨s, i⟩ := m; obtain ⟨s', i'⟩ := n
    simp only at hs hi hlast; subst hs; subst hi
    simpa [hlast] using hn
  · exact index_lt_strand_implies_is_node_of hB (by rw [hs] at hlt; omega) hs hn

end BundleProperties

/-! ### Bundle relation properties -/

section BundleRelationProperties

variable {B : Bundle S}

variable (hB : IsBundle B)
include hB

/-- First part of Lemma 2.6: `⪯` is antisymmetric (Rocq `bundle_le_antisymm`). -/
theorem bundle_le_antisymm {n n' : Node S} (h : B.edges ⊢ n ⪯ n') (h' : B.edges ⊢ n' ⪯ n) :
    n = n' :=
  bundle_le_antisymm_acyclic hB.acyclic h h'

/-- First part of Lemma 2.6 of the S&P paper: `⪯` is a partial order
(Rocq `bundle_le_po`). -/
theorem bundle_le_po :
    (∀ n, B.edges ⊢ n ⪯ n) ∧
    (∀ n n', B.edges ⊢ n ⪯ n' → B.edges ⊢ n' ⪯ n → n = n') ∧
    (∀ n n' n'', B.edges ⊢ n ⪯ n' → B.edges ⊢ n' ⪯ n'' → B.edges ⊢ n ⪯ n'') :=
  ⟨fun _ ↦ .refl, fun _ _ ↦ bundle_le_antisymm hB, fun _ _ _ ↦ .trans⟩

/-- A `⟹+` path ending at a node of `B` gives a `≺` path in the edges of `B`. -/
theorem intrastrand_implies_bundle_lt {n₀ n₁ : Node S} (hn₁ : n₁ ∈ B) (h : n₀ ⟹+ n₁) :
    B.edges ⊢ n₀ ≺ n₁ := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact .single (List.mem_union_left (hB.intra_closed _ _ hn₁ h) _)
  | head h h' ih =>
    have hb := bundle_intrastrand_prefix_closed hB hn₁ h'
    exact .head (List.mem_union_left (hB.intra_closed _ _ hb h) _) ih

/-- A `⟹+` path ending at a node of `B` gives a `⪯` path in the edges of `B`. -/
theorem intrastrand_implies_bundle_le {n₀ n₁ : Node S} (hn₁ : n₁ ∈ B) (h : n₀ ⟹+ n₁) :
    B.edges ⊢ n₀ ⪯ n₁ :=
  bundle_lt_then_le (intrastrand_implies_bundle_lt hB hn₁ h)

/-- Two nodes on the same strand, the first at a lower or equal index, are `⪯`-related in `B`. -/
theorem index_le_strand_implies_bundle_le {n₀ n₁ : Node S} (hle : n₀.index ≤ n₁.index)
    (hs : n₀.strand = n₁.strand) (hn₁ : n₁ ∈ B) : B.edges ⊢ n₀ ⪯ n₁ := by
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact intrastrand_implies_bundle_le hB hn₁ (lt_intrastrand_index hlt hs)
  · obtain ⟨s, i⟩ := n₀; obtain ⟨s', i'⟩ := n₁
    simp only at hs heq; subst hs heq; exact .refl

/-- Two nodes on the same strand, the first at a lower index, are `≺`-related in `B`. -/
theorem index_lt_strand_implies_bundle_lt {n₀ n₁ : Node S} (hlt : n₀.index < n₁.index)
    (hs : n₀.strand = n₁.strand) (hn₁ : n₁ ∈ B) : B.edges ⊢ n₀ ≺ n₁ :=
  intrastrand_implies_bundle_lt hB hn₁ (lt_intrastrand_index hlt hs)

end BundleRelationProperties

/-! ### Minimal elements (Lemmas 2.6 and 2.7) -/

section BundleMinimal

variable {B : Bundle S}

/-- Second part of Lemma 2.6 (Rocq `sign_closed`). -/
def SignClosed (B : Bundle S) (N : List (Node S)) : Prop :=
  NodeSubsetOf N B →
    ∀ m m', m ∈ B → m' ∈ B → unsTerm m = unsTerm m' → (m ∈ N ↔ m' ∈ N)

/-- This property is necessary to prove the S&P results; the authors of the original
paper missed it (Rocq `sign_closed_weak`). -/
def SignClosedWeak (B : Bundle S) (N : List (Node S)) : Prop :=
  NodeSubsetOf N B →
    ∀ m ∈ N, IsNegative m → ∃ m' ∈ N, IsPositive m' ∧ B.edges ⊢ m' ≺ m

variable (hB : IsBundle B)
include hB

/-- Lemma 2.7: the minimal element of a sign-closed set of nodes is positive
(Rocq `minimal_is_positive`). -/
theorem minimal_is_positive {N : List (Node S)} (hsub : NodeSubsetOf N B)
    (hsign : SignClosed B N) {m : Node S} (hm : m ∈ N)
    (hmin : IsMinimal (BundleLe B.edges) m N) : IsPositive m := by
  by_contra hneg
  rw [not_isPositive_iff] at hneg
  obtain ⟨n₂, he, -⟩ := hB.inter_unique m (hsub m hm) hneg
  have hinter := hB.inter_sub _ _ he
  have hn₂ : n₂ ∈ B := hB.inter_nodes _ (edge_of_implies_incident_to he).1
  have huns : unsTerm n₂ = unsTerm m := by
    unfold Interstrand at hinter; unfold unsTerm
    split at hinter <;> simp_all
  have hn₂N : n₂ ∈ N := (hsign hsub _ _ hn₂ (hsub m hm) huns).mpr hm
  have hne : n₂ ≠ m := node_neg_pos_neq (interstrand_sign hinter).1 hneg
  exact hmin hm n₂ hn₂N hne (bundle_le_one (List.mem_union_right _ he))

/-- Any negative node is preceded (`≺`) by a positive node with the same unsigned term
(Rocq `interstrand_exists_prec_positive_lt_uns`). -/
theorem interstrand_exists_prec_positive_lt_uns {m : Node S} (hm : m ∈ B)
    (hneg : IsNegative m) :
    ∃ m', m' ∈ B ∧ IsPositive m' ∧ B.edges ⊢ m' ≺ m ∧ unsTerm m = unsTerm m' := by
  obtain ⟨m', he, -⟩ := hB.inter_unique m hm hneg
  have hinter := hB.inter_sub _ _ he
  refine ⟨m', hB.inter_nodes _ (edge_of_implies_incident_to he).1,
    (interstrand_sign hinter).1, bundle_lt_one (List.mem_union_right _ he), ?_⟩
  unfold Interstrand at hinter; unfold unsTerm
  split at hinter <;> simp_all

/-- Sign-closedness implies the weak form `SignClosedWeak`. -/
theorem sign_closed_implies_weak {N : List (Node S)} (h : SignClosed B N) :
    SignClosedWeak B N := by
  intro hsub m hm hneg
  obtain ⟨m', hm'B, hpos, hlt, huns⟩ := interstrand_exists_prec_positive_lt_uns hB (hsub m hm) hneg
  exact ⟨m', (h hsub _ _ (hsub m hm) hm'B huns).mp hm, hpos, hlt⟩

/-- Lemma 2.7 (new): the minimal element of a weakly sign-closed set of nodes is
positive (Rocq `minimal_is_positive_weak`). -/
theorem minimal_is_positive_weak {N : List (Node S)} (hsub : NodeSubsetOf N B)
    (hsign : SignClosedWeak B N) {m : Node S} (hm : m ∈ N)
    (hmin : IsMinimal (BundleLe B.edges) m N) : IsPositive m := by
  by_contra hneg
  rw [not_isPositive_iff] at hneg
  obtain ⟨m', hm', hpos, hlt⟩ := hsign hsub m hm hneg
  exact hmin hm m' hm' (node_neg_pos_neq hpos hneg) (bundle_lt_then_le hlt)

/-- Every nonempty set of nodes of a bundle has a `⪯`-minimal element
(Rocq `exists_minimal_bundle`). -/
theorem exists_minimal_bundle {N : List (Node S)} (hN : N ≠ []) :
    ∃ m ∈ N, IsMinimal (BundleLe B.edges) m N :=
  exists_minimal (fun _ _ ↦ bundle_le_antisymm hB) (fun _ _ _ ↦ .trans) hN

end BundleMinimal

end StrandsLean
