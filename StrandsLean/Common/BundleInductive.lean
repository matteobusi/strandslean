/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/BundleInductive.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.Bundles
public import Mathlib.Data.List.Dedup

@[expose] public section

/-!
# An inductive characterization of bundles

`IndBundle` builds a bundle one node at a time: each new node is either positive
(it sends), or negative (it receives from a node already present), and it is either
the first node of its strand or the successor of a node already present. Soundness
says that every graph built this way is a bundle; completeness says that every bundle
is, up to the order and multiplicity of its lists, built this way.

## Main definitions

* `IndBundle`: the inductive predicate, with constructors `empty`, `send0`, `send`,
  `recv0`, `recv` (Rocq `G_empty`, `G_pos_zero`, `G_pos`, `G_neg_zero`, `G_neg`).
* `SameSet C D`: the lists `C` and `D` have the same elements.
* `removeEdgesTo n E`: the edges of `E` not leading to `n`.
* `Sink m B`: `m` is a `⪯`-maximal node of `B`.

## Main statements

* `IndBundle_sound`: every `IndBundle` is a bundle (JLAMP Theorem 1).
* `is_bundle_sink`, `is_bundle_remove_sink`: nonempty bundles have a sink, and removing
  it (with its incoming edges) yields a bundle.
* `IndBundle_complete`: every bundle has the same nodes and edges, as sets, as some
  `IndBundle` (JLAMP Theorem 3).

## Implementation notes

* Constructors take named hypotheses (`hG`, `hin`, `hnin`, …) as implicit-binder
  arguments, mirroring the named Rocq hypotheses (`HG_pos`, `Hin_pos`, …).
* Rocq `set_remove eq_node__t_dec` is `List.erase`, `nodup` is `List.dedup`, and
  `set_union` is `∪` on lists.
* The Rocq `contra_acyclic` tactic, which searched the context for a contradiction
  in each acyclicity case, is replaced by two small lemmas about adding an edge into a
  node without outgoing paths (`eq_of_bundleLe_cons_of_fresh`, `acyclic_cons_of_fresh`),
  plus `IndBundle.eq_of_bundleLe_of_not_mem`: a node outside an `IndBundle` has no
  outgoing path in it. The proof-local Rocq tactics of `IndBundle_complete`
  (`empty_case`, `same_no_target`, …) are inlined as term-mode proofs.
* The `Haux` assertion of `IndBundle_complete` (induction on a bound on the number of
  nodes) is the private theorem `IndBundle_complete_aux`.
* All statements are faithful to Rocq.

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Section 3: Figure 2, Theorems 1 and 3.
* Rocq file `Common/BundleInductive.v`.
-/

namespace StrandsLean

set_option linter.unusedSectionVars false

open Node Bundle

variable {A : Type} [TermSig A] {S : Type} [StrandSig S A]

/-- Bundles built node by node, following the rules of JLAMP Figure 2
(Rocq `IndBundle`). -/
inductive IndBundle : Bundle S → Prop
  /-- The empty bundle (Rocq `G_empty`, rule Empty). -/
  | empty : IndBundle ⟨[], [], []⟩
  /-- Add a fresh positive node at index `0` (Rocq `G_pos_zero`, rule Send0). -/
  | send0 {n : Node S} {N : List (Node S)} {L C : EdgeSet S}
      (hG : IndBundle ⟨N, L, C⟩) (hnin : n ∉ N) (hpos : IsPositive n) (hindex : n.index = 0) :
      IndBundle ⟨n :: N, L, C⟩
  /-- Add a fresh positive node `n'` after its predecessor `n`
  (Rocq `G_pos`, rule Send). -/
  | send {n n' : Node S} {N : List (Node S)} {L C : EdgeSet S}
      (hG : IndBundle ⟨N, L, C⟩) (hin : n ∈ N) (hnin : n' ∉ N) (hpos : IsPositive n')
      (hintra : n ⟹ n') :
      IndBundle ⟨n' :: N, (n, n') :: L, C⟩
  /-- Add a fresh negative node `n'` at index `0`, receiving from `n`
  (Rocq `G_neg_zero`, rule Recv0). -/
  | recv0 {n n' : Node S} {N : List (Node S)} {L C : EdgeSet S}
      (hG : IndBundle ⟨N, L, C⟩) (hin : n ∈ N) (hnin : n' ∉ N) (hinter : n ⟶ n')
      (hindex : n'.index = 0) :
      IndBundle ⟨n' :: N, L, (n, n') :: C⟩
  /-- Add a fresh negative node `n''` after its predecessor `n'`, receiving from `n`
  (Rocq `G_neg`, rule Recv). -/
  | recv {n n' n'' : Node S} {N : List (Node S)} {L C : EdgeSet S}
      (hG : IndBundle ⟨N, L, C⟩) (hin : n ∈ N) (hin' : n' ∈ N) (hnin : n'' ∉ N)
      (hinter : n ⟶ n'') (hintra : n' ⟹ n'') :
      IndBundle ⟨n'' :: N, (n', n'') :: L, (n, n'') :: C⟩

/-! ### Soundness -/

section IndBundleSoundness

/-- The endpoints of the `intra` edges of an `IndBundle` are nodes of it. -/
theorem IndBundle_intra_incident_is_node {G : Bundle S} (hG : IndBundle G) :
    ∀ n, IncidentTo n G.intra → n ∈ G := by
  induction hG with
  | empty => rintro n ⟨_, h | h⟩ <;> simp at h
  | send0 _ _ _ _ ih => exact fun n h ↦ List.mem_cons_of_mem _ (ih n h)
  | recv0 _ _ _ _ _ ih => exact fun n h ↦ List.mem_cons_of_mem _ (ih n h)
  | send _ hin _ _ _ ih | recv _ _ hin _ _ _ ih =>
    intro n h
    rcases incident_to_cons_inv h with rfl | rfl | h
    · exact List.mem_cons_of_mem _ hin
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih n h)

/-- The endpoints of the `inter` edges of an `IndBundle` are nodes of it. -/
theorem IndBundle_inter_incident_is_node {G : Bundle S} (hG : IndBundle G) :
    ∀ n, IncidentTo n G.inter → n ∈ G := by
  induction hG with
  | empty => rintro n ⟨_, h | h⟩ <;> simp at h
  | send0 _ _ _ _ ih => exact fun n h ↦ List.mem_cons_of_mem _ (ih n h)
  | send _ _ _ _ _ ih => exact fun n h ↦ List.mem_cons_of_mem _ (ih n h)
  | recv0 _ hin _ _ _ ih | recv _ hin _ _ _ _ ih =>
    intro n h
    rcases incident_to_cons_inv h with rfl | rfl | h
    · exact List.mem_cons_of_mem _ hin
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih n h)

/-- The `intra` edges of an `IndBundle` are `⟹` edges. -/
theorem IndBundle_is_subIntra {G : Bundle S} (hG : IndBundle G) :
    ∀ n n', IsEdgeOf n n' G.intra → n ⟹ n' := by
  induction hG with
  | empty => intro _ _ h; simp [IsEdgeOf] at h
  | send0 _ _ _ _ ih | recv0 _ _ _ _ _ ih => exact ih
  | send _ _ _ _ hintra ih | recv _ _ _ _ _ hintra ih =>
    intro m m' h
    simp only [IsEdgeOf, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hintra
    · exact ih _ _ h

/-- The `inter` edges of an `IndBundle` are `⟶` edges. -/
theorem IndBundle_is_subInter {G : Bundle S} (hG : IndBundle G) :
    ∀ n n', IsEdgeOf n n' G.inter → n ⟶ n' := by
  induction hG with
  | empty => intro _ _ h; simp [IsEdgeOf] at h
  | send0 _ _ _ _ ih | send _ _ _ _ _ ih => exact ih
  | recv0 _ _ _ hinter _ ih | recv _ _ _ _ hinter _ ih =>
    intro m m' h
    simp only [IsEdgeOf, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hinter
    · exact ih _ _ h

/-- Every negative node of an `IndBundle` receives from exactly one node. -/
theorem IndBundle_interstrand {G : Bundle S} (hG : IndBundle G) :
    ∀ n₁ ∈ G.nodes, IsNegative n₁ → ∃! n₂, IsEdgeOf n₂ n₁ G.inter := by
  induction hG with
  | empty => intro _ h; simp at h
  | send0 _ _ hpos _ ih | send _ _ _ hpos _ ih =>
    intro q hq hneg
    rcases List.mem_cons.mp hq with rfl | hq
    · exact absurd rfl (node_neg_pos_neq hpos hneg)
    · exact ih q hq hneg
  | @recv0 n n' N L C hG _ hnin _ _ ih | @recv n _ n' N L C hG _ _ hnin _ _ ih =>
    intro q hq hneg
    simp only [IsEdgeOf, List.mem_cons, Prod.mk.injEq] at ih ⊢
    rcases List.mem_cons.mp hq with rfl | hq
    · -- the new node receives from `n`, and from nobody else since it is fresh
      refine ⟨n, .inl ⟨rfl, rfl⟩, fun x hx ↦ ?_⟩
      rcases hx with ⟨rfl, -⟩ | hx
      · rfl
      · exact absurd (IndBundle_inter_incident_is_node hG _ ⟨x, .inr hx⟩) hnin
    · -- an old node: the new edge does not lead to it
      obtain ⟨src, hsrc, huniq⟩ := ih q hq hneg
      refine ⟨src, .inr hsrc, fun x hx ↦ ?_⟩
      rcases hx with ⟨-, hqn⟩ | hx
      · exact absurd (hqn ▸ hq) hnin
      · exact huniq x hx

/-- `IndBundle`s are closed under `⟹`-predecessors, with the corresponding `intra`
edge. -/
theorem IndBundle_intrastrand {G : Bundle S} (hG : IndBundle G) :
    ∀ n₁ n₂, n₁ ∈ G.nodes → n₂ ⟹ n₁ → IsEdgeOf n₂ n₁ G.intra := by
  induction hG with
  | empty => intro _ _ h; simp at h
  | send0 _ _ _ hindex ih | recv0 _ _ _ _ hindex ih =>
    intro t p ht hintra
    rcases List.mem_cons.mp ht with rfl | ht
    · -- a node at index `0` has no predecessor
      simp only [intrastrand_iff] at hintra; omega
    · exact ih t p ht hintra
  | send _ _ _ _ hintra' ih | recv _ _ _ _ _ hintra' ih =>
    intro t p ht hintra
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [intrastrand_unique hintra' hintra]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih t p ht hintra)

/-- Rocq `set_union_cons_l_incl` (local). -/
private theorem set_union_cons_l_incl [DecidableEq S] {e x : Edge S} {L C : EdgeSet S}
    (h : x ∈ (e :: L) ∪ C) : x ∈ e :: (L ∪ C) := by
  simp only [List.mem_union_iff, List.mem_cons] at h ⊢; tauto

/-- Rocq `set_union_cons_r_incl` (local). -/
private theorem set_union_cons_r_incl [DecidableEq S] {e x : Edge S} {L C : EdgeSet S}
    (h : x ∈ L ∪ (e :: C)) : x ∈ e :: (L ∪ C) := by
  simp only [List.mem_union_iff, List.mem_cons] at h ⊢; tauto

/-- Rocq `set_union_cons_lr_incl` (local). -/
private theorem set_union_cons_lr_incl [DecidableEq S] {e₁ e₂ x : Edge S} {L C : EdgeSet S}
    (h : x ∈ (e₁ :: L) ∪ (e₂ :: C)) : x ∈ e₁ :: e₂ :: (L ∪ C) := by
  simp only [List.mem_union_iff, List.mem_cons] at h ⊢; tauto

/-- A node `v` without outgoing paths in `E` (`E ⊢ v ⪯ m` forces `v = m`) still has none
after adding an edge `(a, v)` into it. No Rocq counterpart: with
`acyclic_cons_of_fresh` it replaces the `contra_acyclic` tactic. -/
private theorem eq_of_bundleLe_cons_of_fresh [DecidableEq S] {E : EdgeSet S} {a v : Node S}
    (hfresh : ∀ m, E ⊢ v ⪯ m → v = m) (hav : a ≠ v) :
    ∀ m, ((a, v) :: E) ⊢ v ⪯ m → v = m := by
  intro m h
  rcases bundle_le_iff.mp h with h | ⟨h₁, -⟩
  · exact hfresh m h
  · exact absurd (hfresh a h₁).symm hav

/-- Adding an edge `(a, v)` into a node `v` without outgoing paths keeps `E` acyclic.
No Rocq counterpart (replaces the `contra_acyclic` tactic). -/
private theorem acyclic_cons_of_fresh [DecidableEq S] {E : EdgeSet S} {a v : Node S}
    (hfresh : ∀ m, E ⊢ v ⪯ m → v = m) (hav : a ≠ v) (hacyc : ∀ x, ¬ E ⊢ x ≺ x) :
    ∀ x, ¬ ((a, v) :: E) ⊢ x ≺ x := by
  intro x h
  rcases bundle_lt_iff.mp h with h | ⟨h₁, h₂⟩
  · exact hacyc x h
  · -- a cycle through `(a, v)` gives a path `v ⪯ x ⪯ a` in `E`, so `v = x = a`
    obtain rfl := hfresh x h₂
    exact hav (hfresh a h₁).symm

/-- A node outside an `IndBundle` has no outgoing path in it. No Rocq counterpart. -/
private theorem IndBundle.eq_of_bundleLe_of_not_mem {G : Bundle S} (hG : IndBundle G)
    {v m : Node S} (hv : v ∉ G.nodes) (h : G.edges ⊢ v ⪯ m) : v = m := by
  rcases bundle_le_incident_to h with h | ⟨hinc, -⟩
  · exact h
  rcases incident_to_union hinc with h | h
  · exact absurd (IndBundle_intra_incident_is_node hG _ h) hv
  · exact absurd (IndBundle_inter_incident_is_node hG _ h) hv

/-- The edges of an `IndBundle` are acyclic: each rule only adds edges into a fresh
node. -/
theorem IndBundle_acyclic {G : Bundle S} (hG : IndBundle G) : ∀ n, ¬ G.edges ⊢ n ≺ n := by
  induction hG with
  | empty =>
    intro n h
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    simp [EdgeRel, Bundle.edges] at hc
  | send0 _ _ _ _ ih => exact ih
  | send hG hin hnin _ _ ih =>
    intro x hx
    exact acyclic_cons_of_fresh (fun _ ↦ hG.eq_of_bundleLe_of_not_mem hnin)
      (fun h ↦ hnin (h ▸ hin)) ih x
      (bundle_lt_incl (fun _ ↦ set_union_cons_l_incl) hx)
  | recv0 hG hin hnin _ _ ih =>
    intro x hx
    exact acyclic_cons_of_fresh (fun _ ↦ hG.eq_of_bundleLe_of_not_mem hnin)
      (fun h ↦ hnin (h ▸ hin)) ih x
      (bundle_lt_incl (fun _ ↦ set_union_cons_r_incl) hx)
  | @recv n n' n'' N L C hG hin hin' hnin _ _ ih =>
    intro x hx
    -- add the two new edges one at a time, both lead to the fresh node `n''`
    have hfresh := fun m ↦ hG.eq_of_bundleLe_of_not_mem (m := m) hnin
    have hne : ∀ {y : Node S}, y ∈ N → y ≠ n'' := fun hy h ↦ hnin (h ▸ hy)
    exact acyclic_cons_of_fresh (eq_of_bundleLe_cons_of_fresh hfresh (hne hin)) (hne hin')
      (acyclic_cons_of_fresh hfresh (hne hin) ih) x
      (bundle_lt_incl (fun _ ↦ set_union_cons_lr_incl) hx)

/-- Soundness of inductive bundles: every `IndBundle` is a bundle (JLAMP Theorem 1). -/
theorem IndBundle_sound {G : Bundle S} (hG : IndBundle G) : IsBundle G where
  intra_sub := IndBundle_is_subIntra hG
  inter_sub := IndBundle_is_subInter hG
  intra_nodes := IndBundle_intra_incident_is_node hG
  inter_nodes := IndBundle_inter_incident_is_node hG
  inter_unique := IndBundle_interstrand hG
  intra_closed := IndBundle_intrastrand hG
  acyclic := IndBundle_acyclic hG

end IndBundleSoundness

/-! ### Lists with the same elements -/

section SameSet

/-- `C` and `D` have the same elements, regardless of order and multiplicity
(Rocq `SameSet`). -/
def SameSet {α : Type*} (C D : List α) : Prop := ∀ n, n ∈ C ↔ n ∈ D

/-- `SameSet` is transitive. -/
theorem SameSet_trans {α : Type*} {C D E : List α} (h₁ : SameSet C D) (h₂ : SameSet D E) :
    SameSet C E :=
  fun n ↦ (h₁ n).trans (h₂ n)

/-- `SameSet` is compatible with `List.cons`. -/
theorem SameSet_cons {α : Type*} (x : α) {C D : List α} (h : SameSet C D) :
    SameSet (x :: C) (x :: D) := by
  intro y; simp [h y]

/-- Removes from `E` the edges leading to `n` (Rocq `remove_edges_to`). -/
def removeEdgesTo (n : Node S) (E : EdgeSet S) : EdgeSet S :=
  E.filter (fun e ↦ e.2 ≠ n)

/-- Membership in `N.erase m` (Rocq `set_remove`) for a duplicate-free list. -/
theorem set_remove_node_iff {n m : Node S} {N : List (Node S)} (hnd : N.Nodup) :
    n ∈ N.erase m ↔ n ∈ N ∧ n ≠ m := by
  rw [hnd.mem_erase_iff, and_comm]

/-- Erasing a member strictly shortens a list. -/
theorem set_remove_length_lt {n : Node S} {N : List (Node S)} (h : n ∈ N) :
    (N.erase n).length < N.length := by
  rw [List.length_erase_of_mem h]
  have := List.length_pos_of_mem h
  omega

/-- If `N'` has the elements of `N.erase n` and `N` is duplicate-free, then `n ∉ N'`. -/
theorem SameSet_remove_not_in {n : Node S} {N N' : List (Node S)} (hnd : N.Nodup)
    (hs : SameSet (N.erase n) N') : n ∉ N' := fun h ↦
  ((set_remove_node_iff hnd).mp ((hs n).mpr h)).2 rfl

/-- Putting back an erased member: `N` has the same elements as `n :: N'`. -/
theorem SameSet_remove_cons_node {n : Node S} {N N' : List (Node S)} (hn : n ∈ N)
    (hnd : N.Nodup) (hs : SameSet (N.erase n) N') : SameSet N (n :: N') := by
  intro m
  rw [List.mem_cons, ← hs m, set_remove_node_iff hnd]
  by_cases hmn : m = n
  · subst hmn; simp [hn]
  · simp [hmn]

/-- Membership in `removeEdgesTo n E`. -/
theorem remove_edges_to_iff {e : Edge S} {n : Node S} {E : EdgeSet S} :
    e ∈ removeEdgesTo n E ↔ e ∈ E ∧ e.2 ≠ n := by
  simp [removeEdgesTo]

/-- Removing the edges to a node that has no incoming edge changes nothing. -/
theorem SameSet_remove_edges_to_no_target {E : EdgeSet S} {m : Node S}
    (hno : ∀ n, (n, m) ∉ E) : SameSet E (removeEdgesTo m E) := by
  rintro ⟨n₁, n₂⟩
  rw [remove_edges_to_iff]
  refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
  rintro rfl; exact hno n₁ h

/-- If `(n, n')` is the only edge of `C` into `n'`, then removing the edges to `n'` and
putting back `(n, n')` changes nothing. -/
theorem SameSet_remove_edges_to_cons_inter {C : EdgeSet S} {n n' : Node S}
    (hin : (n, n') ∈ C) (huniq : ∀ m, (m, n') ∈ C → m = n) :
    SameSet C ((n, n') :: removeEdgesTo n' C) := by
  rintro ⟨m, m'⟩
  rw [List.mem_cons, remove_edges_to_iff]
  constructor
  · intro h
    by_cases hm' : m' = n'
    · subst hm'; exact .inl (by rw [huniq m h])
    · exact .inr ⟨h, hm'⟩
  · rintro (h | ⟨h, -⟩)
    · rwa [h]
    · exact h

/-- The `intra` version of `SameSet_remove_edges_to_cons_inter`: `⟹`-predecessors are
unique, so `(n, n')` is the only edge of `L` into `n'`. -/
theorem SameSet_remove_edges_to_cons_intra {L : EdgeSet S} {n n' : Node S}
    (hin : (n, n') ∈ L) (hsub : ∀ m m', (m, m') ∈ L → m ⟹ m') :
    SameSet L ((n, n') :: removeEdgesTo n' L) :=
  SameSet_remove_edges_to_cons_inter hin fun _ h ↦
    intrastrand_unique (hsub _ _ h) (hsub _ _ hin)

end SameSet

/-! ### Sinks -/

section Sink

/-- A sink is a maximal node of a bundle: no other node of `B` is above it
(Rocq `sink`). -/
def Sink (m : Node S) (B : Bundle S) : Prop :=
  m ∈ B ∧ ∀ n, n ∈ B → n ≠ m → ¬ B.edges ⊢ m ⪯ n

/-- Nonempty bundles contain at least one sink: a minimal element for the reverse of
`⪯`. -/
theorem is_bundle_sink {B : Bundle S} (hB : IsBundle B) (hne : B.nodes ≠ []) :
    ∃ m, Sink m B := by
  obtain ⟨m, hm, hmin⟩ := exists_minimal (R := fun n n' ↦ B.edges ⊢ n' ⪯ n)
    (fun _ _ ↦ bundle_le_rev_antisymm hB.acyclic) (fun _ _ _ ↦ bundle_le_rev_trans _) hne
  exact ⟨m, hm, hmin hm⟩

/-- Sinks and their incoming edges can be removed, obtaining a bundle
(cf. JLAMP Lemma 1). -/
theorem is_bundle_remove_sink {B : Bundle S} {m : Node S} (hB : IsBundle B)
    (hnd : B.nodes.Nodup) (hsink : Sink m B) :
    IsBundle ⟨B.nodes.erase m, removeEdgesTo m B.intra, removeEdgesTo m B.inter⟩ := by
  obtain ⟨hmN, hmax⟩ := hsink
  -- a sink has no outgoing edge: it would lead to a node above it, or to a self-loop
  have hnoout : ∀ n, (m, n) ∉ B.edges := by
    intro n he
    have hnN : n ∈ B := by
      rcases List.mem_union_iff.mp he with he | he
      · exact hB.intra_nodes _ (edge_of_implies_incident_to he).2
      · exact hB.inter_nodes _ (edge_of_implies_incident_to he).2
    by_cases hnm : n = m
    · subst hnm; exact hB.acyclic _ (bundle_lt_one he)
    · exact hmax n hnN hnm (bundle_le_one he)
  have hmem : ∀ n, n ∈ B.nodes.erase m ↔ n ∈ B.nodes ∧ n ≠ m :=
    fun _ ↦ set_remove_node_iff hnd
  -- the endpoints of the remaining edges are remaining nodes
  have hnodes : ∀ E : EdgeSet S, (∀ n, IncidentTo n E → n ∈ B) → (∀ n, (m, n) ∉ E) →
      ∀ n, IncidentTo n (removeEdgesTo m E) → n ∈ B.nodes.erase m := by
    rintro E hE hno n ⟨n', he | he⟩ <;> obtain ⟨he', hne⟩ := remove_edges_to_iff.mp he
    · refine (hmem n).mpr ⟨hE _ ⟨n', .inl he'⟩, ?_⟩
      rintro rfl; exact hno n' he'
    · exact (hmem n).mpr ⟨hE _ ⟨n', .inr he'⟩, hne⟩
  exact {
    intra_sub := fun _ _ he ↦ hB.intra_sub _ _ (remove_edges_to_iff.mp he).1
    inter_sub := fun _ _ he ↦ hB.inter_sub _ _ (remove_edges_to_iff.mp he).1
    intra_nodes := hnodes _ hB.intra_nodes fun n h ↦ hnoout n (List.mem_union_left h _)
    inter_nodes := hnodes _ hB.inter_nodes fun n h ↦ hnoout n (List.mem_union_right _ h)
    inter_unique := by
      intro n₁ hn₁ hneg
      obtain ⟨hn₁, hne⟩ := (hmem n₁).mp hn₁
      obtain ⟨n₂, he, huniq⟩ := hB.inter_unique n₁ hn₁ hneg
      exact ⟨n₂, remove_edges_to_iff.mpr ⟨he, hne⟩,
        fun n₃ he' ↦ huniq n₃ (remove_edges_to_iff.mp he').1⟩
    intra_closed := by
      intro n₁ n₂ hn₁ hintra
      obtain ⟨hn₁, hne⟩ := (hmem n₁).mp hn₁
      exact remove_edges_to_iff.mpr ⟨hB.intra_closed _ _ hn₁ hintra, hne⟩
    acyclic := fun n hlt ↦ hB.acyclic n <| bundle_lt_incl (fun e he ↦ by
      simp only [Bundle.edges, List.mem_union_iff, remove_edges_to_iff] at he ⊢; tauto) hlt }

end Sink

/-! ### Completeness -/

section IndBundleCompleteness

/-- A bundle without nodes has no edges. -/
theorem is_bundle_empty_reverse {L C : EdgeSet S} (hB : IsBundle ⟨[], L, C⟩) :
    SameSet L [] ∧ SameSet C [] := by
  refine ⟨fun ⟨n₁, n₂⟩ ↦ ⟨fun h ↦ ?_, by simp⟩, fun ⟨n₁, n₂⟩ ↦ ⟨fun h ↦ ?_, by simp⟩⟩
  · exact absurd (hB.intra_nodes n₁ ⟨n₂, .inl h⟩) List.not_mem_nil
  · exact absurd (hB.inter_nodes n₁ ⟨n₂, .inl h⟩) List.not_mem_nil

/-- The source `n ≠ m` of an edge into the removed node `m` is still a node after the
removal. -/
theorem source_in_removed {N : List (Node S)} {E : EdgeSet S} {m n : Node S}
    {N' : List (Node S)} (hnd : N.Nodup) (hs : SameSet (N.erase m) N')
    (hnodes : ∀ n, IncidentTo n E → n ∈ N) (he : (n, m) ∈ E) (hne : n ≠ m) : n ∈ N' :=
  (hs n).mp ((set_remove_node_iff hnd).mpr ⟨hnodes n ⟨m, .inl he⟩, hne⟩)

/-- Being a bundle only depends on the set of nodes. -/
theorem is_bundle_nodes_sameset {N N' : List (Node S)} {L C : EdgeSet S}
    (hs : SameSet N N') (hB : IsBundle ⟨N, L, C⟩) : IsBundle ⟨N', L, C⟩ where
  intra_sub := hB.intra_sub
  inter_sub := hB.inter_sub
  intra_nodes n h := (hs n).mp (hB.intra_nodes n h)
  inter_nodes n h := (hs n).mp (hB.inter_nodes n h)
  inter_unique n₁ h := hB.inter_unique n₁ ((hs n₁).mpr h)
  intra_closed n₁ n₂ h := hB.intra_closed n₁ n₂ ((hs n₁).mpr h)
  acyclic := hB.acyclic

/-- The induction of `IndBundle_complete`, on a bound `k` on the number of nodes of a
duplicate-free bundle (the `Haux` assertion of the Rocq proof). Each step removes a
sink `m` and adds it back with the rule matching its sign and index. -/
private theorem IndBundle_complete_aux (k : ℕ) :
    ∀ (N : List (Node S)) (L C : EdgeSet S), N.length ≤ k → N.Nodup →
      IsBundle ⟨N, L, C⟩ →
      ∃ N' L' C', SameSet N N' ∧ SameSet L L' ∧ SameSet C C' ∧ IndBundle ⟨N', L', C'⟩ := by
  induction k with
  | zero =>
    intro N L C hlen _ hB
    obtain rfl : N = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨hL, hC⟩ := is_bundle_empty_reverse hB
    exact ⟨[], [], [], fun _ ↦ .rfl, hL, hC, .empty⟩
  | succ k ih =>
    intro N L C hlen hnd hB
    rcases eq_or_ne N [] with rfl | hne
    · obtain ⟨hL, hC⟩ := is_bundle_empty_reverse hB
      exact ⟨[], [], [], fun _ ↦ .rfl, hL, hC, .empty⟩
    obtain ⟨m, hmN, hmax⟩ := is_bundle_sink hB hne
    obtain ⟨N', L', C', hsN, hsL, hsC, hG⟩ :=
      ih (N.erase m) (removeEdgesTo m L) (removeEdgesTo m C)
        (by have := set_remove_length_lt hmN; dsimp only at this; omega) (hnd.erase m)
        (is_bundle_remove_sink hB hnd ⟨hmN, hmax⟩)
    have hnotin : m ∉ N' := SameSet_remove_not_in hnd hsN
    have hsN_cons : SameSet N (m :: N') := SameSet_remove_cons_node hmN hnd hsN
    have hLno0 : ∀ {s : S}, ∀ p, (p, ⟨s, 0⟩) ∉ L := no_intra_to_zero hB.intra_sub _
    -- the intrastrand predecessor of `⟨s, i + 1⟩` is an old node, with an `intra` edge
    have hpred : ∀ {s : S} {i : ℕ}, m = ⟨s, i + 1⟩ →
        (⟨s, i⟩ : Node S) ⟹ ⟨s, i + 1⟩ ∧ ((⟨s, i⟩, ⟨s, i + 1⟩) ∈ L) ∧
          (⟨s, i⟩ : Node S) ∈ N' := by
      rintro s i rfl
      have hpm : (⟨s, i⟩ : Node S) ⟹ ⟨s, i + 1⟩ := by simp
      have hpmL := hB.intra_closed _ _ hmN hpm
      exact ⟨hpm, hpmL, source_in_removed hnd hsN hB.intra_nodes hpmL (by simp)⟩
    by_cases hpos : IsPositive m
    · -- positive sink: rule `send0` or `send`; no `inter` edge leads to it
      have hCno := no_inter_to_positive hB.inter_sub hpos
      obtain ⟨s, _ | i⟩ := m
      · exact ⟨_, L', C', hsN_cons,
          SameSet_trans (SameSet_remove_edges_to_no_target hLno0) hsL,
          SameSet_trans (SameSet_remove_edges_to_no_target hCno) hsC,
          .send0 hG hnotin hpos rfl⟩
      · obtain ⟨hpm, hpmL, hpN'⟩ := hpred rfl
        exact ⟨_, _, C', hsN_cons,
          SameSet_trans (SameSet_remove_edges_to_cons_intra hpmL hB.intra_sub)
            (SameSet_cons _ hsL),
          SameSet_trans (SameSet_remove_edges_to_no_target hCno) hsC,
          .send hG hpN' hnotin hpos hpm⟩
    · -- negative sink: rule `recv0` or `recv`, with its unique sender `q`
      have hneg := not_isPositive_iff.mp hpos
      obtain ⟨q, hqm, huniq⟩ := hB.inter_unique m hmN hneg
      have hinter := hB.inter_sub _ _ hqm
      have hqN' : q ∈ N' := source_in_removed hnd hsN hB.inter_nodes hqm
        (node_neg_pos_neq (interstrand_sign hinter).1 hneg)
      have hsC' := SameSet_trans (SameSet_remove_edges_to_cons_inter hqm huniq)
        (SameSet_cons _ hsC)
      obtain ⟨s, _ | i⟩ := m
      · exact ⟨_, L', _, hsN_cons,
          SameSet_trans (SameSet_remove_edges_to_no_target hLno0) hsL, hsC',
          .recv0 hG hqN' hnotin hinter rfl⟩
      · obtain ⟨hpm, hpmL, hpN'⟩ := hpred rfl
        exact ⟨_, _, _, hsN_cons,
          SameSet_trans (SameSet_remove_edges_to_cons_intra hpmL hB.intra_sub)
            (SameSet_cons _ hsL), hsC',
          .recv hG hqN' hpN' hnotin hinter hpm⟩

/-- Completeness of inductive bundles: every bundle has the same nodes and edges, as
sets, as some `IndBundle` (JLAMP Theorem 3). -/
theorem IndBundle_complete {N : List (Node S)} {L C : EdgeSet S} (hB : IsBundle ⟨N, L, C⟩) :
    ∃ N' L' C', SameSet N N' ∧ SameSet L L' ∧ SameSet C C' ∧ IndBundle ⟨N', L', C'⟩ := by
  -- first remove duplicate nodes, then apply the auxiliary induction
  have hs0 : SameSet N N.dedup := fun _ ↦ List.mem_dedup.symm
  obtain ⟨N', L', C', hsN, hsL, hsC, hG⟩ :=
    IndBundle_complete_aux _ N.dedup L C le_rfl (List.nodup_dedup N)
      (is_bundle_nodes_sameset hs0 hB)
  exact ⟨N', L', C', SameSet_trans hs0 hsN, hsL, hsC, hG⟩

end IndBundleCompleteness

end StrandsLean
