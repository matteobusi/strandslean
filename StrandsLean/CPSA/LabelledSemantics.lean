/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/LabelledSemantics.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.CPSA.ComputableSemantics

@[expose] public section

/-!
# Type-level labelled CPSA semantics

This module defines the canonical labelled transition system for thread-pool executions.
The LTS lives in `Type`, and receive steps use the indexed occurrence judgment `T ↓[i,j] e`
of `ComputableSemantics.lean`. Thus labels carry the same communication witnesses as
`PoolReachableFromT`, and the two presentations convert into each other computationally.

Labels mention pool thread/index coordinates. The helper functions below turn those
coordinates into bundle nodes once a strand assignment `st` is chosen for thread indices.

## Main definitions

* `NodeRef`, `StepLabel`: pool-relative node names and step labels (Rocq `node_ref`,
  `step_label`).
* `addLabelToBundle`, `bundleOfLabels`: bundle skeletons from labels
  (Rocq `add_label_to_bundle`, `bundle_of_labels`).
* `LabelledStepT P T l T'`, notation `P ⊩ᵀ T -[l]→ T'`: one labelled step
  (Rocq `labelled_stepT`; JLAMP Section 7.2).
* `LabelledReachableFromT P T ls T'`, notation `P ⊩ᵀ T -[ls]→* T'`: labelled executions
  (Rocq `labelled_reachable_fromT`).
* `labelledReachableTErases`, `reachableTFromHasLabelsT`: the two conversions between
  labelled executions and `PoolReachableFromT`.

## Main statements

* `labelled_destination_thread_bound`: labels name threads of the final pool.
* `map_label_dst_reachable_ext`: label destinations only depend on the strands of the
  final pool's threads.
* `bundle_has_labelled_executionT`: bundle completeness, through the labelled LTS.

## Implementation notes

* Rocq's `Module CPSA_Labelled_Semantics` is dropped; the declarations live in
  `StrandsLean.CPSA`.
* Rocq transparent proofs (`Defined`) of `Type`-valued statements are `def`s with
  `lowerCamelCase` names (e.g. `labelled_reachableT_snoc ↦ labelledReachableTSnoc`).
* Rocq `inhabited` is `Nonempty`; `{ls & …}` is a dependent pair `(ls : _) × …`.

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Section 7.2.
* Rocq: `CPSA/LabelledSemantics.v`.
-/

namespace StrandsLean.CPSA

open Node Bundle

/-! ### Labels -/

/-- A node name relative to the operational thread pool: `refThread` selects the thread and
`refIndex` the event within that thread (Rocq `node_ref`). This is independent of bundle
strand names; the conversion to bundle nodes chooses a strand assignment `st : ℕ → Strand`. -/
structure NodeRef where
  /-- The thread (Rocq `ref_thread`). -/
  refThread : ℕ
  /-- The position in the thread (Rocq `ref_index`). -/
  refIndex : ℕ
  deriving DecidableEq, Repr

/-- A step label records the node created by a transition (Rocq `step_label`). Receive
labels carry the communication edge needed to reconstruct bundle interstrand edges. -/
structure StepLabel where
  /-- The newly executed event (Rocq `dst`). -/
  dst : NodeRef
  /-- The signed event at `dst` (Rocq `ev`). -/
  ev : SignedTerm Mesg
  /-- `none` for sends; for receives, the positive node justifying the receive
  (Rocq `src`). -/
  src : Option NodeRef

/-- Interpret a pool-relative node reference as a bundle node (Rocq `node_of_ref`). -/
def nodeOfRef (st : ℕ → Strand) (r : NodeRef) : Node Strand := ⟨st r.refThread, r.refIndex⟩

/-- The bundle node created by a label (Rocq `label_dst`). -/
def labelDst (st : ℕ → Strand) (l : StepLabel) : Node Strand := nodeOfRef st l.dst

/-- The bundle node justifying a receive label, if any (Rocq `label_src`). -/
def labelSrc (st : ℕ → Strand) (l : StepLabel) : Option (Node Strand) := l.src.map (nodeOfRef st)

/-- The empty bundle (Rocq `empty_bundle`). -/
def emptyBundle : Bundle Strand := ⟨[], [], []⟩

/-- Add the node and edges described by one label to a bundle skeleton
(Rocq `add_label_to_bundle`). The destination node is always added; if its index is not
zero, an intrastrand edge from the previous event on the same thread is added; if `src` is
present, the corresponding interstrand edge is added. This is just a syntactic skeleton
builder: soundness goes through `ComputableSemantics.lean`. -/
def addLabelToBundle (st : ℕ → Strand) (B : Bundle Strand) (l : StepLabel) : Bundle Strand :=
  let n := labelDst st l
  let pred : Option (Node Strand) :=
    match l.dst.refIndex with
    | 0 => none
    | j + 1 => some ⟨st l.dst.refThread, j⟩
  { nodes := n :: B.nodes
    intra :=
      match pred with
      | none => B.intra
      | some p => (p, n) :: B.intra
    inter :=
      match labelSrc st l with
      | none => B.inter
      | some p => (p, n) :: B.inter }

/-- The bundle skeleton of a list of labels (Rocq `bundle_of_labels`). -/
def bundleOfLabels (st : ℕ → Strand) (ls : List StepLabel) : Bundle Strand :=
  ls.foldl (addLabelToBundle st) emptyBundle

/-! ### Labelled steps and executions -/

/-- One labelled operational step, written `P ⊩ᵀ T -[l]→ T'` (Rocq `labelled_stepT`). The
four constructors mirror those of `PoolReachableFromT`; the send rules have no source, and
the receive rules use the indexed occurrence `T ↓[i,j] ⊕ m`, so the label records exactly
the positive node used by the computable semantics. -/
inductive LabelledStepT (P : Protocol) : ThreadPool → StepLabel → ThreadPool → Type
  /-- Spawn a new sending thread (Rocq `TLSpawnSend`). -/
  | spawnSend (T : ThreadPool) (m : Mesg) :
      P ▷ [⊕ m] →
      LabelledStepT P T ⟨⟨T.length, 0⟩, ⊕ m, none⟩ (T ⋈ [⊕ m])
  /-- Extend an existing thread with a send (Rocq `TLExtendSend`). -/
  | extendSend (tr : Thread) (T₁ T₂ : ThreadPool) (m : Mesg) :
      P ▷ tr ++ [⊕ m] →
      LabelledStepT P (T₁ ⋈ tr ⋈ T₂) ⟨⟨T₁.length, tr.length⟩, ⊕ m, none⟩
        (T₁ ⋈ (tr ++ [⊕ m]) ⋈ T₂)
  /-- Spawn a new receiving thread (Rocq `TLSpawnRecv`). -/
  | spawnRecv (T : ThreadPool) (i j : ℕ) (m : Mesg) :
      T ↓[i,j] ⊕ m → P ▷ [⊖ m] →
      LabelledStepT P T ⟨⟨T.length, 0⟩, ⊖ m, some ⟨i, j⟩⟩ (T ⋈ [⊖ m])
  /-- Extend an existing thread with a receive (Rocq `TLExtendRecv`). -/
  | extendRecv (tr : Thread) (T₁ T₂ : ThreadPool) (i j : ℕ) (m : Mesg) :
      T₁ ⋈ tr ⋈ T₂ ↓[i,j] ⊕ m → P ▷ tr ++ [⊖ m] →
      LabelledStepT P (T₁ ⋈ tr ⋈ T₂) ⟨⟨T₁.length, tr.length⟩, ⊖ m, some ⟨i, j⟩⟩
        (T₁ ⋈ (tr ++ [⊖ m]) ⋈ T₂)

@[inherit_doc] scoped notation:50 P " ⊩ᵀ " T:51 " -[" l "]→ " T':51 => LabelledStepT P T l T'

/-- Reflexive transitive closure of labelled steps, written `P ⊩ᵀ T -[ls]→* T'`, with the
labels stored in execution order (Rocq `labelled_reachable_fromT`). The list `ls` is the
audit trail of the pool execution from the initial pool to the final one. -/
inductive LabelledReachableFromT (P : Protocol) : ThreadPool → List StepLabel → ThreadPool → Type
  /-- Rocq `TLReachDone`. -/
  | done (T : ThreadPool) : LabelledReachableFromT P T [] T
  /-- Rocq `TLReachStep`. -/
  | step (T₀ T₁ T₂ : ThreadPool) (l : StepLabel) (ls : List StepLabel) :
      LabelledStepT P T₀ l T₁ → LabelledReachableFromT P T₁ ls T₂ →
      LabelledReachableFromT P T₀ (l :: ls) T₂

@[inherit_doc] scoped notation:50 P " ⊩ᵀ " T:51 " -[" ls "]→* " T':51 =>
  LabelledReachableFromT P T ls T'

/-- Append one labelled step to the end of a labelled execution
(Rocq `labelled_reachableT_snoc`). -/
def labelledReachableTSnoc {P : Protocol} {T₀ T₁ T₂ : ThreadPool} {ls : List StepLabel}
    {l : StepLabel} : (P ⊩ᵀ T₀ -[ls]→* T₁) → (P ⊩ᵀ T₁ -[l]→ T₂) → P ⊩ᵀ T₀ -[ls ++ [l]]→* T₂
  | .done _, hs => .step _ _ _ _ _ hs (.done _)
  | .step _ _ _ _ _ hs' htail, hs => .step _ _ _ _ _ hs' (labelledReachableTSnoc htail hs)

/-- A labelled step does not shrink the pool (Rocq `labelled_step_length_monotone`). -/
theorem labelled_step_length_monotone {P : Protocol} {T T' : ThreadPool} {l : StepLabel}
    (h : P ⊩ᵀ T -[l]→ T') : T.length ≤ T'.length := by
  cases h <;> simp

/-- A labelled execution does not shrink the pool
(Rocq `labelled_reachable_length_monotone`). -/
theorem labelled_reachable_length_monotone {P : Protocol} {T T' : ThreadPool}
    {ls : List StepLabel} (h : P ⊩ᵀ T -[ls]→* T') : T.length ≤ T'.length := by
  induction h with
  | done => exact le_rfl
  | step _ _ _ _ _ hs _ ih => exact (labelled_step_length_monotone hs).trans ih

/-- Every label of an execution names a thread of the final pool
(Rocq `labelled_destination_thread_bound`). -/
theorem labelled_destination_thread_bound {P : Protocol} {T₀ T : ThreadPool}
    {ls : List StepLabel} (h : P ⊩ᵀ T₀ -[ls]→* T) :
    ∀ l ∈ ls, l.dst.refThread < T.length := by
  induction h with
  | done => simp
  | step _ _ _ _ _ hs htail ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · have := labelled_reachable_length_monotone htail
      cases hs <;> simp at this ⊢ <;> omega
    · exact ih q hq

/-- Label destinations only depend on the strands assigned to the labels' threads
(Rocq `map_label_dst_ext`). -/
theorem map_label_dst_ext {st st' : ℕ → Strand} {ls : List StepLabel}
    (h : ∀ l ∈ ls, st l.dst.refThread = st' l.dst.refThread) :
    ls.map (labelDst st) = ls.map (labelDst st') :=
  List.map_congr_left fun l hl ↦ by simp [labelDst, nodeOfRef, h l hl]

/-- Label destinations of an execution only depend on the strands of the final pool's
threads (Rocq `map_label_dst_reachable_ext`). -/
theorem map_label_dst_reachable_ext {P : Protocol} {T₀ T : ThreadPool} {ls : List StepLabel}
    {st st' : ℕ → Strand} (h : P ⊩ᵀ T₀ -[ls]→* T) (hagree : ∀ i < T.length, st i = st' i) :
    ls.map (labelDst st) = ls.map (labelDst st') :=
  map_label_dst_ext fun l hl ↦ hagree _ (labelled_destination_thread_bound h l hl)

/-! ### Conversions -/

/-- Forget one label and recover the one-step `Type`-level pool reachability derivation
(Rocq `labelled_stepT_erases`). -/
def labelledStepTErases {P : Protocol} {T T' : ThreadPool} {l : StepLabel} :
    (P ⊩ᵀ T -[l]→ T') → PoolReachableFromT P T T'
  | .spawnSend T m hp => .spawnSend T m .base hp
  | .extendSend tr T₁ T₂ m hp => .extendSend tr T₁ T₂ m .base hp
  | .spawnRecv T i j m hocc hp => .spawnRecv T i j m .base hocc hp
  | .extendRecv tr T₁ T₂ i j m hocc hp => .extendRecv tr T₁ T₂ i j m .base hocc hp

/-- Forget all labels from a labelled execution (Rocq `labelled_reachableT_erases`). -/
def labelledReachableTErases {P : Protocol} {T₀ T : ThreadPool} {ls : List StepLabel} :
    (P ⊩ᵀ T₀ -[ls]→* T) → PoolReachableFromT P T₀ T
  | .done _ => .base
  | .step _ _ _ _ _ hs htail =>
    poolReachableFromTTrans (labelledStepTErases hs) (labelledReachableTErases htail)

/-- Convert a `Type`-level pool reachability derivation into a labelled execution
(Rocq `reachableT_from_has_labelsT`). This is the computational reverse of
`labelledReachableTErases`: each pool constructor determines the next label, and in the
receive cases the `i,j` witness becomes the `src` field of the label. -/
def reachableTFromHasLabelsT {P : Protocol} {T₀ : ThreadPool} :
    {T : ThreadPool} → PoolReachableFromT P T₀ T → (ls : List StepLabel) × (P ⊩ᵀ T₀ -[ls]→* T)
  | _, .base => ⟨[], .done _⟩
  | _, .spawnSend T m d hp =>
    let r := reachableTFromHasLabelsT d
    ⟨_, labelledReachableTSnoc r.2 (.spawnSend T m hp)⟩
  | _, .extendSend tr T₁ T₂ m d hp =>
    let r := reachableTFromHasLabelsT d
    ⟨_, labelledReachableTSnoc r.2 (.extendSend tr T₁ T₂ m hp)⟩
  | _, .spawnRecv T i j m d hocc hp =>
    let r := reachableTFromHasLabelsT d
    ⟨_, labelledReachableTSnoc r.2 (.spawnRecv T i j m hocc hp)⟩
  | _, .extendRecv tr T₁ T₂ i j m d hocc hp =>
    let r := reachableTFromHasLabelsT d
    ⟨_, labelledReachableTSnoc r.2 (.extendRecv tr T₁ T₂ i j m hocc hp)⟩

/-- Labelled execution of a reachable pool (Rocq `reachable_poolT_has_labelsT`). -/
def reachablePoolTHasLabelsT {P : Protocol} {T : ThreadPool} (d : ReachablePoolT P T) :
    (ls : List StepLabel) × (P ⊩ᵀ [] -[ls]→* T) :=
  reachableTFromHasLabelsT d

/-- Bundle completeness, transported through the `Type`-level LTS
(Rocq `bundle_has_labelled_executionT`). The statement is propositional because the
bundle hypotheses live in `Prop`; the conversion from `ReachablePoolT` to labelled
executions is computational. -/
theorem bundle_has_labelled_executionT {G : Bundle Strand} {P : Protocol} (hG : IndBundle G)
    (hP : OfProtocol G P) (htau : TauNonOriginating G) :
    ∃ T fullTrace poolStrand,
      Nonempty ((ls : List StepLabel) × (P ⊩ᵀ [] -[ls]→* T)) ∧
        ExtendsPoolTrace T fullTrace ∧ RepresentsPool G T fullTrace poolStrand := by
  obtain ⟨T, f, ps, ⟨d⟩, he, hr⟩ := reachable_poolT_inhabited_of_bundle hG hP htau
  exact ⟨T, f, ps, ⟨reachablePoolTHasLabelsT d⟩, he, hr⟩

end StrandsLean.CPSA
