/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/EnumerationSemantics.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.Enumerate
public import StrandsLean.Common.BundleSizeInduction
public import StrandsLean.CPSA.LabelledSemantics
public import StrandsLean.CPSA.Instances.DefaultInstances

@[expose] public section

/-!
# Compatible enumerations are realized by labelled executions

The scheduling conjecture of the paper: every enumeration of the nodes of a well-formed
protocol bundle that lists causally smaller nodes first (a *compatible enumeration*) is
realized by a labelled execution of the protocol that creates the nodes in that order.

## Main definitions

* `CausalLt B n n'`: the causal order of a bundle, `B.edges ⊢ n ≺ n'` (Rocq `causal_lt`).
* `CompatibleBundleEnumeration B f`: `f` is a compatible enumeration of the nodes of `B`
  (Rocq `compatible_bundle_enumeration`).
* `removeSinkNode m B`: the bundle `B` without the sink `m` (Rocq `remove_sink_node`).
* `EnumerationHasExecution B P f`: some labelled execution of `P` creates the nodes of `B`
  in the order `f` (Rocq `enumeration_has_execution`).

## Main statements

* `compatible_bundle_enumeration_nodup`: the nodes of a compatibly enumerated bundle are
  duplicate-free.
* `compatible_last_is_sink`: the last enumerated node is a sink.
* `compatible_remove_last`: removing the last node keeps the enumeration compatible.
* `compatible_enumeration_has_labelled_execution_tau`: the main theorem, under the
  `τ`-non-origination hypothesis.
* `compatible_enumeration_has_labelled_execution`: the paper-level corollary, for
  well-formed protocols.

## Implementation notes

* Rocq's `Module CPSA_Enumeration_Semantics` is dropped; the declarations live in the
  namespace `StrandsLean.CPSA`. The module `BundleSinkInduction` (a functor application
  of `BundleSizeInduction`) becomes the plain declarations `removeNode`,
  `bundle_sink_induction` of the `StrandsLean` namespace.
* Enumerations are functions `ℕ → Node Strand`, as in Rocq; `Enumerate.CompatEnum` and
  `Enumerate.Enumerates` are used unchanged.
* `remove_sink_node` is an `abbrev` of `removeNode`, so that the reduced bundle unfolds
  to the same structure literal as in Rocq.
* Rocq `inhabited` is `Nonempty`. Labelled executions are `Type`-valued, so
  `EnumerationHasExecution` quantifies over them only through `Nonempty`, and the proof
  extracts them when proving a `Prop` goal.
* `remove_sink_node_length` is stated as `(removeSinkNode m B).nodes.length + 1 =
  B.nodes.length` (Rocq `S (length …) = length …`).
* The Rocq hypothesis names `Hsink`, `Hm`, ... become `hsink`, `hm`, ...

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Section 7.
* Rocq: `CPSA/EnumerationSemantics.v`.
-/

namespace StrandsLean.CPSA

open Node Bundle

/-! ### Causal order and compatible enumerations -/

/-- The causal order of a bundle: `n` precedes `n'` in the transitive closure of the edges
of `B`, `B.edges ⊢ n ≺ n'` (Rocq `causal_lt`). -/
def CausalLt (B : Bundle Strand) (n n' : Node Strand) : Prop :=
  B.edges ⊢ n ≺ n'

/-- `f` is a compatible enumeration of the nodes of `B`: it enumerates the nodes of `B` and
lists causally smaller nodes first (Rocq `compatible_bundle_enumeration`). -/
def CompatibleBundleEnumeration (B : Bundle Strand) (f : ℕ → Node Strand) : Prop :=
  Enumerate.CompatEnum (CausalLt B) f B.nodes

/-- The bundle `B` without the sink `m` and its incoming edges; it is the `removeNode` of the
size induction, used under the name of `BundleSinkInduction` (Rocq `remove_sink_node`). -/
abbrev removeSinkNode (m : Node Strand) (B : Bundle Strand) : Bundle Strand :=
  removeNode m B

/-! ### Basic properties of compatible enumerations -/

/-- The nodes of a compatibly enumerated bundle are duplicate-free
(Rocq `compatible_bundle_enumeration_nodup`). -/
theorem compatible_bundle_enumeration_nodup {B : Bundle Strand} {f : ℕ → Node Strand}
    (h : CompatibleBundleEnumeration B f) : B.nodes.Nodup := by
  obtain ⟨hcompat, henum⟩ := h
  exact Enumerate.compat_enum_nodups ⟨hcompat, henum⟩

/-- The last enumerated node (position `k` of a bundle with `k + 1` nodes) belongs to `B`
(Rocq `compatible_last_in`). -/
theorem compatible_last_in {B : Bundle Strand} {f : ℕ → Node Strand} {k : ℕ}
    (h : CompatibleBundleEnumeration B f) (hlen : B.nodes.length = k + 1) :
    f k ∈ B.nodes := by
  obtain ⟨_, henum⟩ := h
  exact Enumerate.enumerates_in henum (by omega)

/-- The last enumerated node of a compatible enumeration is a sink
(Rocq `compatible_last_is_sink`). -/
theorem compatible_last_is_sink {B : Bundle Strand} {f : ℕ → Node Strand} {k : ℕ}
    (_hB : IsBundle B) (h : CompatibleBundleEnumeration B f) (hlen : B.nodes.length = k + 1) :
    Sink (f k) B := by
  obtain ⟨hcompat, henum⟩ := h
  refine ⟨Enumerate.enumerates_in henum (by omega), fun n hn hneq hle => ?_⟩
  rcases bundle_le_then_lt hle with heq | hlt
  · exact hneq heq.symm
  · obtain ⟨j, hj, hfj⟩ := Enumerate.enumerates_exists_index henum hn
    subst hfj
    -- the compatibility of `f` puts `k` before `j`, which contradicts `j ≤ k`
    have := hcompat k j (by omega) hj hlt
    omega

/-- Removing a sink from a compatible bundle gives a bundle
(Rocq `remove_sink_node_is_bundle`). -/
theorem remove_sink_node_is_bundle {B : Bundle Strand} {f : ℕ → Node Strand} {m : Node Strand}
    (hB : IsBundle B) (h : CompatibleBundleEnumeration B f) (hsink : Sink m B) :
    IsBundle (removeSinkNode m B) :=
  remove_sink_bundle hB (compatible_bundle_enumeration_nodup h) hsink

/-- Removing a node of a bundle decreases the number of nodes by one
(Rocq `remove_sink_node_length`). -/
theorem remove_sink_node_length {B : Bundle Strand} {f : ℕ → Node Strand} {m : Node Strand}
    (_h : CompatibleBundleEnumeration B f) (hm : m ∈ B.nodes) :
    (removeSinkNode m B).nodes.length + 1 = B.nodes.length := by
  show (B.nodes.erase m).length + 1 = B.nodes.length
  rw [List.length_erase_of_mem hm]
  have := List.length_pos_of_mem hm
  omega

/-- Causal order of the reduced bundle is included in the causal order of `B`
(Rocq `removed_causal_lt_incl`). -/
theorem removed_causal_lt_incl {B : Bundle Strand} {m : Node Strand} {n n' : Node Strand}
    (h : CausalLt (removeSinkNode m B) n n') : CausalLt B n n' := by
  refine bundle_lt_incl (fun e he => ?_) h
  rcases List.mem_union_iff.mp he with he | he
  · exact List.mem_union_iff.mpr (Or.inl (remove_edges_to_iff.mp he).1)
  · exact List.mem_union_iff.mpr (Or.inr (remove_edges_to_iff.mp he).1)

/-- Omitting the last position of a compatible enumeration gives a compatible enumeration of
the reduced bundle (Rocq `compatible_remove_last`). -/
theorem compatible_remove_last {B : Bundle Strand} {f : ℕ → Node Strand} {k : ℕ}
    (hcompat : CompatibleBundleEnumeration B f) (hlen : B.nodes.length = k + 1) :
    CompatibleBundleEnumeration (removeSinkNode (f k) B) (Enumerate.omitAt f k) := by
  have hnodup : B.nodes.Nodup := compatible_bundle_enumeration_nodup hcompat
  have hk : k < B.nodes.length := by omega
  obtain ⟨horder, henum⟩ := Enumerate.compat_enum_omit hcompat hk
  rw [Enumerate.list_remove_eq_set_remove _ hnodup] at horder henum
  exact ⟨fun i j hi hj hR => horder i j hi hj (removed_causal_lt_incl hR), henum⟩

/-! ### Labels and enumerations -/

/-- Extending a labelled execution whose labels enumerate `omitAt f k` with the node `f k`
gives labels that enumerate `f` (Rocq `map_labels_snoc_enum`). -/
theorem map_labels_snoc_enum {st : ℕ → Strand} {ls : List StepLabel} {l : StepLabel}
    {f : ℕ → Node Strand} {k : ℕ}
    (hmap : ls.map (labelDst st) = Enumerate.listOfEnum (Enumerate.omitAt f k) k)
    (hlast : labelDst st l = f k) :
    (ls ++ [l]).map (labelDst st) = Enumerate.listOfEnum f (k + 1) := by
  rw [List.map_append, hmap, List.map_singleton, hlast, Enumerate.list_of_enum_successor,
    Enumerate.list_of_enum_omit_last]

/-- The bundle `B` is realized by a labelled execution of `P` that creates its nodes in the
order `f`. The labelled execution is wrapped in `Nonempty`, since labelled executions live in
`Type` (Rocq `enumeration_has_execution`). -/
def EnumerationHasExecution (B : Bundle Strand) (P : Protocol) (f : ℕ → Node Strand) : Prop :=
  ∃ (T : ThreadPool) (fullTrace : ℕ → Thread) (poolStrand : ℕ → Strand) (ls : List StepLabel),
    Nonempty (P ⊩ᵀ [] -[ls]→* T) ∧ ExtendsPoolTrace T fullTrace ∧
      RepresentsPool B T fullTrace poolStrand ∧
      ls.map (labelDst poolStrand) = Enumerate.listOfEnum f B.nodes.length

/-- Appending one labelled step, creating the node `f k`, to an execution of the first `k`
nodes gives an execution of all `k + 1` nodes (Rocq `enumeration_execution_snoc`). -/
theorem enumeration_execution_snoc {B : Bundle Strand} {P : Protocol} {f : ℕ → Node Strand}
    {k : ℕ} {T T' : ThreadPool} {fullTrace : ℕ → Thread} {poolStrand : ℕ → Strand}
    {ls : List StepLabel} {l : StepLabel}
    (hlen : B.nodes.length = k + 1) (hreach : P ⊩ᵀ [] -[ls]→* T) (hstep : P ⊩ᵀ T -[l]→ T')
    (hext : ExtendsPoolTrace T' fullTrace) (hrepr : RepresentsPool B T' fullTrace poolStrand)
    (hmap : ls.map (labelDst poolStrand) = Enumerate.listOfEnum (Enumerate.omitAt f k) k)
    (hlast : labelDst poolStrand l = f k) : EnumerationHasExecution B P f :=
  ⟨T', fullTrace, poolStrand, ls ++ [l], ⟨labelledReachableTSnoc hreach hstep⟩, hext, hrepr,
    by rw [hlen]; exact map_labels_snoc_enum hmap hlast⟩

/-! ### Removing a node from a bundle with duplicate-free nodes -/

/-- Removing a node of a compatible bundle keeps the node set, up to the removed node
(Rocq `same_nodes_after_remove`). -/
theorem same_nodes_after_remove {B : Bundle Strand} {f : ℕ → Node Strand} {m : Node Strand}
    (h : CompatibleBundleEnumeration B f) (hm : m ∈ B.nodes) :
    SameSet B.nodes (m :: (removeSinkNode m B).nodes) :=
  SameSet_remove_cons_node hm (compatible_bundle_enumeration_nodup h) (fun _ ↦ Iff.rfl)

/-- The removed node does not occur in the reduced bundle (Rocq `removed_node_fresh`). -/
theorem removed_node_fresh {B : Bundle Strand} {f : ℕ → Node Strand} {m : Node Strand}
    (h : CompatibleBundleEnumeration B f) : m ∉ (removeSinkNode m B).nodes := fun hin =>
  ((set_remove_node_iff (compatible_bundle_enumeration_nodup h)).mp hin).2 rfl

/-- A pool representing a bundle with an added node represents the original bundle
(Rocq `represented_added_node_to_original`). -/
theorem represented_added_node_to_original {B B0 : Bundle Strand} {m : Node Strand}
    {T : ThreadPool} {fullTrace : ℕ → Thread} {poolStrand : ℕ → Strand}
    (hsame : SameSet B.nodes (m :: B0.nodes))
    (hrepr : RepresentsPool ⟨m :: B0.nodes, B0.intra, B0.inter⟩ T fullTrace poolStrand) :
    RepresentsPool B T fullTrace poolStrand :=
  represents_pool_change_nodes (fun q ↦ (hsame q).symm) hrepr

/-! ### Main theorem -/

/-- A bundle without nodes is realized by the empty execution (the local `Hempty` of the Rocq
proof of `compatible_enumeration_has_labelled_execution_tau`). -/
theorem enumeration_has_execution_of_nodes_nil {B : Bundle Strand} {P : Protocol}
    {f : ℕ → Node Strand} (hnodes : B.nodes = []) : EnumerationHasExecution B P f := by
  refine ⟨[], fun _ ↦ [], fun _ ↦ (0, []), [], ⟨.done []⟩, ?_, ?_, ?_⟩
  · intro i th h
    simp at h
  · intro n
    simp [Bundle.mem_def, hnodes]
  · simp [hnodes, Enumerate.list_of_enum_zero]

/-- Every compatible enumeration of a bundle with a `τ`-non-originating hypothesis is realized
by a labelled execution (Rocq `compatible_enumeration_has_labelled_execution_tau`). -/
theorem compatible_enumeration_has_labelled_execution_tau {B : Bundle Strand} {P : Protocol}
    {f : ℕ → Node Strand} (hB : IsBundle B) (hP : OfProtocol B P)
    (htau : TauNonOriginating B) (hcompat : CompatibleBundleEnumeration B f) :
    EnumerationHasExecution B P f := by
  have haux : ∀ (B : Bundle Strand), B.nodes.Nodup → IsBundle B →
      ∀ (P : Protocol) (f : ℕ → Node Strand), OfProtocol B P → TauNonOriginating B →
        CompatibleBundleEnumeration B f → EnumerationHasExecution B P f := by
    intro B
    refine bundle_sink_induction
      (fun B ↦ ∀ (P : Protocol) (f : ℕ → Node Strand), OfProtocol B P → TauNonOriginating B →
        CompatibleBundleEnumeration B f → EnumerationHasExecution B P f) ?_ B
    intro B hnodup hbundle IH P f hProto htau hcompat
    by_cases hnil : B.nodes = []
    · exact enumeration_has_execution_of_nodes_nil hnil
    obtain ⟨k, hk⟩ : ∃ k, B.nodes.length = k + 1 :=
      ⟨B.nodes.length - 1, by have := List.length_pos_of_ne_nil hnil; omega⟩
    -- the last enumerated node is a sink; removing it gives a smaller compatible bundle
    have hsinkfk : Sink (f k) B := compatible_last_is_sink hbundle hcompat hk
    have hbundle0 : IsBundle (removeSinkNode (f k) B) :=
      remove_sink_node_is_bundle hbundle hcompat hsinkfk
    have hcompat0 := compatible_remove_last hcompat hk
    have hlen0 : (removeSinkNode (f k) B).nodes.length = k := by
      have := remove_sink_node_length hcompat hsinkfk.1
      omega
    obtain ⟨m, hmdef⟩ : ∃ m, f k = m := ⟨_, rfl⟩
    generalize hmdef : f k = m at hsinkfk hbundle0 hcompat0 hlen0
    have hm : m ∈ B.nodes := hsinkfk.1
    have hproto0 : OfProtocol (removeSinkNode m B) P := fun q hq ↦
      hProto q ((set_remove_node_iff hnodup).mp hq).1
    have htau0 : TauNonOriginating (removeSinkNode m B) := fun q hq ↦
      htau q ((set_remove_node_iff hnodup).mp hq).1
    obtain ⟨T, fullTrace, poolStrand, ls, ⟨hlabel⟩, hext, hrepr, hmap⟩ :=
      IH m hsinkfk P (Enumerate.omitAt f k) hproto0 htau0 hcompat0
    rw [hlen0] at hmap
    have hsame : SameSet B.nodes (m :: (removeSinkNode m B).nodes) :=
      same_nodes_after_remove hcompat hm
    have hfresh : m ∉ (removeSinkNode m B).nodes := removed_node_fresh hcompat
    have hbounds : m.index < (tr m.strand).length :=
      bundle_node_in_bounds_without_tau_origin hbundle htau hm
    -- the shape of the node `m`: its strand, index and sign of its term
    obtain ⟨s, i⟩ := m
    cases hterm : Node.term (⟨s, i⟩ : Node Strand) with
    | plus msg =>
      cases i with
      | zero =>
        -- a send starting a new thread
        have htrace : traceAtNode (⟨s, 0⟩ : Node Strand) = [⊕ msg] :=
          traceAtNode_zero rfl hbounds hterm
        have hprefix : P ▷ [⊕ msg] := by
          have := hProto ⟨s, 0⟩ hm
          rwa [htrace] at this
        have hfull : tr s = [⊕ msg] ++ (tr s).drop 1 := by
          have h1 : (tr s).take 1 = [⊕ msg] := htrace
          rw [← h1]
          exact (List.take_append_drop 1 (tr s)).symm
        have hstep : P ⊩ᵀ T -[⟨⟨T.length, 0⟩, ⊕ msg, none⟩]→ (T ⋈ [⊕ msg]) :=
          LabelledStepT.spawnSend T msg hprefix
        have hext' := extends_pool_trace_spawn_any hext hfull
        have hrepr' := represented_added_node_to_original hsame
          (represents_pool_spawn_any hrepr hfresh rfl rfl hfull rfl)
        refine enumeration_execution_snoc hk hlabel hstep hext' hrepr' ?_ ?_
        · rw [← hmap]
          exact map_label_dst_reachable_ext hlabel (fun j hj ↦ by simp [Nat.ne_of_lt hj])
        · rw [hmdef]
          simp [labelDst, nodeOfRef]
      | succ i =>
        -- a send extending an existing thread
        have hpredEdge : (⟨s, i⟩ : Node Strand) ⟹ ⟨s, i + 1⟩ :=
          intrastrand_iff.mpr ⟨rfl, rfl⟩
        have hpredB : (⟨s, i⟩ : Node Strand) ∈ B.nodes :=
          hbundle.intra_nodes _ ⟨⟨s, i + 1⟩, Or.inl (hbundle.intra_closed _ _ hm hpredEdge)⟩
        have hpredNeq : (⟨s, i⟩ : Node Strand) ≠ ⟨s, i + 1⟩ := fun h ↦ by
          have := congrArg Node.index h
          simp at this
        have hpredB0 : (⟨s, i⟩ : Node Strand) ∈ (removeSinkNode ⟨s, i + 1⟩ B).nodes :=
          (set_remove_node_iff hnodup).mpr ⟨hpredB, hpredNeq⟩
        obtain ⟨thread_i, th, suffix, hnth, hstrandPred, htr, hfull', hlt⟩ :=
          (hrepr _).mp hpredB0
        have hstrandM : (⟨s, i + 1⟩ : Node Strand).strand = poolStrand thread_i := hstrandPred
        have hthreadLen : th.length = (⟨s, i + 1⟩ : Node Strand).index :=
          represented_thread_stops_before_fresh_successor hrepr hfresh hpredEdge hnth
            hstrandPred htr hfull' hlt
        have htrace : traceAtNode (⟨s, i + 1⟩ : Node Strand) = th ++ [⊕ msg] :=
          traceAtNode_from_represented_successor hpredEdge hnth hstrandPred hstrandM htr
            hfull' hthreadLen hbounds hterm
        have hfullNew : ∃ suffix', fullTrace thread_i = (th ++ [⊕ msg]) ++ suffix' :=
          full_trace_from_represented_successor hpredEdge hnth hstrandPred hstrandM htr
            hfull' hthreadLen hbounds hterm
        have hprefix : P ▷ th ++ [⊕ msg] := by
          have := hProto ⟨s, i + 1⟩ hm
          rwa [htrace] at this
        obtain ⟨T1, T2, hT, hT1⟩ := nth_error_split hnth
        subst hT1
        subst hT
        have hextNew : ExtendsPoolTrace (T1 ⋈ (th ++ [⊕ msg]) ⋈ T2) fullTrace :=
          extends_pool_trace_extend_any hext hfullNew
        have hstep : P ⊩ᵀ (T1 ⋈ th ⋈ T2)
            -[⟨⟨T1.length, th.length⟩, ⊕ msg, none⟩]→ (T1 ⋈ (th ++ [⊕ msg]) ⋈ T2) :=
          LabelledStepT.extendSend th T1 T2 msg hprefix
        refine enumeration_execution_snoc (poolStrand := poolStrand) hk hlabel hstep hextNew
          ?_ ?_ ?_
        · exact represented_added_node_to_original hsame
            (represents_pool_extend_any hrepr hextNew hfresh hstrandM htr hthreadLen.symm)
        · exact hmap
        · rw [hmdef]
          show (⟨poolStrand T1.length, th.length⟩ : Node Strand) = ⟨s, i + 1⟩
          rw [← hstrandM, hthreadLen]
    | minus msg =>
      have hneg : IsNegative (⟨s, i⟩ : Node Strand) := by simp [IsNegative, hterm]
      -- the receive is justified by a unique positive node `src`
      obtain ⟨src, hsrcEdge, -⟩ := hbundle.inter_unique ⟨s, i⟩ hm hneg
      have hsrcB : src ∈ B.nodes :=
        hbundle.inter_nodes _ ⟨⟨s, i⟩, Or.inl hsrcEdge⟩
      have hinterEdge : src ⟶ (⟨s, i⟩ : Node Strand) := hbundle.inter_sub _ _ hsrcEdge
      have hsrcNeq : src ≠ (⟨s, i⟩ : Node Strand) :=
        node_neg_pos_neq (interstrand_sign hinterEdge).1 hneg
      obtain ⟨srcMsg, hsrcTerm, hsrcMsg⟩ := term_eq_of_interstrand hinterEdge
      have hmsg : srcMsg = msg := by
        have := hsrcMsg.symm.trans hterm
        injection this
      subst hmsg
      have hsrcB0 : src ∈ (removeSinkNode ⟨s, i⟩ B).nodes :=
        (set_remove_node_iff hnodup).mpr ⟨hsrcB, hsrcNeq⟩
      have hocc : T ↓ ⊕ srcMsg := represented_node_event_occurred hrepr hsrcB0 hsrcTerm
      obtain ⟨⟨src_i, src_j, hindexed⟩⟩ := event_at_inhabited_of_occurred hocc
      cases i with
      | zero =>
        -- a receive starting a new thread
        have htrace : traceAtNode (⟨s, 0⟩ : Node Strand) = [⊖ srcMsg] :=
          traceAtNode_zero rfl hbounds hterm
        have hprefix : P ▷ [⊖ srcMsg] := by
          have := hProto ⟨s, 0⟩ hm
          rwa [htrace] at this
        have hfull : tr s = [⊖ srcMsg] ++ (tr s).drop 1 := by
          have h1 : (tr s).take 1 = [⊖ srcMsg] := htrace
          rw [← h1]
          exact (List.take_append_drop 1 (tr s)).symm
        have hstep : P ⊩ᵀ T
            -[⟨⟨T.length, 0⟩, ⊖ srcMsg, some ⟨src_i, src_j⟩⟩]→ (T ⋈ [⊖ srcMsg]) :=
          LabelledStepT.spawnRecv T src_i src_j srcMsg hindexed hprefix
        have hext' := extends_pool_trace_spawn_any hext hfull
        have hrepr' := represented_added_node_to_original hsame
          (represents_pool_spawn_any hrepr hfresh rfl rfl hfull rfl)
        refine enumeration_execution_snoc hk hlabel hstep hext' hrepr' ?_ ?_
        · rw [← hmap]
          exact map_label_dst_reachable_ext hlabel (fun j hj ↦ by simp [Nat.ne_of_lt hj])
        · rw [hmdef]
          simp [labelDst, nodeOfRef]
      | succ i =>
        -- a receive extending an existing thread
        have hpredEdge : (⟨s, i⟩ : Node Strand) ⟹ ⟨s, i + 1⟩ :=
          intrastrand_iff.mpr ⟨rfl, rfl⟩
        have hpredB : (⟨s, i⟩ : Node Strand) ∈ B.nodes :=
          hbundle.intra_nodes _ ⟨⟨s, i + 1⟩, Or.inl (hbundle.intra_closed _ _ hm hpredEdge)⟩
        have hpredNeq : (⟨s, i⟩ : Node Strand) ≠ ⟨s, i + 1⟩ := fun h ↦ by
          have := congrArg Node.index h
          simp at this
        have hpredB0 : (⟨s, i⟩ : Node Strand) ∈ (removeSinkNode ⟨s, i + 1⟩ B).nodes :=
          (set_remove_node_iff hnodup).mpr ⟨hpredB, hpredNeq⟩
        obtain ⟨thread_i, th, suffix, hnth, hstrandPred, htr, hfull', hlt⟩ :=
          (hrepr _).mp hpredB0
        have hstrandM : (⟨s, i + 1⟩ : Node Strand).strand = poolStrand thread_i := hstrandPred
        have hthreadLen : th.length = (⟨s, i + 1⟩ : Node Strand).index :=
          represented_thread_stops_before_fresh_successor hrepr hfresh hpredEdge hnth
            hstrandPred htr hfull' hlt
        have htrace : traceAtNode (⟨s, i + 1⟩ : Node Strand) = th ++ [⊖ srcMsg] :=
          traceAtNode_from_represented_successor hpredEdge hnth hstrandPred hstrandM htr
            hfull' hthreadLen hbounds hterm
        have hfullNew : ∃ suffix', fullTrace thread_i = (th ++ [⊖ srcMsg]) ++ suffix' :=
          full_trace_from_represented_successor hpredEdge hnth hstrandPred hstrandM htr
            hfull' hthreadLen hbounds hterm
        have hprefix : P ▷ th ++ [⊖ srcMsg] := by
          have := hProto ⟨s, i + 1⟩ hm
          rwa [htrace] at this
        obtain ⟨T1, T2, hT, hT1⟩ := nth_error_split hnth
        subst hT1
        subst hT
        have hextNew : ExtendsPoolTrace (T1 ⋈ (th ++ [⊖ srcMsg]) ⋈ T2) fullTrace :=
          extends_pool_trace_extend_any hext hfullNew
        have hstep : P ⊩ᵀ (T1 ⋈ th ⋈ T2)
            -[⟨⟨T1.length, th.length⟩, ⊖ srcMsg, some ⟨src_i, src_j⟩⟩]→
              (T1 ⋈ (th ++ [⊖ srcMsg]) ⋈ T2) :=
          LabelledStepT.extendRecv th T1 T2 src_i src_j srcMsg hindexed hprefix
        refine enumeration_execution_snoc (poolStrand := poolStrand) hk hlabel hstep hextNew
          ?_ ?_ ?_
        · exact represented_added_node_to_original hsame
            (represents_pool_extend_any hrepr hextNew hfresh hstrandM htr hthreadLen.symm)
        · exact hmap
        · rw [hmdef]
          show (⟨poolStrand T1.length, th.length⟩ : Node Strand) = ⟨s, i + 1⟩
          rw [← hstrandM, hthreadLen]
  exact haux B (compatible_bundle_enumeration_nodup hcompat) hB P f hP htau hcompat

/-- Paper-level formulation of the scheduling conjecture: a compatible enumeration of a
bundle is realized by a labelled execution of a well-formed protocol
(Rocq `compatible_enumeration_has_labelled_execution`). -/
theorem compatible_enumeration_has_labelled_execution {B : Bundle Strand} {P : Protocol}
    {f : ℕ → Node Strand} (hB : IsBundle B) (hP : OfProtocol B P)
    (hwf : WfProtocolNoMesgOrigination P) (hcompat : CompatibleBundleEnumeration B f) :
    EnumerationHasExecution B P f :=
  compatible_enumeration_has_labelled_execution_tau hB hP
    (wf_protocol_no_mesg_origination_tau_non_originating hP hwf) hcompat

end StrandsLean.CPSA
