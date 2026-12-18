/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/PaperExamples.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.CPSA.ChoiceRoles
public import StrandsLean.CPSA.ProtocolExamples
public import StrandsLean.CPSA.ComputableSemantics
public import StrandsLean.CPSA.LabelledSemantics

@[expose] public section

/-!
# Paper examples

This file collects the Lean artifacts that are referenced by the JLAMP paper
"Partial Order Semantics and Operational Semantics for Strand Spaces, via Rocq". It is a
small proof index: each item below points to, or packages, the corresponding development
theorem used in the text.

## Main definitions

* `YesNoProtocol.yesNoProtocol`: the yes-or-no protocol of Section 4, with its questioner and
  answerer roles, obtained by desugaring the choice expressions (Rocq `yes_no_protocol`).
* `YesNoProtocol.yesNoQuestion`, `YesNoProtocol.yesNoT2`, `YesNoProtocol.yesNoYesPool`,
  `YesNoProtocol.yesNoNoPool`: the message and the thread pools of the yes-or-no run
  (Rocq `yes_no_question`, `yes_no_T2`, `yes_no_yes_pool`, `yes_no_no_pool`).
* `YesNoProtocol.paperYesNoYesLabels`, `YesNoProtocol.paperYesNoYesLabelledExecution`: the
  labelled yes-or-no execution of Section 7.2 (Rocq `paper_yes_no_yes_labels`,
  `paper_yes_no_yes_labelled_execution`).
* `ConcurrentYahalom.concurrentYahalomProtocol`: the Concurrent Yahalom protocol of Figure 8
  (Rocq `concurrent_yahalom_protocol`).
* `ConcurrentYahalom.concurrentYahalomPool`: the final pool `T11` of the worked example
  (Rocq `concurrent_yahalom_pool`).
* `ConcurrentYahalom.paperConcurrentYahalomComputedBundle`: the bundle computed from the
  executable reachability witness of Section 8.2 (Rocq
  `paper_concurrent_yahalom_computed_bundle`).

## Main statements

* `YesNoProtocol.paper_yes_no_T2_reachable`, `YesNoProtocol.paper_yes_no_yes_pool_reachable`,
  `YesNoProtocol.paper_yes_no_no_pool_reachable`: the yes-or-no pools are reachable.
* `YesNoProtocol.paper_yes_no_yes_soundness_witness`: a bundle represents the yes run
  (Example 9 of the paper, via Theorem 4).
* `YesNoProtocol.paper_yes_no_yes_labelled_execution_labels`: the labelled execution of
  Example 9 has the labels displayed in the paper.
* `ConcurrentYahalom.paper_concurrent_yahalom_pool_reachable`: the Concurrent Yahalom pool
  `T11` is reachable (Section 8.1).
* `ConcurrentYahalom.paper_concurrent_yahalom_computed_bundle_inter_edges`: the communication
  edges of the Concurrent Yahalom bundle (Section 8.2).
* `ConcurrentYahalom.paper_concurrent_yahalom_computed_bundle_sound`: the computed Yahalom
  bundle is inductive and represents the final pool (Section 8.2).

## Implementation notes

* Rocq's `Module PaperExamples` becomes the namespace `StrandsLean.PaperExamples`. The two
  Rocq sections with local `Let` variables and scoped notations become the namespaces
  `YesNoProtocol` and `ConcurrentYahalom`, so that the symbolic variables `a`, `b`, … of the
  two sections do not clash. The paper names `A`, `Q`, `Y`, `N`, `B`, `S`, `Na`, `Nb`, `K0`,
  `M0`, `tag1`, `tag2` are `local` notations in the matching namespace (the Rocq scopes
  `paper_yes_no_scope` and `paper_yahalom_scope`), so the two sections may reuse letters.
* Rocq's `Parameter eta : valuation` is a postulated parameter. Lean has no parameters
  without a value, so `eta` is the default valuation, as in `ProtocolExamples.lean`: every
  example updates the valuation on each variable it uses.
* Rocq's `Ltac cy_prefix` is not ported as a tactic: each prefix witness is written as an
  explicit `RolePrefix` triple (role, valuation, suffix), with the membership of the role
  in the protocol proved from `concurrentYahalomProtocol_roles` by `simp`.
* Rocq `Example`s and `Lemma`s are theorems with the Rocq names. Computations checked by
  `reflexivity` or `vm_compute` are `rfl`; well-formedness is `decide`, checked by the kernel.
* Rocq `Definition`s whose proofs end in `Defined` (the executable `reachable_poolT`
  witnesses `paper_yes_no_yes_poolT`, `paper_concurrent_yahalom_poolT`) are `def`s built by
  explicit constructor applications, so that the bundles computed from them reduce by `rfl`.
* Rocq's `projT1` on the `{ls & …}` dependent pair is the first projection `.1` of the Lean
  sigma type `(ls : List StepLabel) × …`.

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Examples 1–2 and Section 2 (yes-or-no and
  Concurrent Yahalom), Section 4 (Figure 4, choice), Examples 6–7 (reachability and choice),
  Section 7.2 (Example 9, labelled execution), Section 8 (Figure 8, Sections 8.1 and 8.2).
* Rocq: `CPSA/PaperExamples.v`.
-/

namespace StrandsLean.PaperExamples

open CPSA DirectSyntax

/-- The arbitrary valuation of the paper examples (Rocq `Parameter eta`). -/
def eta : Valuation := default

/-! ### Paper Section 4: yes-or-no protocol and choice -/

namespace YesNoProtocol

/-! The concrete atoms of the yes-or-no run, as in Rocq's scope `paper_yes_no_scope`. -/

local notation "A" => (mkName 0 : Name)
local notation "Q" => (mkText 0 : Text)
local notation "Y" => (mkText 1 : Text)
local notation "N" => (mkText 2 : Text)

/-- The symbolic principal `A` of the yes-or-no roles (Rocq `a`, `mkTVar "A"`). -/
def a : TVar .name := ⟨"A"⟩
/-- The symbolic text `Q` of the yes-or-no roles (Rocq `q`). -/
def q : TVar .text := ⟨"Q"⟩
/-- The symbolic answer `y` of the yes-or-no roles (Rocq `y`). -/
def y : TVar .text := ⟨"y"⟩
/-- The symbolic answer `n` of the yes-or-no roles (Rocq `n`). -/
def n : TVar .text := ⟨"n"⟩

/-- The questioner's yes branch: send `⟪Q ⋅ y ⋅ n⟫_(pubk A)`, then receive `y`
(Rocq `yes_no_questioner_yes_role`). -/
def yesNoQuestionerYesRole : Role :=
  DEFROLE "questioner-yes"
  VARS [
    [a] IS .name,
    [q, y, n] IS .text]
  TRACE
    [send enc{q, y, n}_(pubk a),
     recv (asMsg y)]
  NONORIG
    []
  UNIQORIG
    []

/-- The questioner's no branch: send `⟪Q ⋅ y ⋅ n⟫_(pubk A)`, then receive `n`
(Rocq `yes_no_questioner_no_role`). -/
def yesNoQuestionerNoRole : Role :=
  DEFROLE "questioner-no"
  VARS [
    [a] IS .name,
    [q, y, n] IS .text]
  TRACE
    [send enc{q, y, n}_(pubk a),
     recv (asMsg n)]
  NONORIG
    []
  UNIQORIG
    []

/-- The questioner with its choice, as in Figure 4 of the paper (Rocq
`yes_no_questioner_roles`). -/
def yesNoQuestionerRoles : List Role :=
  CHOICE "questioner"
  VARS [
    [a] IS .name,
    [q, y, n] IS .text]
  NONORIG
    []
  UNIQORIG
    []
  TRACES [
    TRACE [send enc{q, y, n}_(pubk a)]
    THEN [
      TRACE "yes" [recv (asMsg y)],
      TRACE "no" [recv (asMsg n)]]]

/-- The answerer's yes branch: receive `⟪Q ⋅ y ⋅ n⟫_(pubk A)`, then send `y`
(Rocq `yes_no_answerer_yes_role`). -/
def yesNoAnswererYesRole : Role :=
  DEFROLE "answerer-yes"
  VARS [
    [a] IS .name,
    [q, y, n] IS .text]
  TRACE
    [recv enc{q, y, n}_(pubk a),
     send (asMsg y)]
  NONORIG
    []
  UNIQORIG
    []

/-- The answerer's no branch: receive `⟪Q ⋅ y ⋅ n⟫_(pubk A)`, then send `n`
(Rocq `yes_no_answerer_no_role`). -/
def yesNoAnswererNoRole : Role :=
  DEFROLE "answerer-no"
  VARS [
    [a] IS .name,
    [q, y, n] IS .text]
  TRACE
    [recv enc{q, y, n}_(pubk a),
     send (asMsg n)]
  NONORIG
    []
  UNIQORIG
    []

/-- The answerer with its choice (Rocq `yes_no_answerer_roles`). -/
def yesNoAnswererRoles : List Role :=
  CHOICE "answerer"
  VARS [
    [a] IS .name,
    [q, y, n] IS .text]
  NONORIG
    []
  UNIQORIG
    []
  TRACES [
    TRACE [recv enc{q, y, n}_(pubk a)]
    THEN [
      TRACE "yes" [send (asMsg y)],
      TRACE "no" [send (asMsg n)]]]

/-! ### Desugaring of the choices -/

/-- The questioner choice elaborates to the two ordinary roles above. Rocq
`paper_yes_no_questioner_choice_desugars`; Figure 4 of the paper. -/
theorem paper_yes_no_questioner_choice_desugars :
    yesNoQuestionerRoles = [yesNoQuestionerYesRole, yesNoQuestionerNoRole] :=
  rfl

/-- The answerer choice elaborates to the two ordinary roles above
(Rocq `paper_yes_no_choice_desugars`; Figure 4 of the paper). -/
theorem paper_yes_no_choice_desugars :
    yesNoAnswererRoles = [yesNoAnswererYesRole, yesNoAnswererNoRole] :=
  rfl

/-- The yes-or-no protocol used for the operational examples in Section 5. Choice has
disappeared by this point: the protocol is just a list of ordinary roles (Rocq
`yes_no_protocol`). -/
def yesNoProtocol : Protocol := ⟨yesNoQuestionerRoles ++ yesNoAnswererRoles⟩

/-- The roles of `yesNoProtocol`, unfolding the choices (Rocq `yes_no_protocol` by
`reflexivity`). -/
theorem yesNoProtocol_roles :
    yesNoProtocol.roles = [yesNoQuestionerYesRole, yesNoQuestionerNoRole,
      yesNoAnswererYesRole, yesNoAnswererNoRole] :=
  rfl

/-- The paper-level examples only use regular trace generation, so this well-formedness
check establishes that no message-level origination assumptions are hidden in the protocol
(Rocq `paper_yes_no_protocol_well_formed`). -/
theorem paper_yes_no_protocol_well_formed :
    WfProtocolNoMesgOrigination yesNoProtocol := by
  decide

/-- The valuation of the yes-or-no run (Rocq `yes_no_valuation`). -/
def yesNoValuation : Valuation :=
  eta{{a := A}}{{q := Q}}{{y := Y}}{{n := N}}

/-- The question `⟪Q ⋅ Y ⋅ N⟫_(K A)` sent by the questioner (Rocq `yes_no_question`). -/
def yesNoQuestion : Mesg := ⟪Q ⋅ Y ⋅ N⟫_(K A)

/-- The pool `T2` in Section 5.1: the question has been sent by the questioner and
received by the answerer, but the answerer has not yet committed to yes or no
(Rocq `yes_no_T2`). -/
def yesNoT2 : ThreadPool := [[⊕ yesNoQuestion]] ⋈ [⊖ yesNoQuestion]

/-- The pool of the yes run (Rocq `yes_no_yes_pool`). -/
def yesNoYesPool : ThreadPool :=
  [[⊕ yesNoQuestion, ⊖ Y]] ⋈ [⊖ yesNoQuestion, ⊕ Y]

/-- The pool of the no run (Rocq `yes_no_no_pool`). -/
def yesNoNoPool : ThreadPool :=
  [[⊕ yesNoQuestion, ⊖ N]] ⋈ [⊖ yesNoQuestion, ⊕ N]

/-! ### Prefix witnesses used by the operational rules

Each one says that a ground trace prefix is compatible with one instantiated role in
`yesNoProtocol`. -/

/-- The questioner's send of the question is a role prefix (Rocq
`paper_yes_no_prefix_questioner_yes_send`). -/
theorem paper_yes_no_prefix_questioner_yes_send :
    yesNoProtocol ▷ [⊕ yesNoQuestion] :=
  ⟨yesNoQuestionerYesRole, yesNoValuation, [⊖ Y], by simp [yesNoProtocol_roles], rfl⟩

/-- The answerer's receive of the question is a role prefix (Rocq
`paper_yes_no_prefix_answerer_common`). -/
theorem paper_yes_no_prefix_answerer_common :
    yesNoProtocol ▷ [⊖ yesNoQuestion] :=
  ⟨yesNoAnswererYesRole, yesNoValuation, [⊕ Y], by simp [yesNoProtocol_roles], rfl⟩

/-- The answerer's yes branch is a role prefix (Rocq `paper_yes_no_prefix_answerer_yes`). -/
theorem paper_yes_no_prefix_answerer_yes :
    yesNoProtocol ▷ [⊖ yesNoQuestion, ⊕ Y] :=
  ⟨yesNoAnswererYesRole, yesNoValuation, [], by simp [yesNoProtocol_roles], rfl⟩

/-- The questioner's yes branch is a role prefix (Rocq `paper_yes_no_prefix_questioner_yes`). -/
theorem paper_yes_no_prefix_questioner_yes :
    yesNoProtocol ▷ [⊕ yesNoQuestion, ⊖ Y] :=
  ⟨yesNoQuestionerYesRole, yesNoValuation, [], by simp [yesNoProtocol_roles], rfl⟩

/-- The answerer's no branch is a role prefix (Rocq `paper_yes_no_prefix_answerer_no`). -/
theorem paper_yes_no_prefix_answerer_no :
    yesNoProtocol ▷ [⊖ yesNoQuestion, ⊕ N] :=
  ⟨yesNoAnswererNoRole, yesNoValuation, [], by simp [yesNoProtocol_roles], rfl⟩

/-- The questioner's no branch is a role prefix (Rocq `paper_yes_no_prefix_questioner_no`). -/
theorem paper_yes_no_prefix_questioner_no :
    yesNoProtocol ▷ [⊕ yesNoQuestion, ⊖ N] :=
  ⟨yesNoQuestionerNoRole, yesNoValuation, [], by simp [yesNoProtocol_roles], rfl⟩

/-! ### Reachability of the yes-or-no pools -/

/-- The concrete execution prefix `T2` from the paper: spawn the questioner send, then spawn
an answerer receive justified by that send (Rocq `paper_yes_no_T2_reachable`). -/
theorem paper_yes_no_T2_reachable :
    yesNoProtocol ⊨ yesNoT2 :=
  .spawnRecv [[⊕ yesNoQuestion]] yesNoQuestion
    (.spawnSend [] yesNoQuestion .base paper_yes_no_prefix_questioner_yes_send)
    (by simp [EventOccurred]) paper_yes_no_prefix_answerer_common

/-- The yes pool is reachable (Rocq `paper_yes_no_yes_pool_reachable`). -/
theorem paper_yes_no_yes_pool_reachable :
    yesNoProtocol ⊨ yesNoYesPool :=
  .extendRecv [⊕ yesNoQuestion] [] [[⊖ yesNoQuestion, ⊕ Y]] Y
    (.extendSend [⊖ yesNoQuestion] [[⊕ yesNoQuestion]] [] Y
      paper_yes_no_T2_reachable paper_yes_no_prefix_answerer_yes)
    (by simp [EventOccurred]) paper_yes_no_prefix_questioner_yes

/-- The no pool is reachable (Rocq `paper_yes_no_no_pool_reachable`). -/
theorem paper_yes_no_no_pool_reachable :
    yesNoProtocol ⊨ yesNoNoPool :=
  .extendRecv [⊕ yesNoQuestion] [] [[⊖ yesNoQuestion, ⊕ N]] N
    (.extendSend [⊖ yesNoQuestion] [[⊕ yesNoQuestion]] [] N
      paper_yes_no_T2_reachable paper_yes_no_prefix_answerer_no)
    (by simp [EventOccurred]) paper_yes_no_prefix_questioner_no

/-- From the same uncommitted pool `T2`, the answerer may take the yes branch. This is the
formal counterpart of the left branch in the Section 5.2 discussion
(Rocq `paper_yes_no_yes_pool_reachable_from_T2`). -/
theorem paper_yes_no_yes_pool_reachable_from_T2 :
    yesNoProtocol ⊨ᶠ yesNoT2 →* yesNoYesPool :=
  .extendRecv [⊕ yesNoQuestion] [] [[⊖ yesNoQuestion, ⊕ Y]] Y
    (.extendSend [⊖ yesNoQuestion] [[⊕ yesNoQuestion]] [] Y
      .base paper_yes_no_prefix_answerer_yes)
    (by simp [EventOccurred]) paper_yes_no_prefix_questioner_yes

/-- From the pool `T2`, the answerer may take the no branch
(Rocq `paper_yes_no_no_pool_reachable_from_T2`). -/
theorem paper_yes_no_no_pool_reachable_from_T2 :
    yesNoProtocol ⊨ᶠ yesNoT2 →* yesNoNoPool :=
  .extendRecv [⊕ yesNoQuestion] [] [[⊖ yesNoQuestion, ⊕ N]] N
    (.extendSend [⊖ yesNoQuestion] [[⊕ yesNoQuestion]] [] N
      .base paper_yes_no_prefix_answerer_no)
    (by simp [EventOccurred]) paper_yes_no_prefix_questioner_no

/-- The yes pool is reachable through `T2` (Rocq `paper_yes_no_yes_pool_reachable_via_T2`). -/
theorem paper_yes_no_yes_pool_reachable_via_T2 :
    yesNoProtocol ⊨ yesNoYesPool :=
  pool_reachable_from_trans paper_yes_no_T2_reachable
    paper_yes_no_yes_pool_reachable_from_T2

/-- The no pool is reachable through `T2` (Rocq `paper_yes_no_no_pool_reachable_via_T2`). -/
theorem paper_yes_no_no_pool_reachable_via_T2 :
    yesNoProtocol ⊨ yesNoNoPool :=
  pool_reachable_from_trans paper_yes_no_T2_reachable
    paper_yes_no_no_pool_reachable_from_T2

/-! ### Soundness witnesses -/

/-- Soundness witness for the yes execution: an inductive bundle representing the executed
prefixes (Rocq `paper_yes_no_yes_soundness_witness`; Theorem 4 of the paper). -/
theorem paper_yes_no_yes_soundness_witness :
    ∃ G fullTrace poolStrand,
      ExtendsPoolTrace yesNoYesPool fullTrace ∧
      IndBundle G ∧
      RepresentsPool G yesNoYesPool fullTrace poolStrand :=
  bundle_of_reachable paper_yes_no_yes_pool_reachable

/-- Soundness witness for the no execution (Rocq `paper_yes_no_no_soundness_witness`). -/
theorem paper_yes_no_no_soundness_witness :
    ∃ G fullTrace poolStrand,
      ExtendsPoolTrace yesNoNoPool fullTrace ∧
      IndBundle G ∧
      RepresentsPool G yesNoNoPool fullTrace poolStrand :=
  bundle_of_reachable paper_yes_no_no_pool_reachable

/-- The yes pool has a `Type`-level reachability derivation (Rocq
`paper_yes_no_yes_computable_witness`). -/
theorem paper_yes_no_yes_computable_witness :
    Nonempty (ReachablePoolT yesNoProtocol yesNoYesPool) :=
  reachable_poolT_inhabited_of_prop paper_yes_no_yes_pool_reachable

/-- The no pool has a `Type`-level reachability derivation (Rocq
`paper_yes_no_no_computable_witness`). -/
theorem paper_yes_no_no_computable_witness :
    Nonempty (ReachablePoolT yesNoProtocol yesNoNoPool) :=
  reachable_poolT_inhabited_of_prop paper_yes_no_no_pool_reachable

/-! ### Full traces and executable witnesses -/

/-- The full traces of the threads of the yes run; the suffixes are empty (Rocq
`yes_no_yes_full_trace`). -/
def yesNoYesFullTrace : ℕ → List (SignedTerm Mesg)
  | 0 => [⊕ yesNoQuestion, ⊖ Y]
  | 1 => [⊖ yesNoQuestion, ⊕ Y]
  | _ => []

/-- The full traces of the threads of the no run; the suffixes are empty (Rocq
`yes_no_no_full_trace`). -/
def yesNoNoFullTrace : ℕ → List (SignedTerm Mesg)
  | 0 => [⊕ yesNoQuestion, ⊖ N]
  | 1 => [⊖ yesNoQuestion, ⊕ N]
  | _ => []

/-- `yesNoYesFullTrace` extends the yes pool (Rocq `yes_no_yes_full_trace_extends`). -/
theorem yes_no_yes_full_trace_extends :
    ExtendsPoolTrace yesNoYesPool yesNoYesFullTrace := by
  intro i th h
  match i, h with
  | 0, h => exact ⟨[], by simp_all [yesNoYesPool, yesNoYesFullTrace]⟩
  | 1, h => exact ⟨[], by simp_all [yesNoYesPool, yesNoYesFullTrace]⟩
  | _ + 2, h => simp [yesNoYesPool] at h

/-- `yesNoNoFullTrace` extends the no pool (Rocq `yes_no_no_full_trace_extends`). -/
theorem yes_no_no_full_trace_extends :
    ExtendsPoolTrace yesNoNoPool yesNoNoFullTrace := by
  intro i th h
  match i, h with
  | 0, h => exact ⟨[], by simp_all [yesNoNoPool, yesNoNoFullTrace]⟩
  | 1, h => exact ⟨[], by simp_all [yesNoNoPool, yesNoNoFullTrace]⟩
  | _ + 2, h => simp [yesNoNoPool] at h

/-- Executable reachability witness for the yes branch. Unlike the `Prop`-level proof, it
retains the indexed send occurrences used to construct communication edges (Rocq
`paper_yes_no_yes_poolT`). -/
def paperYesNoYesPoolT : ReachablePoolT yesNoProtocol yesNoYesPool :=
  .extendRecv [⊕ yesNoQuestion] [] [[⊖ yesNoQuestion, ⊕ Y]] 1 1 Y
    (.extendSend [⊖ yesNoQuestion] [[⊕ yesNoQuestion]] [] Y
      (.spawnRecv [[⊕ yesNoQuestion]] 0 0 yesNoQuestion
        (.spawnSend [] yesNoQuestion .base paper_yes_no_prefix_questioner_yes_send)
        (.mk 0 0 [⊕ yesNoQuestion] _ rfl rfl)
        paper_yes_no_prefix_answerer_common)
      paper_yes_no_prefix_answerer_yes)
    (.mk 1 1 [⊖ yesNoQuestion, ⊕ Y] _ rfl rfl)
    paper_yes_no_prefix_questioner_yes

/-- Executable reachability witness for the no branch (Rocq `paper_yes_no_no_poolT`). -/
def paperYesNoNoPoolT : ReachablePoolT yesNoProtocol yesNoNoPool :=
  .extendRecv [⊕ yesNoQuestion] [] [[⊖ yesNoQuestion, ⊕ N]] 1 1 N
    (.extendSend [⊖ yesNoQuestion] [[⊕ yesNoQuestion]] [] N
      (.spawnRecv [[⊕ yesNoQuestion]] 0 0 yesNoQuestion
        (.spawnSend [] yesNoQuestion .base paper_yes_no_prefix_questioner_yes_send)
        (.mk 0 0 [⊕ yesNoQuestion] _ rfl rfl)
        paper_yes_no_prefix_answerer_common)
      paper_yes_no_prefix_answerer_no)
    (.mk 1 1 [⊖ yesNoQuestion, ⊕ N] _ rfl rfl)
    paper_yes_no_prefix_questioner_no

/-- Labelled version of the yes-answer execution shown in Section 7.2. The labels make
explicit the nodes created by the four steps and the two communication sources: the
answerer's receive of the question uses node `(0,0)`, the questioner's receive of `Y` uses
node `(1,1)` (Rocq `paper_yes_no_yes_labels`; Example 9 of the paper). -/
def paperYesNoYesLabels : List StepLabel :=
  [
    { dst := { refThread := 0, refIndex := 0 },
      ev := ⊕ yesNoQuestion,
      src := none },
    { dst := { refThread := 1, refIndex := 0 },
      ev := ⊖ yesNoQuestion,
      src := some { refThread := 0, refIndex := 0 } },
    { dst := { refThread := 1, refIndex := 1 },
      ev := ⊕ Y,
      src := none },
    { dst := { refThread := 0, refIndex := 1 },
      ev := ⊖ Y,
      src := some { refThread := 1, refIndex := 1 } }
  ]

/-- The labelled execution of the yes branch, computed from its `Type`-level witness (Rocq
`paper_yes_no_yes_labelled_execution`; Example 9 of the paper). -/
def paperYesNoYesLabelledExecution :
    (ls : List StepLabel) × (yesNoProtocol ⊩ᵀ [] -[ls]→* yesNoYesPool) :=
  reachablePoolTHasLabelsT paperYesNoYesPoolT

/-- The labels of the computed yes execution are the displayed ones (Rocq
`paper_yes_no_yes_labelled_execution_labels`). It can be inspected by evaluating
`paperYesNoYesLabelledExecution`, `paperYesNoYesLabelledExecution.1` and
`paperYesNoYesLabels`. -/
theorem paper_yes_no_yes_labelled_execution_labels :
    paperYesNoYesLabelledExecution.1 = paperYesNoYesLabels :=
  rfl

/-- The bundle extracted from the executable yes-branch derivation. This is the form to
inspect when comparing the Section 5.1 yes trace with the bundle construction theorem
(Rocq `paper_yes_no_yes_computed_bundle`). -/
def paperYesNoYesComputedBundle : Bundle Strand :=
  computedBundleOf
    (bundleDerivationOfReachableTWithTrace paperYesNoYesPoolT
      yesNoYesFullTrace yes_no_yes_full_trace_extends)

/-- The bundle extracted from the executable no-branch derivation. Together with
`paperYesNoYesComputedBundle`, this shows that the common pool `T2` can be completed by
either branch (Rocq `paper_yes_no_no_computed_bundle`). -/
def paperYesNoNoComputedBundle : Bundle Strand :=
  computedBundleOf
    (bundleDerivationOfReachableTWithTrace paperYesNoNoPoolT
      yesNoNoFullTrace yes_no_no_full_trace_extends)

/-- The computed yes bundle satisfies the same representation property as the abstract
soundness theorem (Rocq `paper_yes_no_yes_computed_bundle_sound`). -/
theorem paper_yes_no_yes_computed_bundle_sound :
    IndBundle paperYesNoYesComputedBundle ∧
      RepresentsPoolCanonical paperYesNoYesComputedBundle yesNoYesPool yesNoYesFullTrace :=
  reachable_poolT_computed_bundle_sound paperYesNoYesPoolT yesNoYesFullTrace
    yes_no_yes_full_trace_extends

/-- The computed no bundle satisfies the same representation property as the abstract
soundness theorem (Rocq `paper_yes_no_no_computed_bundle_sound`). -/
theorem paper_yes_no_no_computed_bundle_sound :
    IndBundle paperYesNoNoComputedBundle ∧
      RepresentsPoolCanonical paperYesNoNoComputedBundle yesNoNoPool yesNoNoFullTrace :=
  reachable_poolT_computed_bundle_sound paperYesNoNoPoolT yesNoNoFullTrace
    yes_no_no_full_trace_extends

end YesNoProtocol

/-! ### Paper Section 8: Concurrent Yahalom worked example -/

namespace ConcurrentYahalom

/-! The ground atoms of the worked run, as in Rocq's scope `paper_yahalom_scope`. -/

local notation "A" => (mkName 0 : Name)
local notation "B" => (mkName 1 : Name)
local notation "S" => (mkName 2 : Name)
local notation "Na" => (mkText 0 : Text)
local notation "Nb" => (mkText 1 : Text)
local notation "K0" => (skey 0 : Skey)
local notation "M0" => (skey 0 : Mesg)
local notation "tag1" => (mkTag 0 : Tag)
local notation "tag2" => (mkTag 1 : Tag)

/-- The symbolic principal `a` of the Concurrent Yahalom roles (Rocq `a`). -/
def a : TVar .name := ⟨"a"⟩
/-- The symbolic principal `b` (Rocq `b`). -/
def b : TVar .name := ⟨"b"⟩
/-- The symbolic server `s` (Rocq `s`). -/
def s : TVar .name := ⟨"s"⟩
/-- The symbolic nonce `n-a` (Rocq `na`). -/
def na : TVar .text := ⟨"n-a"⟩
/-- The symbolic nonce `n-b` (Rocq `nb`). -/
def nb : TVar .text := ⟨"n-b"⟩
/-- The symbolic session key `k` (Rocq `k`). -/
def k : TVar .skey := ⟨"k"⟩

/-- Initiator role from the worked Yahalom example. The two tags keep the peer
confirmations distinct (Rocq `concurrent_yahalom_init_role`; Figure 8). -/
def concurrentYahalomInitRole : Role :=
  DEFROLE "init"
  VARS [
    [a, b, s] IS .name,
    [na, nb] IS .text,
    [k] IS .skey]
  TRACE
    [send cat{a, b, na},
     recv enc{a, b, k, na, nb}_(ltk a s),
     send enc{tag1, a, b, na, nb}_k,
     recv enc{tag2, a, b, na, nb}_k]
  NONORIG
    []
  UNIQORIG
    []

/-- Responder role, symmetric to the initiator after the first request (Rocq
`concurrent_yahalom_resp_role`; Figure 8). -/
def concurrentYahalomRespRole : Role :=
  DEFROLE "resp"
  VARS [
    [a, b, s] IS .name,
    [na, nb] IS .text,
    [k] IS .skey]
  TRACE
    [send cat{a, b, nb},
     recv enc{a, b, k, na, nb}_(ltk b s),
     send enc{tag2, a, b, na, nb}_k,
     recv enc{tag1, a, b, na, nb}_k]
  NONORIG
    []
  UNIQORIG
    []

/-- Server role. The server receives both requests, sends both tickets, and uniquely
originates the session key `k` (Rocq `concurrent_yahalom_serv_role`; Figure 8). -/
def concurrentYahalomServRole : Role :=
  DEFROLE "serv"
  VARS [
    [a, b, s] IS .name,
    [na, nb] IS .text,
    [k] IS .skey]
  TRACE
    [recv cat{a, b, na},
     recv cat{a, b, nb},
     send enc{a, b, k, na, nb}_(ltk a s),
     send enc{a, b, k, na, nb}_(ltk b s)]
  NONORIG
    []
  UNIQORIG
    vars{k}

/-- The Concurrent Yahalom protocol used in the worked example (Rocq
`concurrent_yahalom_protocol`; Figure 8). -/
def concurrentYahalomProtocol : Protocol :=
  ⟨[concurrentYahalomInitRole, concurrentYahalomRespRole, concurrentYahalomServRole]⟩

/-- The roles of `concurrentYahalomProtocol`. -/
theorem concurrentYahalomProtocol_roles :
    concurrentYahalomProtocol.roles =
      [concurrentYahalomInitRole, concurrentYahalomRespRole, concurrentYahalomServRole] :=
  rfl

/-- Well-formedness of the Concurrent Yahalom protocol (Rocq
`paper_concurrent_yahalom_protocol_well_formed`). -/
theorem paper_concurrent_yahalom_protocol_well_formed :
    WfProtocolNoMesgOrigination concurrentYahalomProtocol := by
  decide

/-- The valuation instantiating the three symbolic Yahalom roles with the concrete run
shown in the paper (Rocq `concurrent_yahalom_valuation`). -/
def concurrentYahalomValuation : Valuation :=
  eta{{a := A}}{{b := B}}{{s := S}}{{na := Na}}{{nb := Nb}}{{k := K0}}

/-- The request of the initiator `A` (Rocq `cy_req_a`). -/
def cyReqA : Mesg := A ⋅ B ⋅ Na

/-- The request of the responder `B` (Rocq `cy_req_b`). -/
def cyReqB : Mesg := A ⋅ B ⋅ Nb

/-- The ticket for `A`, encrypted with the long-term key of `A` (Rocq `cy_tic_a`). -/
def cyTicA : Mesg := ⟪A ⋅ B ⋅ M0 ⋅ Na ⋅ Nb⟫_(ltk A S : Skey)

/-- The ticket for `B`, encrypted with the long-term key of `B` (Rocq `cy_tic_b`). -/
def cyTicB : Mesg := ⟪A ⋅ B ⋅ M0 ⋅ Na ⋅ Nb⟫_(ltk B S : Skey)

/-- The confirmation of the initiator, tagged `tag1` (Rocq `cy_conf_a`). -/
def cyConfA : Mesg := ⟪tag1 ⋅ A ⋅ B ⋅ Na ⋅ Nb⟫_M0

/-- The confirmation of the responder, tagged `tag2` (Rocq `cy_conf_b`). -/
def cyConfB : Mesg := ⟪tag2 ⋅ A ⋅ B ⋅ Na ⋅ Nb⟫_M0

/-- The final trace of the initiator (Rocq `cy_init_trace`). -/
def cyInitTrace : List (SignedTerm Mesg) :=
  [⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA, ⊖ cyConfB]

/-- The final trace of the responder (Rocq `cy_resp_trace`). -/
def cyRespTrace : List (SignedTerm Mesg) :=
  [⊕ cyReqB, ⊖ cyTicB, ⊕ cyConfB]

/-- The final trace of the server (Rocq `cy_serv_trace`). -/
def cyServTrace : List (SignedTerm Mesg) :=
  [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]

/-- The final pool `T11` of the worked example (Rocq `concurrent_yahalom_pool`). -/
def concurrentYahalomPool : ThreadPool :=
  [cyInitTrace] ⋈ cyRespTrace ⋈ [cyServTrace]

/-- The intermediate pool after the first request (Rocq `cy_T1`). -/
def cyT1 : ThreadPool := [[⊕ cyReqA]]

/-- The pool after both requests are sent (Rocq `cy_T2`). -/
def cyT2 : ThreadPool := [[⊕ cyReqA]] ⋈ [⊕ cyReqB]

/-- The pool after the server receives the first request (Rocq `cy_T3`). -/
def cyT3 : ThreadPool := [[⊕ cyReqA]] ⋈ [⊕ cyReqB] ⋈ [[⊖ cyReqA]]

/-- The pool after the server receives both requests (Rocq `cy_T4`). -/
def cyT4 : ThreadPool :=
  [[⊕ cyReqA]] ⋈ [⊕ cyReqB] ⋈ [[⊖ cyReqA, ⊖ cyReqB]]

/-- The pool after the server sends the first ticket (Rocq `cy_T5`). -/
def cyT5 : ThreadPool :=
  [[⊕ cyReqA]] ⋈ [⊕ cyReqB] ⋈ [[⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA]]

/-- The pool after the server sends both tickets (Rocq `cy_T6`). -/
def cyT6 : ThreadPool :=
  [[⊕ cyReqA]] ⋈ [⊕ cyReqB] ⋈ [[⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]]

/-- The pool after the initiator receives the first ticket (Rocq `cy_T7`). -/
def cyT7 : ThreadPool :=
  [[⊕ cyReqA, ⊖ cyTicA]] ⋈ [⊕ cyReqB] ⋈
    [[⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]]

/-- The pool after the initiator sends its confirmation (Rocq `cy_T8`). -/
def cyT8 : ThreadPool :=
  [[⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA]] ⋈ [⊕ cyReqB] ⋈
    [[⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]]

/-- The pool after the responder receives its ticket (Rocq `cy_T9`). -/
def cyT9 : ThreadPool :=
  [[⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA]] ⋈ [⊕ cyReqB, ⊖ cyTicB] ⋈
    [[⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]]

/-- The pool after the responder sends its confirmation (Rocq `cy_T10`). -/
def cyT10 : ThreadPool :=
  [[⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA]] ⋈ [⊕ cyReqB, ⊖ cyTicB, ⊕ cyConfB] ⋈
    [[⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]]

/-! ### Prefix witnesses used by the operational rules in the Yahalom schedule

Each one is a role instance of `concurrentYahalomProtocol` (the Rocq `cy_prefix` tactic),
given as the triple (role, valuation, suffix). -/

/-- The initiator's first send is a role prefix (Rocq `paper_cy_prefix_init_send`). -/
theorem paper_cy_prefix_init_send :
    concurrentYahalomProtocol ▷ [⊕ cyReqA] :=
  ⟨concurrentYahalomInitRole, concurrentYahalomValuation,
    [⊖ cyTicA, ⊕ cyConfA, ⊖ cyConfB], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-- The responder's first send is a role prefix (Rocq `paper_cy_prefix_resp_send`). -/
theorem paper_cy_prefix_resp_send :
    concurrentYahalomProtocol ▷ [⊕ cyReqB] :=
  ⟨concurrentYahalomRespRole, concurrentYahalomValuation,
    [⊖ cyTicB, ⊕ cyConfB, ⊖ cyConfA], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-- The server's receive of the first request is a role prefix
(Rocq `paper_cy_prefix_serv_recv_a`). -/
theorem paper_cy_prefix_serv_recv_a :
    concurrentYahalomProtocol ▷ [⊖ cyReqA] :=
  ⟨concurrentYahalomServRole, concurrentYahalomValuation,
    [⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-- The server's receive of both requests is a role prefix
(Rocq `paper_cy_prefix_serv_recv_b`). -/
theorem paper_cy_prefix_serv_recv_b :
    concurrentYahalomProtocol ▷ [⊖ cyReqA, ⊖ cyReqB] :=
  ⟨concurrentYahalomServRole, concurrentYahalomValuation,
    [⊕ cyTicA, ⊕ cyTicB], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-- The server's first ticket send is a role prefix (Rocq `paper_cy_prefix_serv_send_a`). -/
theorem paper_cy_prefix_serv_send_a :
    concurrentYahalomProtocol ▷ [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA] :=
  ⟨concurrentYahalomServRole, concurrentYahalomValuation,
    [⊕ cyTicB], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-- The server's full trace is a role prefix (Rocq `paper_cy_prefix_serv_send_b`). -/
theorem paper_cy_prefix_serv_send_b :
    concurrentYahalomProtocol ▷ [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB] :=
  ⟨concurrentYahalomServRole, concurrentYahalomValuation,
    [], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-- The initiator's receive of the first ticket is a role prefix
(Rocq `paper_cy_prefix_init_recv_ticket`). -/
theorem paper_cy_prefix_init_recv_ticket :
    concurrentYahalomProtocol ▷ [⊕ cyReqA, ⊖ cyTicA] :=
  ⟨concurrentYahalomInitRole, concurrentYahalomValuation,
    [⊕ cyConfA, ⊖ cyConfB], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-- The initiator's confirmation send is a role prefix (Rocq `paper_cy_prefix_init_send_conf`). -/
theorem paper_cy_prefix_init_send_conf :
    concurrentYahalomProtocol ▷ [⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA] :=
  ⟨concurrentYahalomInitRole, concurrentYahalomValuation,
    [⊖ cyConfB], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-- The responder's receive of its ticket is a role prefix
(Rocq `paper_cy_prefix_resp_recv_ticket`). -/
theorem paper_cy_prefix_resp_recv_ticket :
    concurrentYahalomProtocol ▷ [⊕ cyReqB, ⊖ cyTicB] :=
  ⟨concurrentYahalomRespRole, concurrentYahalomValuation,
    [⊕ cyConfB, ⊖ cyConfA], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-- The responder's confirmation send is a role prefix (Rocq `paper_cy_prefix_resp_send_conf`). -/
theorem paper_cy_prefix_resp_send_conf :
    concurrentYahalomProtocol ▷ [⊕ cyReqB, ⊖ cyTicB, ⊕ cyConfB] :=
  ⟨concurrentYahalomRespRole, concurrentYahalomValuation,
    [⊖ cyConfA], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-- The initiator's final receive is a role prefix (Rocq `paper_cy_prefix_init_recv_conf`). -/
theorem paper_cy_prefix_init_recv_conf :
    concurrentYahalomProtocol ▷ [⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA, ⊖ cyConfB] :=
  ⟨concurrentYahalomInitRole, concurrentYahalomValuation,
    [], by simp [concurrentYahalomProtocol_roles], rfl⟩

/-! ### The linear schedule of the worked example

The following reachability lemmas formalize the linear schedule in the worked example. This is
one schedule compatible with the Yahalom bundle; independent events could be swapped, but this
order matches the displayed sequence `T0`, …, `T11`. -/

/-- The first request is sent (Rocq `paper_concurrent_yahalom_T1_reachable`). -/
theorem paper_concurrent_yahalom_T1_reachable :
    concurrentYahalomProtocol ⊨ cyT1 :=
  .spawnSend [] cyReqA .base paper_cy_prefix_init_send

/-- The second request is sent (Rocq `paper_concurrent_yahalom_T2_reachable`). -/
theorem paper_concurrent_yahalom_T2_reachable :
    concurrentYahalomProtocol ⊨ cyT2 :=
  .spawnSend cyT1 cyReqB paper_concurrent_yahalom_T1_reachable paper_cy_prefix_resp_send

/-- The server receives the first request (Rocq `paper_concurrent_yahalom_T3_reachable`). -/
theorem paper_concurrent_yahalom_T3_reachable :
    concurrentYahalomProtocol ⊨ cyT3 :=
  .spawnRecv cyT2 cyReqA paper_concurrent_yahalom_T2_reachable
    (by simp [EventOccurred, cyT2]) paper_cy_prefix_serv_recv_a

/-- The server receives the second request (Rocq `paper_concurrent_yahalom_T4_reachable`). -/
theorem paper_concurrent_yahalom_T4_reachable :
    concurrentYahalomProtocol ⊨ cyT4 :=
  .extendRecv [⊖ cyReqA] [[⊕ cyReqA], [⊕ cyReqB]] [] cyReqB
    paper_concurrent_yahalom_T3_reachable (by simp [EventOccurred])
    paper_cy_prefix_serv_recv_b

/-- The server sends the first ticket (Rocq `paper_concurrent_yahalom_T5_reachable`). -/
theorem paper_concurrent_yahalom_T5_reachable :
    concurrentYahalomProtocol ⊨ cyT5 :=
  .extendSend [⊖ cyReqA, ⊖ cyReqB] [[⊕ cyReqA], [⊕ cyReqB]] [] cyTicA
    paper_concurrent_yahalom_T4_reachable paper_cy_prefix_serv_send_a

/-- The server sends the second ticket (Rocq `paper_concurrent_yahalom_T6_reachable`). -/
theorem paper_concurrent_yahalom_T6_reachable :
    concurrentYahalomProtocol ⊨ cyT6 :=
  .extendSend [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA] [[⊕ cyReqA], [⊕ cyReqB]] [] cyTicB
    paper_concurrent_yahalom_T5_reachable paper_cy_prefix_serv_send_b

/-- The initiator receives the first ticket (Rocq `paper_concurrent_yahalom_T7_reachable`). -/
theorem paper_concurrent_yahalom_T7_reachable :
    concurrentYahalomProtocol ⊨ cyT7 :=
  .extendRecv [⊕ cyReqA] [] [[⊕ cyReqB],
      [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]] cyTicA
    paper_concurrent_yahalom_T6_reachable (by simp [EventOccurred])
    paper_cy_prefix_init_recv_ticket

/-- The initiator sends its confirmation (Rocq `paper_concurrent_yahalom_T8_reachable`). -/
theorem paper_concurrent_yahalom_T8_reachable :
    concurrentYahalomProtocol ⊨ cyT8 :=
  .extendSend [⊕ cyReqA, ⊖ cyTicA] [] [[⊕ cyReqB],
      [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]] cyConfA
    paper_concurrent_yahalom_T7_reachable paper_cy_prefix_init_send_conf

/-- The responder receives its ticket (Rocq `paper_concurrent_yahalom_T9_reachable`). -/
theorem paper_concurrent_yahalom_T9_reachable :
    concurrentYahalomProtocol ⊨ cyT9 :=
  .extendRecv [⊕ cyReqB] [[⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA]]
      [[⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]] cyTicB
    paper_concurrent_yahalom_T8_reachable (by simp [EventOccurred])
    paper_cy_prefix_resp_recv_ticket

/-- The responder sends its confirmation (Rocq `paper_concurrent_yahalom_T10_reachable`). -/
theorem paper_concurrent_yahalom_T10_reachable :
    concurrentYahalomProtocol ⊨ cyT10 :=
  .extendSend [⊕ cyReqB, ⊖ cyTicB] [[⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA]]
      [[⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]] cyConfB
    paper_concurrent_yahalom_T9_reachable paper_cy_prefix_resp_send_conf

/-- The final Prop-level reachability theorem for the worked Yahalom pool `T11`
(Rocq `paper_concurrent_yahalom_pool_reachable`; Section 8.1). -/
theorem paper_concurrent_yahalom_pool_reachable :
    concurrentYahalomProtocol ⊨ concurrentYahalomPool :=
  .extendRecv [⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA] []
      [[⊕ cyReqB, ⊖ cyTicB, ⊕ cyConfB],
        [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]] cyConfB
    paper_concurrent_yahalom_T10_reachable (by simp [EventOccurred])
    paper_cy_prefix_init_recv_conf

/-- Soundness instance for the worked example: the reachable pool produces an inductive
bundle that represents the three executed thread traces (Rocq
`paper_concurrent_yahalom_soundness_witness`; Theorem 4 of the paper). -/
theorem paper_concurrent_yahalom_soundness_witness :
    ∃ G fullTrace poolStrand,
      ExtendsPoolTrace concurrentYahalomPool fullTrace ∧
      IndBundle G ∧
      RepresentsPool G concurrentYahalomPool fullTrace poolStrand :=
  bundle_of_reachable paper_concurrent_yahalom_pool_reachable

/-- Prop-to-Type bridge for the same execution: a witness-carrying reachability derivation
exists (Rocq `paper_concurrent_yahalom_computable_witness`). -/
theorem paper_concurrent_yahalom_computable_witness :
    Nonempty (ReachablePoolT concurrentYahalomProtocol concurrentYahalomPool) :=
  reachable_poolT_inhabited_of_prop paper_concurrent_yahalom_pool_reachable

/-- The full trace assignment used by the computed bundle: thread `0` is the initiator,
thread `1` the responder, and thread `2` the server (Rocq
`concurrent_yahalom_full_trace`). -/
def concurrentYahalomFullTrace : ℕ → List (SignedTerm Mesg)
  | 0 => cyInitTrace
  | 1 => cyRespTrace
  | 2 => cyServTrace
  | _ => []

/-- `concurrentYahalomFullTrace` extends the final pool (Rocq
`concurrent_yahalom_full_trace_extends`). -/
theorem concurrent_yahalom_full_trace_extends :
    ExtendsPoolTrace concurrentYahalomPool concurrentYahalomFullTrace := by
  intro i th h
  match i, h with
  | 0, h => exact ⟨[], by simp_all [concurrentYahalomPool, concurrentYahalomFullTrace]⟩
  | 1, h => exact ⟨[], by simp_all [concurrentYahalomPool, concurrentYahalomFullTrace]⟩
  | 2, h => exact ⟨[], by simp_all [concurrentYahalomPool, concurrentYahalomFullTrace]⟩
  | _ + 3, h => simp [concurrentYahalomPool] at h

/-- Executable reachability witness for the worked schedule. Each receive rule records the
indexed send occurrence that becomes a communication edge in
`paperConcurrentYahalomComputedBundle` (Rocq `paper_concurrent_yahalom_poolT`). -/
def paperConcurrentYahalomPoolT :
    ReachablePoolT concurrentYahalomProtocol concurrentYahalomPool :=
  .extendRecv [⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA] []
      [[⊕ cyReqB, ⊖ cyTicB, ⊕ cyConfB],
        [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]] 1 2 cyConfB
    (.extendSend [⊕ cyReqB, ⊖ cyTicB] [[⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA]]
        [[⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]] cyConfB
      (.extendRecv [⊕ cyReqB] [[⊕ cyReqA, ⊖ cyTicA, ⊕ cyConfA]]
          [[⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]] 2 3 cyTicB
        (.extendSend [⊕ cyReqA, ⊖ cyTicA] []
            [[⊕ cyReqB],
              [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]] cyConfA
          (.extendRecv [⊕ cyReqA] [] [[⊕ cyReqB],
                [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB]] 2 2 cyTicA
            (.extendSend [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA] [[⊕ cyReqA], [⊕ cyReqB]] [] cyTicB
              (.extendSend [⊖ cyReqA, ⊖ cyReqB] [[⊕ cyReqA], [⊕ cyReqB]] [] cyTicA
                (.extendRecv [⊖ cyReqA] [[⊕ cyReqA], [⊕ cyReqB]] [] 1 0 cyReqB
                  (.spawnRecv cyT2 0 0 cyReqA
                    (.spawnSend cyT1 cyReqB
                      (.spawnSend [] cyReqA .base paper_cy_prefix_init_send)
                      paper_cy_prefix_resp_send)
                    (.mk 0 0 [⊕ cyReqA] _ rfl rfl)
                    paper_cy_prefix_serv_recv_a)
                  (.mk 1 0 [⊕ cyReqB] _ rfl rfl)
                  paper_cy_prefix_serv_recv_b)
                paper_cy_prefix_serv_send_a)
              paper_cy_prefix_serv_send_b)
            (.mk 2 2 [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB] _ rfl rfl)
            paper_cy_prefix_init_recv_ticket)
          paper_cy_prefix_init_send_conf)
        (.mk 2 3 [⊖ cyReqA, ⊖ cyReqB, ⊕ cyTicA, ⊕ cyTicB] _ rfl rfl)
        paper_cy_prefix_resp_recv_ticket)
      paper_cy_prefix_resp_send_conf)
    (.mk 1 2 [⊕ cyReqB, ⊖ cyTicB, ⊕ cyConfB] _ rfl rfl)
    paper_cy_prefix_init_recv_conf

/-- The bundle computed from the executable Concurrent Yahalom reachability witness. This is
the concrete bundle used for the worked example in Section 8: the thread pool supplies the
strands, and the indexed receives in `paperConcurrentYahalomPoolT` supply the communication
edges (Rocq `paper_concurrent_yahalom_computed_bundle`). -/
def paperConcurrentYahalomComputedBundle : Bundle Strand :=
  computedBundleOf
    (bundleDerivationOfReachableTWithTrace paperConcurrentYahalomPoolT
      concurrentYahalomFullTrace concurrent_yahalom_full_trace_extends)

/-- The initiator strand of the worked example (Rocq `cy_init_strand`). -/
def cyInitStrand : Strand := (0, cyInitTrace)

/-- The responder strand of the worked example (Rocq `cy_resp_strand`). -/
def cyRespStrand : Strand := (1, cyRespTrace)

/-- The server strand of the worked example (Rocq `cy_serv_strand`). -/
def cyServStrand : Strand := (2, cyServTrace)

/-- The Section 8 communication edges computed from the executable reachability witness. They
are listed in reverse construction order, because each new receive edge is consed onto the
bundle edge list (Rocq `paper_concurrent_yahalom_computed_bundle_inter_edges`). -/
theorem paper_concurrent_yahalom_computed_bundle_inter_edges :
    paperConcurrentYahalomComputedBundle.inter = [
      (⟨cyRespStrand, 2⟩, ⟨cyInitStrand, 3⟩),
      (⟨cyServStrand, 3⟩, ⟨cyRespStrand, 1⟩),
      (⟨cyServStrand, 2⟩, ⟨cyInitStrand, 1⟩),
      (⟨cyRespStrand, 0⟩, ⟨cyServStrand, 1⟩),
      (⟨cyInitStrand, 0⟩, ⟨cyServStrand, 0⟩)
    ] :=
  rfl

/-- The computed Yahalom bundle satisfies the canonical representation property promised by
the bundle soundness theorem (Rocq `paper_concurrent_yahalom_computed_bundle_sound`;
Section 8.2). -/
theorem paper_concurrent_yahalom_computed_bundle_sound :
    IndBundle paperConcurrentYahalomComputedBundle ∧
      RepresentsPoolCanonical paperConcurrentYahalomComputedBundle
        concurrentYahalomPool concurrentYahalomFullTrace :=
  reachable_poolT_computed_bundle_sound paperConcurrentYahalomPoolT
    concurrentYahalomFullTrace concurrent_yahalom_full_trace_extends

end ConcurrentYahalom

end StrandsLean.PaperExamples
