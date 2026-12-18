/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/ProtocolExamples.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.CPSA.Semantics

@[expose] public section

/-!
# CPSA direct syntax examples

Examples of roles and protocols written in the CPSA direct syntax, with their instances,
well-formedness, a reachable pool and the bundle representing it.

## Main definitions

* `initRole`, `respRole`, `exampleProtocol`: a two-role example protocol
  (Rocq `init_role`, `resp_role`, `example_protocol`).
* `reachablePoolExampleBundle`, `reachablePoolExamplePool`, `exampleFullTrace`: a bundle
  and the pool it represents (Rocq `reachable_pool_example_bundle`, …).
* `choiceClientRoles`, `choiceServerRoles`, `nestedChoiceRoles`, `choiceProtocol`: roles
  with choice (Rocq `choice_client_roles`, …).
* `yahalomInitRole`, `yahalomRespRole`, `yahalomServRole`, `yahalomProtocol`: Yahalom
  (Rocq `yahalom_*`).

## Main statements

* `reachable_pool_example`: a reachable pool of `exampleProtocol`.
* `reachable_pool_example_generated_bundle`: the bundle given by soundness.
* `reachable_pool_example_exhibited_bundle`: an explicit bundle representing the pool.
* `choice_client_roles_expand`, `nested_choice_roles_expand`: desugaring of choice.
* `*_wf_no_mesg_origination`: well-formedness of the example protocols.

## Implementation notes

* The examples live in `namespace StrandsLean.ProtocolExamples`, outside
  `StrandsLean.CPSA`, with `open CPSA DirectSyntax`: inside `StrandsLean.CPSA` (or one of its
  sub-namespaces) `pubk`, `privk` and `ltk` resolve to the key constructors exported to
  `StrandsLean.CPSA`, while here they are overloaded with the role-syntax helpers of
  `DirectSyntax` and resolved by type (see `RoleSyntax.lean`).
* Rocq's `Parameter eta : valuation` and `Parameter t : Text`, `Parameter A B : Name` are
  axioms. Lean cannot postulate them: `t`, `A`, `B` are section variables (so the
  definitions using them take them as explicit arguments `t A B`), and `eta` is the fixed
  valuation `default` (any valuation works, since the examples update it on every variable
  they use).
* Rocq `Example`s are theorems with the Rocq names. Well-formedness is proved by `decide`,
  role instances and desugarings by `rfl`.

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Sections 4 and 5.
* Rocq: `CPSA/ProtocolExamples.v`.
-/

namespace StrandsLean.ProtocolExamples

open CPSA DirectSyntax Node

/-! ### A two-role protocol -/

section ExampleProtocol

/-- Rocq `a`. -/
def a : TVar .name := ⟨"a"⟩
/-- Rocq `b`. -/
def b : TVar .name := ⟨"b"⟩
/-- Rocq `n`. -/
def n : TVar .text := ⟨"n"⟩

/-- The initiator: send `a ⋅ n`, receive `⟪a ⋅ n⟫_(pubk b)` (Rocq `init_role`). -/
def initRole : Role :=
  DEFROLE "Initiator"
  VARS [
    [a, b] IS .name,
    [n] IS .text]
  TRACE
    [send cat{a, n},
     recv enc{a, n}_(pubk b)]
  NONORIG
    []
  UNIQORIG
    vars{n}

/-- The responder: receive `a ⋅ n`, send `⟪a ⋅ n⟫_(pubk b)` (Rocq `resp_role`). -/
def respRole : Role :=
  DEFROLE "Responder"
  VARS [
    [a, b] IS .name,
    [n] IS .text]
  TRACE
    [recv cat{a, n},
     send enc{a, n}_(pubk b)]
  NONORIG
    []
  UNIQORIG
    []

/-- Instantiating the initiator (Rocq `instance_trace`). -/
theorem instance_trace (η : Valuation) (t : Text) (A B : Name) :
    instantiateTrace (η{{n := t}}{{a := A}}{{b := B}}) initRole.trace =
      [⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)] :=
  rfl

/-- The variable declarations of the initiator (Rocq `vars_decl`). -/
theorem vars_decl : initRole.vars = [⟨.name, [a, b]⟩, ⟨.text, [n]⟩] := rfl

/-- The example protocol (Rocq `example_protocol`). -/
def exampleProtocol : Protocol := ⟨[initRole, respRole]⟩

/-- Rocq `example_protocol_wf_no_mesg_origination`. -/
theorem example_protocol_wf_no_mesg_origination :
    WfProtocolNoMesgOrigination exampleProtocol := by
  decide

/-- The arbitrary valuation of the examples (Rocq `Parameter eta`). -/
def eta : Valuation := default

variable (t : Text) (A B : Name)

/-- The full initiator trace is a role prefix (Rocq `role_prefix_example`). -/
theorem role_prefix_example : exampleProtocol ▷ [⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)] :=
  ⟨initRole, eta{{n := t}}{{a := A}}{{b := B}}, [], .head _, rfl⟩

/-- Rocq `event_occurred_example`. -/
theorem event_occurred_example :
    [[⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)], [⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)]] ↓ ⊕ ⟪A ⋅ t⟫_(K B) := by
  simp [EventOccurred]

/-- A complete run of the example protocol is reachable (Rocq `reachable_pool_example`). -/
theorem reachable_pool_example :
    exampleProtocol ⊨ [[⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)], [⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)]] := by
  have h₁ : exampleProtocol ⊨ [[⊕ A ⋅ t]] :=
    .spawnSend [] (A ⋅ t) .base
      ⟨initRole, eta{{n := t}}{{a := A}}{{b := B}}, [⊖ ⟪A ⋅ t⟫_(K B)], .head _, rfl⟩
  have h₂ : exampleProtocol ⊨ [[⊕ A ⋅ t], [⊖ A ⋅ t]] :=
    .spawnRecv [[⊕ A ⋅ t]] (A ⋅ t) h₁ (by simp [EventOccurred])
      ⟨respRole, eta{{n := t}}{{a := A}}{{b := B}}, [⊕ ⟪A ⋅ t⟫_(K B)],
        .tail _ (.head _), rfl⟩
  have h₃ : exampleProtocol ⊨ [[⊕ A ⋅ t], [⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)]] :=
    .extendSend [⊖ A ⋅ t] [[⊕ A ⋅ t]] [] (⟪A ⋅ t⟫_(K B)) h₂
      ⟨respRole, eta{{n := t}}{{a := A}}{{b := B}}, [], .tail _ (.head _), rfl⟩
  exact .extendRecv [⊕ A ⋅ t] [] [[⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)]] (⟪A ⋅ t⟫_(K B)) h₃
    (by simp [EventOccurred]) (role_prefix_example t A B)

/-- The bundle given by soundness for `reachable_pool_example`
(Rocq `reachable_pool_example_generated_bundle`). -/
theorem reachable_pool_example_generated_bundle :
    ∃ G fullTrace poolStrand,
      ExtendsPoolTrace [[⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)], [⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)]] fullTrace ∧
      IndBundle G ∧
      RepresentsPool G [[⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)], [⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)]] fullTrace
        poolStrand :=
  bundle_of_reachable (reachable_pool_example t A B)

/-- The initiator's trace (Rocq `example_init_trace`). -/
def exampleInitTrace : List (SignedTerm Mesg) := [⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)]

/-- The responder's trace (Rocq `example_resp_trace`). -/
def exampleRespTrace : List (SignedTerm Mesg) := [⊖ A ⋅ t, ⊕ ⟪A ⋅ t⟫_(K B)]

/-- The full traces of the threads (Rocq `example_full_trace`). -/
def exampleFullTrace : ℕ → List (SignedTerm Mesg)
  | 0 => exampleInitTrace t A B
  | 1 => exampleRespTrace t A B
  | _ => []

/-- The initiator's strand (Rocq `example_init_strand`). -/
def exampleInitStrand : Strand := (0, exampleInitTrace t A B)
/-- The responder's strand (Rocq `example_resp_strand`). -/
def exampleRespStrand : Strand := (1, exampleRespTrace t A B)

/-- Rocq `example_init_send`. -/
def exampleInitSend : Node Strand := ⟨exampleInitStrand t A B, 0⟩
/-- Rocq `example_init_recv`. -/
def exampleInitRecv : Node Strand := ⟨exampleInitStrand t A B, 1⟩
/-- Rocq `example_resp_recv`. -/
def exampleRespRecv : Node Strand := ⟨exampleRespStrand t A B, 0⟩
/-- Rocq `example_resp_send`. -/
def exampleRespSend : Node Strand := ⟨exampleRespStrand t A B, 1⟩

/-- The bundle of a complete run (Rocq `reachable_pool_example_bundle`). -/
def reachablePoolExampleBundle : Bundle Strand where
  nodes := [exampleInitRecv t A B, exampleRespSend t A B, exampleRespRecv t A B,
    exampleInitSend t A B]
  intra := [(exampleInitSend t A B, exampleInitRecv t A B),
    (exampleRespRecv t A B, exampleRespSend t A B)]
  inter := [(exampleRespSend t A B, exampleInitRecv t A B),
    (exampleInitSend t A B, exampleRespRecv t A B)]

/-- The pool of a complete run (Rocq `reachable_pool_example_pool`). -/
def reachablePoolExamplePool : ThreadPool := [exampleInitTrace t A B, exampleRespTrace t A B]

/-- Rocq `reachable_pool_example_bundle_is_inductive`. -/
theorem reachable_pool_example_bundle_is_inductive :
    IndBundle (reachablePoolExampleBundle t A B) := by
  refine .recv (.send (.recv0 (.send0 .empty ?_ trivial rfl) ?_ ?_ rfl rfl) ?_ ?_ trivial rfl)
    ?_ ?_ ?_ rfl rfl <;>
    simp [exampleInitSend, exampleInitRecv, exampleRespRecv, exampleRespSend,
      exampleInitStrand, exampleRespStrand]

/-- Rocq `reachable_pool_example_full_trace_extends`. -/
theorem reachable_pool_example_full_trace_extends :
    ExtendsPoolTrace (reachablePoolExamplePool t A B) (exampleFullTrace t A B) := by
  intro i th h
  match i, h with
  | 0, h => exact ⟨[], by simp_all [reachablePoolExamplePool, exampleFullTrace]⟩
  | 1, h => exact ⟨[], by simp_all [reachablePoolExamplePool, exampleFullTrace]⟩
  | _ + 2, h => simp [reachablePoolExamplePool] at h

/-- Rocq `reachable_pool_example_bundle_represents`. -/
theorem reachable_pool_example_bundle_represents :
    RepresentsPool (reachablePoolExampleBundle t A B) (reachablePoolExamplePool t A B)
      (exampleFullTrace t A B) fun i ↦ (i, exampleFullTrace t A B i) := by
  intro q
  simp only [reachablePoolExampleBundle, Bundle.mem_def, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, _, [], rfl, rfl, rfl, by simp [exampleFullTrace], by simp [exampleInitRecv,
        exampleInitTrace]⟩
    · exact ⟨1, _, [], rfl, rfl, rfl, by simp [exampleFullTrace], by simp [exampleRespSend,
        exampleRespTrace]⟩
    · exact ⟨1, _, [], rfl, rfl, rfl, by simp [exampleFullTrace], by simp [exampleRespRecv,
        exampleRespTrace]⟩
    · exact ⟨0, _, [], rfl, rfl, rfl, by simp [exampleFullTrace], by simp [exampleInitSend,
        exampleInitTrace]⟩
  · rintro ⟨i, th, suffix, hnth, hstr, -, -, hlt⟩
    obtain ⟨s, k⟩ := q
    simp only at hstr hlt
    subst hstr
    match i, hnth with
    | 0, hnth =>
      simp only [reachablePoolExamplePool, List.getElem?_cons_zero, Option.some.injEq] at hnth
      subst hnth
      simp only [exampleInitTrace, List.length_cons, List.length_nil] at hlt
      rcases k with _ | _ | k <;> first
        | omega
        | simp [exampleInitRecv, exampleInitSend, exampleInitStrand, exampleFullTrace]
    | 1, hnth =>
      simp only [reachablePoolExamplePool, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hnth
      subst hnth
      simp only [exampleRespTrace, List.length_cons, List.length_nil] at hlt
      rcases k with _ | _ | k <;> first
        | omega
        | simp [exampleRespRecv, exampleRespSend, exampleRespStrand, exampleFullTrace]
    | _ + 2, hnth => simp [reachablePoolExamplePool] at hnth

/-- An explicit bundle representing the complete run
(Rocq `reachable_pool_example_exhibited_bundle`). -/
theorem reachable_pool_example_exhibited_bundle :
    ExtendsPoolTrace (reachablePoolExamplePool t A B) (exampleFullTrace t A B) ∧
      IndBundle (reachablePoolExampleBundle t A B) ∧
      RepresentsPool (reachablePoolExampleBundle t A B) (reachablePoolExamplePool t A B)
        (exampleFullTrace t A B) (fun i ↦ (i, exampleFullTrace t A B i)) :=
  ⟨reachable_pool_example_full_trace_extends t A B,
    reachable_pool_example_bundle_is_inductive t A B,
    reachable_pool_example_bundle_represents t A B⟩

end ExampleProtocol

/-! ### Protocol with choice as shared-prefix roles -/

section ChoiceProtocol

/-- Rocq `ca`. -/
def ca : TVar .name := ⟨"ca"⟩
/-- Rocq `cs`. -/
def cs : TVar .name := ⟨"cs"⟩
/-- Rocq `cn`. -/
def cn : TVar .text := ⟨"cn"⟩
/-- Rocq `cpw`. -/
def cpw : TVar .skey := ⟨"cpw"⟩

/-- The client authenticating with a password (Rocq `choice_client_pw_role`). -/
def choiceClientPwRole : Role :=
  DEFROLE "client-pw"
  VARS [
    [ca, cs] IS .name,
    [cn] IS .text,
    [cpw] IS .skey]
  TRACE
    [send cat{ca, cn},
     recv enc{cn}_(ltk ca cs),
     send enc{cn}_(cpw)]
  NONORIG
    []
  UNIQORIG
    vars{cn}

/-- The client authenticating with its public key (Rocq `choice_client_pub_role`). -/
def choiceClientPubRole : Role :=
  DEFROLE "client-pub"
  VARS [
    [ca, cs] IS .name,
    [cn] IS .text,
    [cpw] IS .skey]
  TRACE
    [send cat{ca, cn},
     recv enc{cn}_(ltk ca cs),
     send enc{cn}_(pubk ca)]
  NONORIG
    []
  UNIQORIG
    vars{cn}

/-- The server of the password variant (Rocq `choice_server_pw_role`). -/
def choiceServerPwRole : Role :=
  DEFROLE "server-pw"
  VARS [
    [ca, cs] IS .name,
    [cn] IS .text,
    [cpw] IS .skey]
  TRACE
    [recv cat{ca, cn},
     send enc{cn}_(ltk ca cs),
     recv enc{cn}_(cpw)]
  NONORIG
    []
  UNIQORIG
    []

/-- The server of the public-key variant (Rocq `choice_server_pub_role`). -/
def choiceServerPubRole : Role :=
  DEFROLE "server-pub"
  VARS [
    [ca, cs] IS .name,
    [cn] IS .text,
    [cpw] IS .skey]
  TRACE
    [recv cat{ca, cn},
     send enc{cn}_(ltk ca cs),
     recv enc{cn}_(pubk ca)]
  NONORIG
    []
  UNIQORIG
    []

/-- The client with choice (Rocq `choice_client_roles`). -/
def choiceClientRoles : List Role :=
  CHOICE "client"
  VARS [
    [ca, cs] IS .name,
    [cn] IS .text,
    [cpw] IS .skey]
  NONORIG
    []
  UNIQORIG
    vars{cn}
  TRACES [
    TRACE [
      send cat{ca, cn},
      recv enc{cn}_(ltk ca cs)]
    THEN [
      TRACE "pw" [send enc{cn}_(cpw)],
      TRACE "pub" [send enc{cn}_(pubk ca)]]]

/-- The server with choice (Rocq `choice_server_roles`). -/
def choiceServerRoles : List Role :=
  CHOICE "server"
  VARS [
    [ca, cs] IS .name,
    [cn] IS .text,
    [cpw] IS .skey]
  NONORIG
    []
  UNIQORIG
    []
  TRACES [
    TRACE [
      recv cat{ca, cn},
      send enc{cn}_(ltk ca cs)]
    THEN [
      TRACE "pw" [recv enc{cn}_(cpw)],
      TRACE "pub" [recv enc{cn}_(pubk ca)]]]

/-- Rocq `choice_client_roles_expand`. -/
theorem choice_client_roles_expand :
    choiceClientRoles = [choiceClientPwRole, choiceClientPubRole] :=
  rfl

/-- Rocq `choice_server_roles_expand`. -/
theorem choice_server_roles_expand :
    choiceServerRoles = [choiceServerPwRole, choiceServerPubRole] :=
  rfl

/-- A choice below a named segment (Rocq `nested_choice_roles`). -/
def nestedChoiceRoles : List Role :=
  CHOICE "nested-client"
  VARS [
    [ca, cs] IS .name,
    [cn] IS .text,
    [cpw] IS .skey]
  NONORIG
    []
  UNIQORIG
    vars{cn}
  TRACES [
    TRACE "authenticated" [
      send cat{ca, cn},
      recv enc{cn}_(ltk ca cs)]
    THEN [
      TRACE "pw" [send enc{cn}_(cpw)],
      TRACE "pub" [send enc{cn}_(pubk ca)]]]

/-- Rocq `nested_choice_roles_expand`. -/
theorem nested_choice_roles_expand :
    nestedChoiceRoles = [
      DEFROLE "nested-client-authenticated-pw"
      VARS [
        [ca, cs] IS .name,
        [cn] IS .text,
        [cpw] IS .skey]
      TRACE [
        send cat{ca, cn},
        recv enc{cn}_(ltk ca cs),
        send enc{cn}_(cpw)]
      NONORIG [] UNIQORIG vars{cn},

      DEFROLE "nested-client-authenticated-pub"
      VARS [
        [ca, cs] IS .name,
        [cn] IS .text,
        [cpw] IS .skey]
      TRACE [
        send cat{ca, cn},
        recv enc{cn}_(ltk ca cs),
        send enc{cn}_(pubk ca)]
      NONORIG [] UNIQORIG vars{cn}] :=
  rfl

/-- The protocol with choice (Rocq `choice_protocol`). -/
def choiceProtocol : Protocol := ⟨choiceClientRoles ++ choiceServerRoles⟩

/-- Rocq `choice_protocol_wf_no_mesg_origination`. -/
theorem choice_protocol_wf_no_mesg_origination :
    WfProtocolNoMesgOrigination choiceProtocol := by
  decide

end ChoiceProtocol

/-! ### Yahalom protocol -/

section YahalomProtocol

/-- Rocq `ya`. -/
def ya : TVar .name := ⟨"ya"⟩
/-- Rocq `yb`. -/
def yb : TVar .name := ⟨"yb"⟩
/-- Rocq `ys`. -/
def ys : TVar .name := ⟨"ys"⟩
/-- Rocq `yna`. -/
def yna : TVar .text := ⟨"yna"⟩
/-- Rocq `ynb`. -/
def ynb : TVar .text := ⟨"ynb"⟩
/-- Rocq `yk` (named `"ky"`, as in Rocq). -/
def yk : TVar .skey := ⟨"ky"⟩
/-- Rocq `yblob`. -/
def yblob : TVar .mesg := ⟨"yblob"⟩

/-- The Yahalom initiator (Rocq `yahalom_init_role`). -/
def yahalomInitRole : Role :=
  DEFROLE "init"
  VARS [
    [ya, yb, ys] IS .name,
    [yna, ynb] IS .text,
    [yk] IS .skey,
    [yblob] IS .mesg]
  TRACE
    [send cat{ya, yna},
     recv cat{enc{yb, yk, yna, ynb}_(ltk ya ys), yblob},
     send cat{yblob, enc{ynb}_yk}]
  NONORIG
    []
  UNIQORIG
    []

/-- The Yahalom responder (Rocq `yahalom_resp_role`). -/
def yahalomRespRole : Role :=
  DEFROLE "resp"
  VARS [
    [ya, yb, ys] IS .name,
    [yna, ynb] IS .text,
    [yk] IS .skey]
  TRACE
    [recv cat{ya, yna},
     send cat{yb, enc{ya, yna, ynb}_(ltk yb ys)},
     recv cat{enc{ya, yk}_(ltk yb ys), enc{ynb}_yk}]
  NONORIG
    []
  UNIQORIG
    []

/-- The Yahalom server (Rocq `yahalom_serv_role`). -/
def yahalomServRole : Role :=
  DEFROLE "serv"
  VARS [
    [ya, yb, ys] IS .name,
    [yna, ynb] IS .text,
    [yk] IS .skey]
  TRACE
    [recv cat{yb, enc{ya, yna, ynb}_(ltk yb ys)},
     send cat{
       enc{yb, yk, yna, ynb}_(ltk ya ys),
       enc{ya, yk}_(ltk yb ys)}]
  NONORIG
    []
  UNIQORIG
    vars{yk}

/-- The Yahalom protocol (Rocq `yahalom_protocol`). -/
def yahalomProtocol : Protocol := ⟨[yahalomInitRole, yahalomRespRole, yahalomServRole]⟩

/-- Rocq `yahalom_protocol_wf_no_mesg_origination`. -/
theorem yahalom_protocol_wf_no_mesg_origination :
    WfProtocolNoMesgOrigination yahalomProtocol := by
  decide

end YahalomProtocol

end StrandsLean.ProtocolExamples
