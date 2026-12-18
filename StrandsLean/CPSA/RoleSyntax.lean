/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/RoleSyntax.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.CPSA.Instances.DefaultInstances

@[expose] public section

/-!
# CPSA direct syntax

This module provides an intrinsically sorted syntax for CPSA roles and protocols, together
with notations for common message constructors and traces.

The distinguished message `τ` belongs to the underlying strand-space interface, but is not
intended as a protocol message. The syntax prevents empty concatenations from instantiating
to `τ`; well-formed roles should also prevent regular origination of `τ`, for example by
ensuring that unconstrained message variables do not first occur in send events.

```
open StrandsLean CPSA DirectSyntax

def a : TVar .name := ⟨"a"⟩
def b : TVar .name := ⟨"b"⟩
def n : TVar .text := ⟨"n"⟩

def initRole : Role :=
  defrole "Initiator" [[a, b] IS .name, [n] IS .text]
    [send cat{a, n}, recv enc{a, n}_(pubk b)]
    [] vars{n}

example (η : Valuation) (t : Text) (A B : Name) :
    instantiateTrace (η{{n := t}}{{a := A}}{{b := B}}) initRole.trace =
      [⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)] := rfl
```

## Main definitions

* `Var`, `Srt`, `sortDenote`: variable names, the CPSA sorts and their denotations
  (Rocq `var`, `sort`, `sort_denote`).
* `TVar s`, `PackedTVar`, `VarDecl`: variables of sort `s`, variables packed with their
  sort, and variable declarations (Rocq `tvar`, `packed_tvar`, `var_decl`).
* `Term s`: the intrinsically sorted term language, an inductive family indexed by the
  sort (Rocq `cpsa_term`); `Msg := Term .mesg` (Rocq `msg`).
* `Event`: send and receive events (Rocq `event`).
* `Valuation`, `updateValuation` (notation `η{{x := v}}`): valuations of the variables
  and their updates (Rocq `valuation`, `update_valuation`).
* `instantiateTerm`, `instantiateMsg`, `instantiateEvent`, `instantiateTrace`: the
  interpretation of the syntax into the CPSA message algebra (Rocq `instantiate_*`).
* `mesgVarsTerm`, `WfTraceNoMesgOrigination`: the message variables of a term and the
  well-formedness of role traces (Rocq `mesg_vars_term`, `wf_trace_no_mesg_origination`).
* `Role`, `defrole`, `Protocol`: roles and protocols (Rocq `role`, `defrole`, `protocol`),
  with `WfRoleNoMesgOrigination` and `WfProtocolNoMesgOrigination`.
* `DirectSyntax.asMsg`, `cat`, `catPrepend`, `enc`, `pubk`, `privk`, `invk`, `hash`,
  `ltk`: message-level smart constructors used in role declarations.

## Notation (scoped in `StrandsLean.CPSA`)

| Rocq | Lean |
|---|---|
| `[a; b] IS S_Name` | `[a, b] IS .name` |
| `vars{x; y}` | `vars{x, y}` |
| `cat{x; y; z}` | `cat{x, y, z}` |
| `enc{x; y}_k` | `enc{x, y}_k` (`k` at max precedence: `enc{x}_(pubk b)`) |
| `send t`, `recv t` | `send t`, `recv t` (`Event.send`, `Event.recv`, exported to `DirectSyntax`) |
| `pubk a`, `privk a`, `invk k`, `ltk a b` | the same, after `open DirectSyntax` |
| `eta {{ x := v }}` | `η{{x := v}}` |

## Main statements

* `wf_trace_send_tau_previously_received`: in a well-formed trace, a send whose instance
  contains `τ` is preceded by a receive whose instance contains `τ` (JLAMP Section 5.3).
* `instantiated_tau_from_mesg_var`, `mesg_var_tau_instantiates_tau`: `τ` occurs in an
  instantiated term exactly when it occurs in the value of one of its message variables.

## Implementation notes

* Rocq `sort` becomes `Srt` (`Sort` is a Lean keyword), with constructors `.name`, `.text`,
  `.data`, `.tag`, `.skey`, `.akey`, `.mesg` (Rocq `S_Name`, …, `S_Mesg`). The `*_eq_dec`
  lemmas become `DecidableEq` instances.
* Rocq `cpsa_term` becomes the indexed inductive family `Term : Srt → Type`, with
  constructors `var`, `name`, `text`, `data`, `tag`, `skey`, `akey`, `asMesg`, `cat`, `enc`,
  `pubk`, `privk`, `invk`, `hash`, `ltk` (Rocq `TVar`, `TName`, …, `TLtk`). `Term.cat` is a
  nested occurrence (`List (Term .mesg)`), so the functions on terms are defined by mutual
  structural recursion with an auxiliary function on lists (`instantiateTerms`,
  `mesgVarsTerms`, `termSizes`), with simp lemmas restating them with `List.map` as in Rocq.
  Structural recursion keeps them reducible, so instances of concrete roles compute by
  `rfl`, as with Rocq's `reflexivity`.
* Valuations are dependent functions `(s : Srt) → TVar s → sortDenote s`, as in Rocq;
  `updateValuation` compares sorts with `DecidableEq Srt` and casts the value along the
  equality (`castSortDenote`).
* Rocq's msg-level helpers `as_msg`, `cat`, `cat_prepend`, `enc`, `pubk`, `privk`, `invk`,
  `hash`, `ltk` live in the namespace `DirectSyntax` (after Rocq's module
  `CPSA_Direct_Syntax`), since `pubk`, `privk` and `ltk` already name the key constructors
  exported to `StrandsLean.CPSA`. With both namespaces open Lean resolves the overloads by
  type (`pubk b` with `b : TVar .name` is the syntax, `pubk A` with `A : Name` in a `Mesg`
  context is the key). Inside `namespace StrandsLean.CPSA` (or a sub-namespace) Lean
  prefers the declarations of the enclosing namespace, so write `DirectSyntax.pubk` there,
  or declare the roles in a namespace outside `StrandsLean.CPSA`. `asMsg` accepts terms,
  variables and ground atoms through the class `ToTerm`: Rocq relies on coercions there, which Lean cannot insert towards `Term ?s`.
* Rocq proves the `τ` lemmas by induction on a size bound (`term_size`), because Rocq's
  induction principle for nested inductives is too weak. In Lean they are proved by
  well-founded recursion on the term; the `_sized` variants are kept as corollaries and
  `termSize`, `term_size_in_list` are kept for compatibility.
* `instantiate_ltk_is_directional` (a Rocq `Example`) is a theorem.

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Section 4.1 (roles, parameters,
  valuations, trace instantiation), Section 4.2 (`defrole`), Section 5.3 (origination
  assumptions, `wf_protocol_no_mesg_origination`).
* Rocq: `CPSA/RoleSyntax.v`.
-/

namespace StrandsLean.CPSA

open UTerms

/-! ### CPSA variables and declarations -/

/-- Variable names (Rocq `var`). -/
abbrev Var : Type := String

/-- The CPSA sorts (Rocq `sort`, constructors `S_Name`, …, `S_Mesg`; `Sort` is a Lean
keyword). -/
inductive Srt where
  /-- Names (Rocq `S_Name`). -/
  | name
  /-- Texts (Rocq `S_Text`). -/
  | text
  /-- Data (Rocq `S_Data`). -/
  | data
  /-- Tags (Rocq `S_Tag`). -/
  | tag
  /-- Symmetric keys (Rocq `S_Skey`). -/
  | skey
  /-- Asymmetric keys (Rocq `S_Akey`). -/
  | akey
  /-- Arbitrary messages (Rocq `S_Mesg`). -/
  | mesg
  deriving DecidableEq, Repr, Inhabited

/-- The values of each sort (Rocq `sort_denote`). -/
abbrev sortDenote : Srt → Type
  | .name => Name
  | .text => Text
  | .data => Data
  | .tag => Tag
  | .skey => Skey
  | .akey => Akey
  | .mesg => Mesg

/-- Typed variables of sort `s` (Rocq `tvar`, constructor `mkTVar`). -/
structure TVar (s : Srt) where
  /-- A variable of sort `s` with the given name (Rocq `mkTVar`). -/
  mkTVar ::
  /-- The name of the variable (Rocq `tv_var`). -/
  var : Var
  deriving DecidableEq, Repr

/-- A variable packed with its sort (Rocq `packed_tvar`, constructor `packTVar`). -/
structure PackedTVar where
  /-- The sort of the variable (Rocq `packed_sort`). -/
  sort : Srt
  /-- The variable (Rocq `packed_var`). -/
  var : TVar sort
  deriving DecidableEq, Repr

/-- Pack a variable with its sort (Rocq `pack_tvar`, a coercion). -/
def packTVar {s : Srt} (x : TVar s) : PackedTVar := ⟨s, x⟩

/-- Variables coerce to packed variables (Rocq `Coercion pack_tvar`). -/
instance {s : Srt} : CoeOut (TVar s) PackedTVar := ⟨packTVar⟩

/-- A declaration of variables of a common sort (Rocq `var_decl`, constructor
`mkVarDecl`). -/
structure VarDecl where
  /-- Declare the variables `vars` of sort `sort` (Rocq `mkVarDecl`). -/
  mkVarDecl ::
  /-- The sort of the declared variables (Rocq `vd_sort`). -/
  sort : Srt
  /-- The declared variables (Rocq `vd_vars`). -/
  vars : List (TVar sort)
  deriving DecidableEq, Repr

/-- Declare the variables `xs` of sort `s`, written `xs IS s` (Rocq `declare_vars`). -/
def declareVars {s : Srt} (xs : List (TVar s)) : VarDecl := ⟨s, xs⟩

/-- `xs IS s` declares the variables `xs` of sort `s` (Rocq `xs IS s`). -/
scoped notation:max xs:max " IS " s:max => @declareVars s xs

/-- `vars{x, y, …}` is the list of the packed variables `x`, `y`, … (Rocq `vars{x; y}`). -/
scoped syntax:max "vars{" term,+ "}" : term

macro_rules
  | `(vars{ $xs,* }) => `([$[packTVar $xs],*])

/-! ### Intrinsically sorted CPSA syntax -/

/-- The intrinsically sorted term language: `Term s` are the terms of sort `s`
(Rocq `cpsa_term`). -/
inductive Term : Srt → Type where
  /-- A variable (Rocq `TVar`). -/
  | var {s : Srt} : TVar s → Term s
  /-- A ground name (Rocq `TName`). -/
  | name : Name → Term .name
  /-- A ground text (Rocq `TText`). -/
  | text : Text → Term .text
  /-- A ground datum (Rocq `TData`). -/
  | data : Data → Term .data
  /-- A ground tag (Rocq `TTag`). -/
  | tag : Tag → Term .tag
  /-- A ground symmetric key (Rocq `TSkey`). -/
  | skey : Skey → Term .skey
  /-- A ground asymmetric key (Rocq `TAkey`). -/
  | akey : Akey → Term .akey
  /-- A term of any sort, seen as a message (Rocq `TAsMesg`). -/
  | asMesg {s : Srt} : Term s → Term .mesg
  /-- The concatenation of a nonempty list of messages (Rocq `TCat`). -/
  | cat : Term .mesg → List (Term .mesg) → Term .mesg
  /-- Encryption of a payload with a key (Rocq `TEnc`). -/
  | enc : Term .mesg → Term .mesg → Term .mesg
  /-- The public key of a name (Rocq `TPubk`). -/
  | pubk : Term .name → Term .akey
  /-- The private key of a name (Rocq `TPrivk`). -/
  | privk : Term .name → Term .akey
  /-- The inverse of a key (Rocq `TInvk`). -/
  | invk : Term .mesg → Term .mesg
  /-- The hash of a message (Rocq `THash`). -/
  | hash : Term .mesg → Term .mesg
  /-- The directional long-term key of two names (Rocq `TLtk`). -/
  | ltk : Term .name → Term .name → Term .skey
  deriving Repr

/-- Variables are terms (Rocq `Coercion TVar`). -/
instance {s : Srt} : Coe (TVar s) (Term s) := ⟨Term.var⟩

/-- Ground names are terms (Rocq `Coercion TName`). -/
instance : Coe Name (Term .name) := ⟨Term.name⟩

/-- Terms of sort `.mesg` (Rocq `msg`). -/
abbrev Msg : Type := Term .mesg

/-- Values that can be read as terms of sort `s`: terms, variables and ground atoms. Used
by `DirectSyntax.asMsg`, where Rocq relies on coercions. -/
class ToTerm (α : Type) (s : outParam Srt) where
  /-- The term denoted by the value. -/
  toTerm : α → Term s

instance {s : Srt} : ToTerm (Term s) s := ⟨id⟩
instance {s : Srt} : ToTerm (TVar s) s := ⟨Term.var⟩
instance : ToTerm Name .name := ⟨Term.name⟩
instance : ToTerm Text .text := ⟨Term.text⟩
instance : ToTerm Data .data := ⟨Term.data⟩
instance : ToTerm Tag .tag := ⟨Term.tag⟩
instance : ToTerm Skey .skey := ⟨Term.skey⟩
instance : ToTerm Akey .akey := ⟨Term.akey⟩

/-- Send and receive events of role traces (Rocq `event`). -/
inductive Event where
  /-- Send a message (Rocq `Send`, notation `send t`). -/
  | send : Msg → Event
  /-- Receive a message (Rocq `Recv`, notation `recv t`). -/
  | recv : Msg → Event
  deriving Repr

/-! The CPSA-like smart constructors of role declarations live in the namespace
`DirectSyntax` (Rocq module `CPSA_Direct_Syntax`): open it to write roles as in Rocq. -/

namespace DirectSyntax

export Event (send recv)

/-- A term of any sort as a message (Rocq `as_msg`). -/
def asMsg {α : Type} {s : Srt} [ToTerm α s] (t : α) : Msg := .asMesg (ToTerm.toTerm t)

/-- The concatenation of `t` and `ts` (Rocq `cat`). -/
def cat (t : Msg) (ts : List Msg) : Msg := .cat t ts

/-- Prepend `t` to the concatenation `rest` (Rocq `cat_prepend`). -/
def catPrepend (t rest : Msg) : Msg :=
  match rest with
  | .cat u us => .cat t (u :: us)
  | _ => .cat t [rest]

/-- Encrypt the concatenation of `payload` and `payloads` with `k` (Rocq `enc`). -/
def enc (payload : Msg) (payloads : List Msg) (k : Msg) : Msg := .enc (.cat payload payloads) k

/-- The public key of `p`, as a message (Rocq `pubk`). -/
def pubk (p : Term .name) : Msg := asMsg (Term.pubk p)

/-- The private key of `p`, as a message (Rocq `privk`). -/
def privk (p : Term .name) : Msg := asMsg (Term.privk p)

/-- The inverse of the key `k` (Rocq `invk`). -/
def invk (k : Msg) : Msg := .invk k

/-- The hash of `t` (Rocq `hash`). -/
def hash (t : Msg) : Msg := .hash t

/-- The directional long-term key of `p` and `q`, as a message (Rocq `ltk`). -/
def ltk (p q : Term .name) : Msg := asMsg (Term.ltk p q)

end DirectSyntax

/-- `cat{x, y, …, z}` is the concatenation of `x`, `y`, …, `z`, each seen as a message
(Rocq `cat{x; y; z}`). -/
scoped syntax:max "cat{" term,+ "}" : term

macro_rules
  | `(cat{ $x }) => `(DirectSyntax.cat (DirectSyntax.asMsg $x) [])
  | `(cat{ $x, $xs,* }) =>
    `(DirectSyntax.catPrepend (DirectSyntax.asMsg $x) cat{ $xs,* })

/-- `enc{x, …, z}_k` is the encryption of `cat{x, …, z}` with `k` (Rocq `enc{x; z}_k`). -/
scoped syntax:max "enc{" term,+ "}_" term:max : term

macro_rules
  | `(enc{ $x }_ $k) =>
    `(DirectSyntax.enc (DirectSyntax.asMsg $x) [] (DirectSyntax.asMsg $k))
  | `(enc{ $x, $xs,* }_ $k) => `(Term.enc cat{ $x, $xs,* } (DirectSyntax.asMsg $k))

/-! ### Well-formed role traces

The only syntactic source of `τ` left in protocol roles is an unconstrained variable of
sort `.mesg`, since valuations may map such variables to any message. A role trace is
well-formed when every `.mesg` variable that occurs in an ingredient position of a send
event has already occurred in an ingredient position of an earlier receive event. Thus
regular roles may forward message variables, but should not originate them. -/

/-- Variables of sort `.mesg` (Rocq `mesg_var`). -/
abbrev MesgVar : Type := TVar .mesg

mutual

/-- The `.mesg` variables appearing in ingredient positions of a term
(Rocq `mesg_vars_term`).

JDG (Rocq comment): this should probably descend through all of the subterms, not just the
ingredient subterms, i.e. also into the key of `enc` and into `hash`. -/
def mesgVarsTerm : {s : Srt} → Term s → List MesgVar
  | .mesg, .var x => [x]
  | _, .var _ => []
  | _, .name _ | _, .text _ | _, .data _ | _, .tag _ | _, .skey _ | _, .akey _ => []
  | _, .asMesg t => mesgVarsTerm t
  | _, .cat t ts => mesgVarsTerm t ++ mesgVarsTerms ts
  | _, .enc payload _ => mesgVarsTerm payload
  | _, .pubk p => mesgVarsTerm p
  | _, .privk p => mesgVarsTerm p
  | _, .invk k => mesgVarsTerm k
  | _, .hash _ => []
  | _, .ltk p q => mesgVarsTerm p ++ mesgVarsTerm q

/-- `mesgVarsTerm` on a list of messages, concatenated (auxiliary function of the mutual
recursion; see `mesgVarsTerms_eq`). -/
def mesgVarsTerms : List Msg → List MesgVar
  | [] => []
  | t :: ts => mesgVarsTerm t ++ mesgVarsTerms ts

end

/-- `mesgVarsTerms` is the concatenation of the `mesgVarsTerm`s. -/
@[simp] theorem mesgVarsTerms_eq (ts : List Msg) :
    mesgVarsTerms ts = (ts.map mesgVarsTerm).flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [mesgVarsTerms, ih]

/-- The `.mesg` variables of an event (Rocq `mesg_vars_event`). -/
def mesgVarsEvent : Event → List MesgVar
  | .send t => mesgVarsTerm t
  | .recv t => mesgVarsTerm t

/-- All variables of `xs` are in `seen` (Rocq `vars_in`). -/
def VarsIn (xs seen : List MesgVar) : Prop := ∀ x, x ∈ xs → x ∈ seen

instance (xs seen : List MesgVar) : Decidable (VarsIn xs seen) := by
  unfold VarsIn; infer_instance

/-- A trace is well-formed, given the variables `seen` already received, when the
`.mesg` variables of every send were received earlier
(Rocq `wf_trace_no_mesg_origination`). -/
def WfTraceNoMesgOrigination : List MesgVar → List Event → Prop
  | _, [] => True
  | seen, .send t :: tr => VarsIn (mesgVarsTerm t) seen ∧ WfTraceNoMesgOrigination seen tr
  | seen, .recv t :: tr => WfTraceNoMesgOrigination (mesgVarsTerm t ++ seen) tr

/-- Well-formedness of traces is decidable. -/
instance instDecidableWfTraceNoMesgOrigination :
    (seen : List MesgVar) → (tr : List Event) → Decidable (WfTraceNoMesgOrigination seen tr)
  | _, [] => isTrue trivial
  | seen, .send t :: tr =>
    have := instDecidableWfTraceNoMesgOrigination seen tr
    inferInstanceAs (Decidable (VarsIn (mesgVarsTerm t) seen ∧ _))
  | seen, .recv t :: tr => instDecidableWfTraceNoMesgOrigination (mesgVarsTerm t ++ seen) tr

/-! ### Interpretation into the concrete CPSA term algebra -/

/-- Valuations: a value of sort `s` for every variable of sort `s` (Rocq `valuation`). -/
abbrev Valuation : Type := (s : Srt) → TVar s → sortDenote s

/-- Some valuation, mapping every variable to a fixed value of its sort (`τ` for `.mesg`).
It plays the role of the arbitrary `Parameter eta : valuation` of the Rocq examples, which
Lean cannot postulate. -/
instance : Inhabited Valuation where
  default := fun s _ ↦
    match s with
    | .name => mkName 0
    | .text => mkText 0
    | .data => mkData 0
    | .tag => mkTag 0
    | .skey => skey 0
    | .akey => akey 0
    | .mesg => Mesg.τ

/-- Cast a value along an equality of sorts (Rocq `cast_sort_denote`). -/
def castSortDenote {s₁ s₂ : Srt} (h : s₁ = s₂) (v : sortDenote s₁) : sortDenote s₂ :=
  h ▸ v

/-- Update the valuation `η` so that it maps `x` to `v`, written `η{{x := v}}`
(Rocq `update_valuation`). Variables are compared by sort and name. -/
def updateValuation (η : Valuation) {s : Srt} (x : TVar s) (v : sortDenote s) : Valuation :=
  fun s' y ↦
    if h : s = s' then
      if x.var = y.var then castSortDenote h v else η s' y
    else η s' y

@[inherit_doc] scoped notation:max η "{{" x " := " v "}}" => updateValuation η x v

/-- An updated valuation maps the updated variable to the new value. -/
@[simp] theorem updateValuation_same (η : Valuation) {s : Srt} (x : TVar s)
    (v : sortDenote s) : η{{x := v}} s x = v := by
  simp [updateValuation, castSortDenote]

/-- An updated valuation agrees with the original one on variables with another name. -/
theorem updateValuation_of_var_ne (η : Valuation) {s s' : Srt} (x : TVar s) (y : TVar s')
    (v : sortDenote s) (h : x.var ≠ y.var) : η{{x := v}} s' y = η s' y := by
  simp [updateValuation, h]

/-- An updated valuation agrees with the original one on variables of another sort. -/
theorem updateValuation_of_sort_ne (η : Valuation) {s s' : Srt} (x : TVar s) (y : TVar s')
    (v : sortDenote s) (h : s ≠ s') : η{{x := v}} s' y = η s' y := by
  simp [updateValuation, h]

/-- A value of any sort as a message (Rocq `to_mesg`). -/
def toMesg : {s : Srt} → sortDenote s → Mesg
  | .name, a => a
  | .text, a => a
  | .data, a => a
  | .tag, a => a
  | .skey, a => a
  | .akey, a => a
  | .mesg, m => m

/-- `toMesg` is the identity on messages. -/
@[simp] theorem toMesg_mesg (m : Mesg) : toMesg (s := .mesg) m = m := rfl

/-- The right-nested pairing of `m` with the messages `ms` (Rocq `pair_mesgs`). -/
def pairMesgs (m : Mesg) : List Mesg → Mesg
  | [] => m
  | m' :: ms => m ⋅ pairMesgs m' ms

@[simp] theorem pairMesgs_nil (m : Mesg) : pairMesgs m [] = m := rfl

@[simp] theorem pairMesgs_cons (m m' : Mesg) (ms : List Mesg) :
    pairMesgs m (m' :: ms) = m ⋅ pairMesgs m' ms := rfl

mutual

/-- Instantiate a term with a valuation: the value of sort `s` it denotes
(Rocq `instantiate_term`). -/
def instantiateTerm (η : Valuation) : {s : Srt} → Term s → sortDenote s
  | _, .var x => η _ x
  | _, .name p => p
  | _, .text t => t
  | _, .data d => d
  | _, .tag t => t
  | _, .skey k => k
  | _, .akey k => k
  | _, .asMesg t => toMesg (instantiateTerm η t)
  | _, .cat t ts => pairMesgs (instantiateTerm η t) (instantiateTerms η ts)
  | _, .enc payload k => ⟪instantiateTerm η payload⟫_(instantiateTerm η k)
  | _, .pubk p => K (instantiateTerm η p)
  | _, .privk p => ainv (K (instantiateTerm η p))
  | _, .invk k => (instantiateTerm η k)⁻¹
  | _, .hash t => ♯(instantiateTerm η t)
  | _, .ltk p q => Skey.ltk (instantiateTerm η p) (instantiateTerm η q)

/-- `instantiateTerm` on a list of messages (auxiliary function of the mutual recursion;
see `instantiateTerms_eq`). -/
def instantiateTerms (η : Valuation) : List Msg → List Mesg
  | [] => []
  | t :: ts => instantiateTerm η t :: instantiateTerms η ts

end

/-- `instantiateTerms` is `List.map` of `instantiateTerm`. -/
@[simp] theorem instantiateTerms_eq (η : Valuation) (ts : List Msg) :
    instantiateTerms η ts = ts.map (instantiateTerm η) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [instantiateTerms, ih]

/-- Instantiate a message (Rocq `instantiate_msg`). -/
abbrev instantiateMsg (η : Valuation) (t : Msg) : Mesg := instantiateTerm η t

/-- Long-term keys are instantiated as directional keys
(Rocq `instantiate_ltk_is_directional`, an `Example`). -/
theorem instantiate_ltk_is_directional (η : Valuation) (p q : Term .name) :
    instantiateTerm η (.ltk p q) = Skey.ltk (instantiateTerm η p) (instantiateTerm η q) :=
  rfl

/-- Instantiate an event as a signed message (Rocq `instantiate_event`). -/
def instantiateEvent (η : Valuation) : Event → SignedTerm Mesg
  | .send t => ⊕ instantiateMsg η t
  | .recv t => ⊖ instantiateMsg η t

/-- Instantiate a trace (Rocq `instantiate_trace`). -/
def instantiateTrace (η : Valuation) (tr : List Event) : List (SignedTerm Mesg) :=
  tr.map (instantiateEvent η)

/-- A message contains `τ` when `τ` is an ingredient of it (Rocq `contains_tau`). -/
def ContainsTau (m : Mesg) : Prop := τ ⊏ m

/-- The instance of `t` contains `τ` (Rocq `term_contains_tau`). -/
def TermContainsTau (η : Valuation) (t : Msg) : Prop := ContainsTau (instantiateMsg η t)

/-! ### `τ` in instantiated terms

The following lemmas connect the syntactic well-formedness condition to the semantic
`τ`-origination side condition used by bundle completeness.

In the concrete CPSA term algebra, `τ` is not produced by any ground constructor used by
protocol syntax. The only way an instantiated protocol message can contain `τ` is through
a variable of sort `.mesg` whose valuation maps it to a message containing `τ`. This is
why `WfTraceNoMesgOrigination` only tracks `.mesg` variables. -/

/-- If `τ` is an ingredient of a concatenation, it is an ingredient of one of its
components (Rocq `pair_mesgs_contains_tau`). -/
theorem pair_mesgs_contains_tau {m : Mesg} {ms : List Mesg} (h : τ ⊏ pairMesgs m ms) :
    τ ⊏ m ∨ ∃ m' ∈ ms, τ ⊏ m' := by
  induction ms generalizing m with
  | nil => exact .inl h
  | cons m' ms ih =>
    simp only [pairMesgs_cons, ingredient_pair, τ_eq, reduceCtorEq, false_or] at h
    rcases h with h | h
    · exact .inl h
    · rcases ih h with h | ⟨m'', hm'', h⟩
      · exact .inr ⟨m', List.mem_cons_self .., h⟩
      · exact .inr ⟨m'', List.mem_cons_of_mem _ hm'', h⟩

/-- `τ` is not an ingredient of a value of a basic sort (Rocq `tau_not_in_basic`). -/
theorem tau_not_in_basic {s : Srt} (v : sortDenote s) (hs : s ≠ .mesg) : ¬ τ ⊏ toMesg v := by
  cases s <;> simp_all [toMesg]

/-- `τ ⊏ m⁻¹` implies `τ ⊏ m` (Rocq `tau_in_inv`). -/
theorem tau_in_inv {m : Mesg} (h : τ ⊏ m⁻¹) : τ ⊏ m := by
  cases m <;> simp_all

/-- `τ ⊏ m` implies `τ ⊏ m⁻¹` (Rocq `tau_in_inv_intro`). -/
theorem tau_in_inv_intro {m : Mesg} (h : τ ⊏ m) : τ ⊏ m⁻¹ := by
  cases m <;> simp_all

/-- If `τ` is an ingredient of a component of a concatenation, it is an ingredient of the
concatenation (Rocq `pair_mesgs_contains_tau_intro`). -/
theorem pair_mesgs_contains_tau_intro {m : Mesg} {ms : List Mesg} {m' : Mesg}
    (hin : m' = m ∨ m' ∈ ms) (h : τ ⊏ m') : τ ⊏ pairMesgs m ms := by
  induction ms generalizing m m' with
  | nil =>
    rcases hin with rfl | hin
    · exact h
    · simp at hin
  | cons u us ih =>
    simp only [pairMesgs_cons, ingredient_pair]
    rcases hin with rfl | hin
    · exact .inr (.inl h)
    · rcases List.mem_cons.mp hin with rfl | hin
      · exact .inr (.inr (ih (.inl rfl) h))
      · exact .inr (.inr (ih (.inr hin) h))

mutual

/-- The size of a term (Rocq `term_size`). -/
def termSize : {s : Srt} → Term s → ℕ
  | _, .var _ | _, .name _ | _, .text _ | _, .data _ | _, .tag _ | _, .skey _
  | _, .akey _ => 1
  | _, .asMesg t => termSize t + 1
  | _, .cat t ts => termSize t + termSizes ts + 1
  | _, .enc payload k => termSize payload + termSize k + 1
  | _, .pubk p => termSize p + 1
  | _, .privk p => termSize p + 1
  | _, .invk k => termSize k + 1
  | _, .hash t => termSize t + 1
  | _, .ltk p q => termSize p + termSize q + 1

/-- The sum of the sizes of a list of messages (auxiliary function of the mutual
recursion; Rocq `fold_right (fun t n => term_size t + n) 0`). -/
def termSizes : List Msg → ℕ
  | [] => 0
  | t :: ts => termSize t + termSizes ts

end

/-- The size of a member of a list is bounded by the sum of the sizes
(Rocq `term_size_in_list`). -/
theorem term_size_in_list {t : Msg} {ts : List Msg} (h : t ∈ ts) :
    termSize t ≤ termSizes ts := by
  induction ts with
  | nil => simp at h
  | cons u us ih =>
    simp only [termSizes]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- Terms of sort `.name` have no `.mesg` variables (Rocq `mesg_vars_name_empty`). -/
theorem mesg_vars_name_empty (t : Term .name) (x : MesgVar) : x ∉ mesgVarsTerm t := by
  cases t <;> simp [mesgVarsTerm]

/-- If `τ` is an ingredient of an instantiated term, then it is an ingredient of the value
of one of its `.mesg` variables (Rocq `instantiated_tau_from_mesg_var`). -/
theorem instantiated_tau_from_mesg_var :
    ∀ {s : Srt} (η : Valuation) (t : Term s), τ ⊏ toMesg (instantiateTerm η t) →
      ∃ x ∈ mesgVarsTerm t, τ ⊏ η .mesg x
  | .mesg, η, .var x, h => ⟨x, by simp [mesgVarsTerm], h⟩
  | .name, _, .var _, h | .text, _, .var _, h | .data, _, .var _, h | .tag, _, .var _, h
  | .skey, _, .var _, h | .akey, _, .var _, h => by simp [toMesg] at h
  | _, _, .name _, h | _, _, .text _, h | _, _, .data _, h | _, _, .tag _, h
  | _, _, .skey _, h | _, _, .akey _, h => by simp [instantiateTerm, toMesg] at h
  | _, η, .asMesg t, h => by
    simpa [mesgVarsTerm] using instantiated_tau_from_mesg_var η t h
  | _, η, .cat t ts, h => by
    simp only [instantiateTerm, instantiateTerms_eq, toMesg_mesg] at h
    rcases pair_mesgs_contains_tau h with h | ⟨m, hm, h⟩
    · obtain ⟨x, hx, hτ⟩ := instantiated_tau_from_mesg_var η t h
      exact ⟨x, by simp [mesgVarsTerm, hx], hτ⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      obtain ⟨x, hx, hτ⟩ := instantiated_tau_from_mesg_var η u h
      exact ⟨x, by simp only [mesgVarsTerm, mesgVarsTerms_eq]; simp; exact .inr ⟨u, hu, hx⟩,
        hτ⟩
  | _, η, .enc payload _, h => by
    simp only [instantiateTerm, toMesg_mesg, ingredient_encr, τ_eq, reduceCtorEq,
      false_or] at h
    simpa [mesgVarsTerm] using instantiated_tau_from_mesg_var η payload h
  | _, _, .pubk _, h | _, _, .privk _, h => by simp [instantiateTerm, toMesg] at h
  | _, η, .invk k, h => by
    simpa [mesgVarsTerm] using instantiated_tau_from_mesg_var η k (tau_in_inv h)
  | _, _, .hash _, h => by simp [instantiateTerm] at h
  | _, _, .ltk _ _, h => by simp [instantiateTerm, toMesg] at h

/-- Sized variant of `instantiated_tau_from_mesg_var`, kept for compatibility with Rocq,
which proves it by induction on the size bound `n`
(Rocq `instantiated_tau_from_mesg_var_sized`). -/
theorem instantiated_tau_from_mesg_var_sized (n : ℕ) {s : Srt} (η : Valuation) (t : Term s)
    (_ : termSize t ≤ n) (h : τ ⊏ toMesg (instantiateTerm η t)) :
    ∃ x ∈ mesgVarsTerm t, τ ⊏ η .mesg x :=
  instantiated_tau_from_mesg_var η t h

/-- `instantiated_tau_from_mesg_var` for messages
(Rocq `instantiated_msg_tau_from_mesg_var`). -/
theorem instantiated_msg_tau_from_mesg_var (η : Valuation) (t : Msg)
    (h : τ ⊏ instantiateMsg η t) : ∃ x ∈ mesgVarsTerm t, τ ⊏ η .mesg x :=
  instantiated_tau_from_mesg_var η t h

/-! Converse direction for the same invariant: once a `.mesg` variable whose valuation
contains `τ` appears in a syntactic message, the instantiated message also contains `τ`. -/

/-- If a `.mesg` variable of `t` has a value containing `τ`, then the instance of `t`
contains `τ` (Rocq `mesg_var_tau_instantiates_tau`). -/
theorem mesg_var_tau_instantiates_tau :
    ∀ {s : Srt} (η : Valuation) (t : Term s) (x : MesgVar), x ∈ mesgVarsTerm t →
      τ ⊏ η .mesg x → τ ⊏ toMesg (instantiateTerm η t)
  | .mesg, _, .var y, x, hx, h => by
    simp only [mesgVarsTerm, List.mem_singleton] at hx; subst hx; exact h
  | .name, _, .var _, _, hx, _ | .text, _, .var _, _, hx, _ | .data, _, .var _, _, hx, _
  | .tag, _, .var _, _, hx, _ | .skey, _, .var _, _, hx, _ | .akey, _, .var _, _, hx, _
  | _, _, .name _, _, hx, _ | _, _, .text _, _, hx, _ | _, _, .data _, _, hx, _
  | _, _, .tag _, _, hx, _ | _, _, .skey _, _, hx, _ | _, _, .akey _, _, hx, _
  | _, _, .hash _, _, hx, _ => by simp [mesgVarsTerm] at hx
  | _, η, .asMesg t, x, hx, h => by
    simpa [instantiateTerm] using mesg_var_tau_instantiates_tau η t x hx h
  | _, η, .cat t ts, x, hx, h => by
    simp only [mesgVarsTerm, mesgVarsTerms_eq, List.mem_append, List.mem_flatten,
      List.mem_map] at hx
    simp only [instantiateTerm, instantiateTerms_eq, toMesg_mesg]
    rcases hx with hx | ⟨_, ⟨u, hu, rfl⟩, hx⟩
    · exact pair_mesgs_contains_tau_intro (.inl rfl) (mesg_var_tau_instantiates_tau η t x hx h)
    · exact pair_mesgs_contains_tau_intro (.inr (List.mem_map_of_mem hu))
        (mesg_var_tau_instantiates_tau η u x hx h)
  | _, η, .enc payload _, x, hx, h => by
    simp only [instantiateTerm, toMesg_mesg, ingredient_encr]
    exact .inr (mesg_var_tau_instantiates_tau η payload x hx h)
  | _, _, .pubk p, x, hx, _ | _, _, .privk p, x, hx, _ =>
    absurd hx (mesg_vars_name_empty p x)
  | _, η, .invk k, x, hx, h => by
    simp only [instantiateTerm, toMesg_mesg]
    exact tau_in_inv_intro (mesg_var_tau_instantiates_tau η k x hx h)
  | _, _, .ltk p q, x, hx, _ => by
    simp only [mesgVarsTerm, List.mem_append] at hx
    rcases hx with hx | hx
    · exact absurd hx (mesg_vars_name_empty p x)
    · exact absurd hx (mesg_vars_name_empty q x)

/-- Sized variant of `mesg_var_tau_instantiates_tau`, kept for compatibility with Rocq
(Rocq `mesg_var_tau_instantiates_tau_sized`). -/
theorem mesg_var_tau_instantiates_tau_sized (n : ℕ) {s : Srt} (η : Valuation) (t : Term s)
    (x : MesgVar) (_ : termSize t ≤ n) (hx : x ∈ mesgVarsTerm t) (h : τ ⊏ η .mesg x) :
    τ ⊏ toMesg (instantiateTerm η t) :=
  mesg_var_tau_instantiates_tau η t x hx h

/-- `mesg_var_tau_instantiates_tau` for messages
(Rocq `mesg_var_tau_instantiates_msg_tau`). -/
theorem mesg_var_tau_instantiates_msg_tau (η : Valuation) (t : Msg) (x : MesgVar)
    (hx : x ∈ mesgVarsTerm t) (h : τ ⊏ η .mesg x) : τ ⊏ instantiateMsg η t :=
  mesg_var_tau_instantiates_tau η t x hx h

/-- In a well-formed trace, every `.mesg` variable of a send was already `seen` or occurs
in an earlier receive (Rocq `wf_trace_send_var_previously_received`). -/
theorem wf_trace_send_var_previously_received {seen : List MesgVar} {pre : List Event}
    {t : Msg} {suffix : List Event} {x : MesgVar}
    (hwf : WfTraceNoMesgOrigination seen (pre ++ .send t :: suffix))
    (hx : x ∈ mesgVarsTerm t) :
    x ∈ seen ∨ ∃ r, .recv r ∈ pre ∧ x ∈ mesgVarsTerm r := by
  induction pre generalizing seen with
  | nil => exact .inl (hwf.1 x hx)
  | cons e pre ih =>
    cases e with
    | send s =>
      rcases ih hwf.2 with h | ⟨r, hr, h⟩
      · exact .inl h
      · exact .inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
    | recv r =>
      rcases ih hwf with h | ⟨r', hr', h⟩
      · rcases List.mem_append.mp h with h | h
        · exact .inr ⟨r, List.mem_cons_self .., h⟩
        · exact .inl h
      · exact .inr ⟨r', List.mem_cons_of_mem _ hr', h⟩

/-- Main syntactic consequence of `WfTraceNoMesgOrigination`: a send whose ground instance
contains `τ` must have obtained that `τ` from a `.mesg` variable that was already present
in an earlier receive. Thus the role can forward such a message, but cannot regularly
originate it (Rocq `wf_trace_send_tau_previously_received`). -/
theorem wf_trace_send_tau_previously_received (η : Valuation) {pre : List Event} {t : Msg}
    {suffix : List Event} (hwf : WfTraceNoMesgOrigination [] (pre ++ .send t :: suffix))
    (h : τ ⊏ instantiateMsg η t) : ∃ r, .recv r ∈ pre ∧ τ ⊏ instantiateMsg η r := by
  obtain ⟨x, hx, hτ⟩ := instantiated_msg_tau_from_mesg_var η t h
  rcases wf_trace_send_var_previously_received hwf hx with h | ⟨r, hr, hxr⟩
  · simp at h
  · exact ⟨r, hr, mesg_var_tau_instantiates_msg_tau η r x hxr hτ⟩

/-! ### Roles and protocols -/

/-- CPSA roles: a name, variable declarations, a trace, and non-origination and unique
origination assumptions (Rocq `role`, constructor `mkRole`). -/
structure Role where
  /-- Build a role (Rocq `mkRole`). -/
  mkRole ::
  /-- The name of the role (Rocq `role_name`). -/
  name : String
  /-- The declared variables (Rocq `role_vars`). -/
  vars : List VarDecl
  /-- The trace (Rocq `role_trace`). -/
  trace : List Event
  /-- The non-originating messages (Rocq `role_non_orig`). -/
  nonOrig : List Msg
  /-- The uniquely originating variables (Rocq `role_uniq_orig`). -/
  uniqOrig : List PackedTVar

/-- Declare a role, CPSA style (Rocq `defrole`; JLAMP Section 4.2). -/
def defrole (name : String) (vars : List VarDecl) (tr : List Event) (non : List Msg)
    (uniq : List PackedTVar) : Role :=
  ⟨name, vars, tr, non, uniq⟩

/-- Protocols: lists of roles (Rocq `protocol`, constructor `mkProtocol`). -/
structure Protocol where
  /-- Build a protocol from its roles (Rocq `mkProtocol`). -/
  mkProtocol ::
  /-- The roles of the protocol (Rocq `protocol_roles`). -/
  roles : List Role

/-- The trace of a role is well-formed (Rocq `wf_role_no_mesg_origination`). -/
def WfRoleNoMesgOrigination (r : Role) : Prop := WfTraceNoMesgOrigination [] r.trace

instance (r : Role) : Decidable (WfRoleNoMesgOrigination r) := by
  unfold WfRoleNoMesgOrigination; infer_instance

/-- All roles of a protocol are well-formed: regular roles never originate `.mesg`
variables (Rocq `wf_protocol_no_mesg_origination`; JLAMP Section 5.3). -/
def WfProtocolNoMesgOrigination (P : Protocol) : Prop :=
  ∀ r, r ∈ P.roles → WfRoleNoMesgOrigination r

instance (P : Protocol) : Decidable (WfProtocolNoMesgOrigination P) := by
  unfold WfProtocolNoMesgOrigination; infer_instance

end StrandsLean.CPSA

/-! ### Sanity checks of the notation -/

section Examples

open StrandsLean CPSA DirectSyntax

private def a : TVar .name := ⟨"a"⟩
private def b : TVar .name := ⟨"b"⟩
private def n : TVar .text := ⟨"n"⟩

private def initRole : Role :=
  defrole "Initiator" [[a, b] IS .name, [n] IS .text]
    [send cat{a, n}, recv enc{a, n}_(pubk b)]
    [] vars{n}

example (η : Valuation) (t : Text) (A B : Name) :
    instantiateTrace (η{{n := t}}{{a := A}}{{b := B}}) initRole.trace =
      [⊕ A ⋅ t, ⊖ ⟪A ⋅ t⟫_(K B)] := rfl

example : initRole.vars = [⟨.name, [a, b]⟩, ⟨.text, [n]⟩] := rfl

example : WfRoleNoMesgOrigination initRole := by decide

example (η : Valuation) (A : Name) :
    instantiateMsg η (enc{A}_(ltk a b)) = ⟪A⟫_(ltk (η _ a) (η _ b)) := rfl

example (A : Name) : (pubk A : Akey) = K A := rfl

end Examples
