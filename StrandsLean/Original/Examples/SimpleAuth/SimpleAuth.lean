/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/simple_auth/SimpleAuth.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances
public import StrandsLean.Original.Instances.Penetrator

@[expose] public section

/-!
# Example: a simple unilateral authentication protocol

We consider a simple unilateral authentication protocol based on nonces. The initiator `A`
sends a fresh nonce `Na` to the responder `B` who encrypts it together with `A`'s
identifier under a symmetric key `SK A B` shared with `A`. The protocol in the Alice/Bob
notation follows:
```
A → B :  A ⋅ B ⋅ Na
B → A :  ⟪Na ⋅ A⟫_(SK A B)
```
We use `⟪M⟫_k` to note the encryption of `M` under key `k` and `M1 ⋅ M2` to denote the
concatenation of `M1` and `M2`.

This file is the walkthrough of Section IV of the CSF 2025 paper: it is meant to be read
from top to bottom, as a first contact with the framework.

## Main definitions

* `SAInitiatorStrand A B Na`, `SAResponderStrand A B Na`: the two protocol roles
  (Rocq `SA_initiator_strand`, `SA_responder_strand`).
* `KP_AB A B`: the keys known to the penetrator: all but `SK A B` (Rocq `K__P_AB`).
* `SAStrandSpace KP`: the strand space, i.e. penetrator, initiator and responder strands
  (Rocq `SA_StrandSpace`).
* `Ncp A B Na`, `nc C A B Na`: the property "contains `⟪Na ⋅ A⟫_(SK A B)`" and the set
  of nodes of `C` satisfying it (Rocq `Ncp`, `Nc`).

## Main statements

* `SK_AB_never_originates_regular`: honest principals never send shared keys.
* `noninjective_agreement`: if the initiator completes, a responder agreeing on `A`, `B`
  and `Na` ran the protocol.
* `injectivity`, `injective_agreement`: if moreover `Na` is fresh, each responder run
  corresponds to a unique initiator run.
* `SimpleAuthSanity.injective_agreement_sanity`: the hypotheses of `injective_agreement`
  are satisfiable (an honest run).
* `SimpleAuthReplay.Na_not_at_most_once`, `SimpleAuthReplay.injectivity_fails`: a replay
  attack, where freshness and injectivity fail together.

## Implementation notes

* Rocq's section hypotheses `s_is_SA_init`, `s_strand_of_C`, `C_is_SA_bundle` become the
  section variables `hinit`, `hsC`, `hC`, made explicit arguments of the results that use
  them (in this order, as in Rocq after closing the section).
* `Ncp_dec` becomes a `DecidablePred` instance, and the Rocq partial instantiations
  `Nc := N Ncp C Ncp_dec`, `Nc_iff_inC_Ncp`, `minimal_Nc_then_mpt` of `MinimalMPT` become
  an `abbrev` and two theorems.
* Rocq's `inversion … as [...]` with auto-generated names becomes `cases … with` with
  named constructor arguments; the Rocq `autounfold; simpl` before `simplify_prop` becomes
  `simp only [Mpt, Mpti, Ncp, strands_simp]`.
* Texts and keys coerce into terms: Rocq `$Na` and `#k` are written `Na` and `k`.
* Rocq's pairing notation `a ⋅ b` (level 60) is left-associative, and so is the Lean
  notation `⋅` of `Original/Instances/UTerms.lean`: the Rocq message `$A ⋅ $B ⋅ $Na` is
  written `A ⋅ B ⋅ Na` here, denoting the same term `(A ⋅ B) ⋅ Na`. Right-nested pairs
  keep their parentheses (`A ⋅ (B ⋅ Na)` is a different term); this matters for the
  penetrator strands of the attack witnesses, which take the pair apart.

## References

* CSF 2025 paper on StrandsRocq, Section IV.
* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998 (the "S&P paper").
* Rocq: `Original/Examples/simple_auth/SimpleAuth.v`.
-/

namespace StrandsLean.Original.SimpleAuth

open Node Bundle

/-! ## Protocol specification

Typically honest principals have a single trace quantified over parameters and payload
values. In general, however, a principal might execute more than one trace. For example,
the penetrator executes different possible traces. Even when we model APIs, we have a single
principal/device that implements a variety of functionalities each modeled by a different
trace. For this reason, we specify the protocol roles by providing, inductively, all the
possible traces they can execute. -/

/-! ### Protocol roles -/

/-- The initiator sends a fresh nonce `Na` as output and reads the expected answer
`⟪Na ⋅ A⟫_(SK A B)` from the responder. Since `Na : T` is an atomic term, it is coerced
into a term of type `𝔸` (Rocq writes `$Na`). `⊕` represents an output node and `⊖` an
input node, thus the corresponding trace is `[⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)]`
(Rocq `SA_initiator_strand`). -/
inductive SAInitiatorStrand (A B Na : T) : Strand → Prop
  /-- The initiator trace, for any strand identifier `i` (Rocq `SAS_Init`). -/
  | sasInit (i : ℕ) : SAInitiatorStrand A B Na (i, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)])

/-- The responder receives `A ⋅ B ⋅ Na` and answers with `⟪Na ⋅ A⟫_(SK A B)`
(Rocq `SA_responder_strand`). -/
inductive SAResponderStrand (A B Na : T) : Strand → Prop
  /-- The responder trace, for any strand identifier `i` (Rocq `SAS_Resp`). -/
  | sasResp (i : ℕ) : SAResponderStrand A B Na (i, [⊖ A ⋅ B ⋅ Na, ⊕ ⟪Na ⋅ A⟫_(SK A B)])

/-- The penetrator knows every key except the shared key `SK A B` (Rocq `K__P_AB`). -/
def KP_AB (A B : T) (k : K) : Prop := k ≠ SK A B

/-- The strand space of the protocol: penetrator strands for the penetrator keys `KP`,
and initiator and responder strands for any parameters (Rocq `SA_StrandSpace`). -/
inductive SAStrandSpace (KP : K → Prop) : Strand → Prop
  /-- Penetrator strands (Rocq `SASS_Pen`). -/
  | sassPen (s : Strand) : PenetratorStrand KP s → SAStrandSpace KP s
  /-- Initiator strands (Rocq `SASS_Init`). -/
  | sassInit (A B Na : T) (s : Strand) : SAInitiatorStrand A B Na s → SAStrandSpace KP s
  /-- Responder strands (Rocq `SASS_Resp`). -/
  | sassResp (A B Na : T) (s : Strand) : SAResponderStrand A B Na s → SAStrandSpace KP s

/-- No symmetric key `SK U U'`, for any `U` and `U'`, ever originates on regular strands,
i.e., neither the initiator nor the responder send symmetric keys as protocol messages. -/
theorem SK_AB_never_originates_regular {C : Bundle Strand} {KP : K → Prop}
    (hC : StrandspaceBundle C (SAStrandSpace KP)) (U U' : T) :
    NeverOriginatesRegular KP (SK U U') C := by
  intro ⟨s, j⟩ hn horig
  cases hC.2 _ hn with
  | sassPen _ hpen => exact hpen
  | sassInit A B Na _ hini =>
    -- the trace is now concrete: the origination of `SK U U'` is a minimal positive
    -- position of the trace containing it, and there is none
    cases hini
    have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt
  | sassResp A B Na _ hres =>
    cases hres
    have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt

/-- Given the definition of `KP_AB`, we can also (trivially) prove that the attacker has
no knowledge of the session key. -/
theorem SK_AB_npen (A B : T) : ¬ PenetratorKey (KP_AB A B) (SK A B) := by
  simp [PenetratorKey, KP_AB]

/-! ## Proof of security

We now prove unilateral authentication properties of the protocol from the initiator
perspective: `s` is an initiator strand with parameters `A`, `B`, `Na`, all of whose nodes
are in the bundle `C` of the strand space. -/

section SimpleAuthSecurity

variable {s : Strand} {C : Bundle Strand} {A B Na : T}
variable (hinit : SAInitiatorStrand A B Na s) (hsC : IsStrandOf s C)
  (hC : StrandspaceBundle C (SAStrandSpace (KP_AB A B)))

/-! Some facts, for easier use of `hC`. -/

include hC in
/-- `C` is a bundle. -/
theorem C_is_bundle : IsBundle C := hC.1

include hC in
/-- Every strand of `C` is in the strand space. -/
theorem C_is_SA : ∀ n ∈ C, SAStrandSpace (KP_AB A B) n.strand := hC.2

/-! ### Non-injective agreement

The first security property states that the initiator is guaranteed that the responder ran
the protocol and agreed on parameters `A`, `B` and `Na`. Formally:
```
∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C
```
The proof revolves around showing that only the responder, with parameters `A`, `B` and
`Na`, can generate the expected ciphertext `⟪Na ⋅ A⟫_(SK A B)` that we note `c` in the
following.

We now define the set of nodes belonging to bundle `C` that have `c` as subterm. First, we
define a predicate `Ncp` on terms that checks if `c ⊏ t`, and we prove it decidable. Then
we instantiate `nodesWith`, `N_iff_inC_p` and `minimal_N_then_mpt` from `MinimalMPT.lean`
in order to respectively define
* `nc`: the set of nodes whose term satisfies `Ncp`;
* `Nc_iff_inC_Ncp`: the logical characterization of nodes belonging to `nc`, i.e.,
  `n ∈ C ∧ Ncp (unsTerm n)`;
* `minimal_Nc_then_mpt`: a lemma that characterizes the minimal elements of `nc` as a
  `Prop`. -/

variable (A B Na) in
/-- The term `t` contains `c = ⟪Na ⋅ A⟫_(SK A B)` (Rocq `Ncp`). -/
def Ncp (t : 𝔸) : Prop := ⟪Na ⋅ A⟫_(SK A B) ⊏ t

/-- `Ncp` is decidable (Rocq `Ncp_dec`). -/
instance : DecidablePred (Ncp A B Na) := fun t ↦ inferInstanceAs (Decidable (_ ⊏ t))

variable (C A B Na) in
/-- The nodes of `C` whose term contains `c` (Rocq `Nc`). -/
abbrev nc : List (Node Strand) := nodesWith (Ncp A B Na) C

/-- Membership in `nc` (Rocq `Nc_iff_inC_Ncp`). -/
theorem Nc_iff_inC_Ncp {n : Node Strand} :
    n ∈ nc C A B Na ↔ n ∈ C ∧ Ncp A B Na (unsTerm n) :=
  N_iff_inC_p

include hC in
/-- A minimal node of `nc` is the minimal positive node of its trace containing `c`
(Rocq `minimal_Nc_then_mpt`). -/
theorem minimal_Nc_then_mpt {α : List (SignedTerm 𝔸)} {n : Node Strand}
    (htr : α = tr n.strand) (hin : n ∈ nc C A B Na)
    (hmin : IsMinimal (BundleLe C.edges) n (nc C A B Na)) : Mpt n α.length α (Ncp A B Na) :=
  minimal_N_then_mpt (C_is_bundle hC) htr hin hmin

include hinit hsC in
/-- `nc` is not empty. This trivially comes from the fact that the term of the second node
of the initiator strand is indeed equal to `c`. -/
theorem Nc_non_empty : nc C A B Na ≠ [] := by
  cases hinit with
  | sasInit i =>
    refine List.ne_nil_of_mem (a := ⟨(i, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)]), 1⟩) ?_
    rw [Nc_iff_inC_Ncp]
    exact ⟨hsC _ rfl (by simp), by unfold Ncp; simplify_term⟩

include hinit hsC hC in
/-- **Non-injective agreement.** The proof is based on lemma `exists_minimal_bundle`
stating that each nonempty subset of nodes has a minimal element with respect to the
`BundleLe` (`⪯`) relation. We apply the lemma to `nc`. This minimal node is, intuitively,
the one that performs the encryption in `c`. We reason by cases and we prove that this
minimal node can lie neither on a penetrator nor on an initiator strand. It lies instead
on a responder strand whose parameters can be proved to be exactly `A`, `B` and `Na`, as
required by the agreement property. Notice, in fact, that `c` contains `A`, `Na` in the
payload and `B`, implicitly, in the key `SK A B`. -/
theorem noninjective_agreement : ∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C := by
  obtain ⟨m, hin, hmin⟩ := exists_minimal_bundle (C_is_bundle hC) (Nc_non_empty hinit hsC)
  obtain ⟨hinC, -⟩ := Nc_iff_inC_Ncp.mp hin
  obtain ⟨sm, j⟩ := m
  cases C_is_SA hC _ hinC with
  /- _Penetrator case_: we now use `minimal_Nc_then_mpt`, which characterizes the minimal
  element of `nc` by a `Prop` covering all the possible cases, one per index of the
  (now concrete) trace.

  For example, for the first case, which is the output of an atomic term `t`, written
  `[⊕ t]`, we obtain (up to trivial `if`s on indices) `c ⊏ t ∧ (⊕ t).IsPositive ∧
  m.index = 0`, stating that `c ⊏ t`, which is clearly false since `c` is a ciphertext
  and `t` a text.

  In other cases the `Prop` is more complicated. For example, for pair generation
  `[⊖ g, ⊖ h, ⊕ g ⋅ h]` we obtain a disjunction over the three positions of the trace,
  whose last disjunct is
  `¬ c ⊏ g ∧ ¬ c ⊏ h ∧ (c = g ⋅ h ∨ c ⊏ g ∨ c ⊏ h) ∧ (⊕ g ⋅ h).IsPositive ∧ m.index = 2`,
  which is less trivial to analyze by hand.

  The `simplify_prop` tactic eliminates all cases except the interesting one, i.e., the
  encryption case `[⊖ SK A B, ⊖ Na ⋅ A, ⊕ c]`. -/
  | sassPen _ hpen =>
    cases hpen with
    | ptE k h i =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, Ncp, strands_simp] at hmpt
      simplify_prop in hmpt
      -- the key-reception node of the encryption strand is in `C`
      have hnode : ⟨_, 0⟩ ∈ C :=
        index_lt_strand_implies_is_node_of (C_is_bundle hC) (n' := ⟨_, 2⟩) Nat.zero_lt_two
          rfl hinC
      -- we eliminate this case by exploiting the fact that the penetrator can never
      -- learn a secure symmetric key
      exact absurd rfl <| penetrator_never_learn_secure_encryption_key (C_is_bundle hC)
        (KP_AB A B) _ _ _ _ (SK_AB_never_originates_regular hC A B) (.ptE _ _ _) rfl hnode
        (SK_AB_npen A B)
    | _ =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, Ncp, strands_simp] at hmpt
      simplify_prop in hmpt
  -- _Initiator case_: this is trivially solved by the `simplify_prop` tactic
  | sassInit A' B' Na' _ hini =>
    cases hini
    have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, Ncp, strands_simp] at hmpt
    simplify_prop in hmpt
  -- _Responder case_
  | sassResp A' B' Na' _ hres =>
    cases hres
    have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, Ncp, strands_simp] at hmpt
    simplify_prop in hmpt
    -- Here we have two cases depending on whether `A` and `B` are equal or not (from
    -- `SK A B = SK A' B'`). Both cases are solved trivially as they provide a valid
    -- binding for the protocol parameters.
    all_goals exact ⟨_, .sasResp _, last_node_implies_is_strand_of (C_is_bundle hC) rfl hinC⟩

/-! ### Injective agreement

The second security property additionally states that each responder session corresponds
to a different initiator session, i.e., that authentication is injective and cannot be
reused in a replay attack. This property only holds if `Na` is freshly generated which, in
the strand spaces model, is captured by unique origination as defined in the S&P paper. In
StrandsLean (as in StrandsRocq) this property is split in two parts and localized to a
bundle. Typically we only require the relevant one, `OriginatesAtMostOnceIn C`, which tells
that a given term cannot originate twice in bundle `C`, i.e., is fresh. The actual
origination does not matter for injectivity. Formally:
```
OriginatesAtMostOnceIn C Na →
  (∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C) ∧
  ∀ s'', IsStrandOf s'' C → SAInitiatorStrand A B Na s'' → s'' = s
```
We first prove injectivity alone, i.e., if `Na` originates at most once in `C` then there
is a unique initiator trace agreeing on `Na`. This is fairly trivial and the proof just
applies the definition of `OriginatesAtMostOnceIn C`. -/

include hinit hsC in
/-- **Injectivity.** If `Na` originates at most once in `C`, every initiator strand of `C`
using nonce `Na` (with any parameters `U`, `U'`) is `s`. -/
theorem injectivity (huorig : OriginatesAtMostOnceIn C (Na : 𝔸)) (U U' : T) (s' : Strand)
    (hs' : IsStrandOf s' C) (hini' : SAInitiatorStrand U U' Na s') : s' = s := by
  -- `Na` originates on the first node of both initiator strands ...
  have horig : Originates (Na : 𝔸) ⟨s, 0⟩ := by
    cases hinit; exact mpti_then_originates (by simp [Mpti, SignedTerm.IsPositive])
  have horig' : Originates (Na : 𝔸) ⟨s', 0⟩ := by
    cases hini'; exact mpti_then_originates (by simp [Mpti, SignedTerm.IsPositive])
  -- ... which are both nodes of `C`, hence they coincide
  have hnode : ⟨s, 0⟩ ∈ C := hsC _ rfl (by cases hinit; simp)
  have hnode' : ⟨s', 0⟩ ∈ C := hs' _ rfl (by cases hini'; simp)
  exact congrArg Node.strand (huorig _ _ hnode' hnode horig' horig)

include hinit hsC hC in
/-- **Injective agreement**, a corollary of `noninjective_agreement` and `injectivity`. -/
theorem injective_agreement (huniq : OriginatesAtMostOnceIn C (Na : 𝔸)) :
    (∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C) ∧
      ∀ s'', IsStrandOf s'' C → SAInitiatorStrand A B Na s'' → s'' = s :=
  ⟨noninjective_agreement hinit hsC hC, injectivity hinit hsC huniq A B⟩

end SimpleAuthSecurity

/-! ## Sanity check: an honest run

We exhibit an honest protocol execution as a sanity check: the protocol executes and
satisfies all of the assumptions of the security lemmas. -/

namespace SimpleAuthSanity

/-- The initiator `A` (Rocq notation `A := Text 0`). -/
abbrev A : T := .text 0
/-- The responder `B` (Rocq notation `B := Text 1`). -/
abbrev B : T := .text 1
/-- The nonce `Na` (Rocq notation `Na := Text 2`). -/
abbrev Na : T := .text 2

/-- The initiator strand of the honest run. -/
abbrev s_ini : Strand := (0, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)])
/-- The responder strand of the honest run. -/
abbrev s_res : Strand := (1, [⊖ A ⋅ B ⋅ Na, ⊕ ⟪Na ⋅ A⟫_(SK A B)])

/-- A single honest session: `A` sends its name, `B`'s name and the nonce, `B` answers with
the nonce encrypted under the shared key. The three lists are reversed because each
`IndBundle` constructor conses onto their heads, so they are written in reverse
construction order. -/
def C : Bundle Strand where
  nodes := [⟨s_ini, 0⟩, ⟨s_res, 0⟩, ⟨s_res, 1⟩, ⟨s_ini, 1⟩].reverse
  intra := [(⟨s_res, 0⟩, ⟨s_res, 1⟩), (⟨s_ini, 0⟩, ⟨s_ini, 1⟩)].reverse
  inter := [(⟨s_ini, 0⟩, ⟨s_res, 0⟩),   -- A → B : A ⋅ B ⋅ Na
            (⟨s_res, 1⟩, ⟨s_ini, 1⟩)    -- B → A : ⟪Na ⋅ A⟫_(SK A B)
            ].reverse

/-- The initiator strand is a legitimate role of the protocol. -/
theorem s_ini_SA : SAInitiatorStrand A B Na s_ini := by solve_role

/-- The responder strand is a legitimate role of the protocol. -/
theorem s_res_SA : SAResponderStrand A B Na s_res := by solve_role

/-- `C` is a bundle and every strand of `C` belongs to the strand space, so nothing in it is
outside the protocol or the penetrator model. Together: `C` is a valid execution of
SimpleAuth. -/
theorem C_is_strandspace_bundle : StrandspaceBundle C (SAStrandSpace (KP_AB A B)) := by
  solve_strandspace_bundle using [s_ini_SA, s_res_SA]

/-- `s_ini` is a strand of `C`. This is the initiator point of view in the security
lemma. -/
theorem s_ini_strand_C : IsStrandOf s_ini C := by solve_is_strand_of

/-- `Na` is originated at most once (in fact exactly once, in `s_ini`). -/
theorem C_Na_at_most_once : OriginatesAtMostOnceIn C (Na : 𝔸) := by solve_at_most_once_in

/-- The conclusion is what we already know by construction since we have exactly one
initiator and one responder in `C`. So, the important part is that the term typechecks,
which is possible only if the four hypotheses of `injective_agreement` hold at once, i.e.,
the guarantee is not vacuous. -/
theorem injective_agreement_sanity :
    (∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C) ∧
      ∀ s'', IsStrandOf s'' C → SAInitiatorStrand A B Na s'' → s'' = s_ini :=
  injective_agreement s_ini_SA s_ini_strand_C C_is_strandspace_bundle C_Na_at_most_once

end SimpleAuthSanity

/-! ## Sanity check: a replay attack

We exhibit an attack as a second sanity check: the guarantee fails exactly when its
freshness hypothesis does, so the hypothesis is not decoration. -/

namespace SimpleAuthReplay

/-- The initiator `A` (Rocq notation `A := Text 0`). -/
abbrev A : T := .text 0
/-- The responder `B` (Rocq notation `B := Text 1`). -/
abbrev B : T := .text 1
/-- The nonce `Na` (Rocq notation `Na := Text 2`). -/
abbrev Na : T := .text 2

/-- The responder strand. -/
abbrev s_res : Strand := (1, [⊖ A ⋅ B ⋅ Na, ⊕ ⟪Na ⋅ A⟫_(SK A B)])
/-- The first initiator session. -/
abbrev s_ini1 : Strand := (0, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)])
/-- The second initiator session, with the same nonce. -/
abbrev s_ini2 : Strand := (2, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)])
/-- The replay attack: the penetrator tees the answer of `B`. -/
abbrev s_pen : Strand :=
  (3, [⊖ ⟪Na ⋅ A⟫_(SK A B), ⊕ ⟪Na ⋅ A⟫_(SK A B), ⊕ ⟪Na ⋅ A⟫_(SK A B)])

/-- `A` opens two sessions with the same nonce, `B` answers once, and the penetrator tees
the answer to both. -/
def C' : Bundle Strand where
  nodes := [⟨s_ini1, 0⟩, ⟨s_res, 0⟩, ⟨s_res, 1⟩, ⟨s_pen, 0⟩, ⟨s_pen, 1⟩, ⟨s_pen, 2⟩,
    ⟨s_ini1, 1⟩,
    ⟨s_ini2, 0⟩,  -- the message of `A.2` is ignored, nobody receives it
    ⟨s_ini2, 1⟩].reverse
  intra := [(⟨s_res, 0⟩, ⟨s_res, 1⟩), (⟨s_pen, 0⟩, ⟨s_pen, 1⟩), (⟨s_pen, 1⟩, ⟨s_pen, 2⟩),
    (⟨s_ini1, 0⟩, ⟨s_ini1, 1⟩), (⟨s_ini2, 0⟩, ⟨s_ini2, 1⟩)].reverse
  inter := [(⟨s_ini1, 0⟩, ⟨s_res, 0⟩),   -- A.1 → B   : A ⋅ B ⋅ Na
            (⟨s_res, 1⟩, ⟨s_pen, 0⟩),    -- B   → P   : ⟪Na ⋅ A⟫_(SK A B)
            (⟨s_pen, 1⟩, ⟨s_ini1, 1⟩),   -- P   → A.1 : ⟪Na ⋅ A⟫_(SK A B)
            (⟨s_pen, 2⟩, ⟨s_ini2, 1⟩)    -- P   → A.2 : ⟪Na ⋅ A⟫_(SK A B)
            ].reverse

/-- Nothing here breaks the rules: `C'` is a bundle and every strand of it, the
penetrator's included, belongs to the strand space. -/
theorem C'_is_strandspace_bundle : StrandspaceBundle C' (SAStrandSpace (KP_AB A B)) := by
  solve_strandspace_bundle

/-- The first initiator session is a strand of `C'`. -/
theorem s_ini1_strand_C' : IsStrandOf s_ini1 C' := by solve_is_strand_of

/-- The second initiator session is a strand of `C'`. -/
theorem s_ini2_strand_C' : IsStrandOf s_ini2 C' := by solve_is_strand_of

/-- `B` ran once: any responder strand of `C'` is `s_res`. -/
theorem one_responder_only :
    ∀ s, IsStrandOf s C' → SAResponderStrand A B Na s → s = s_res := by
  solve_unique_strand

/-- The hypothesis that fails: `Na` originates twice, once per initiator session. -/
theorem Na_not_at_most_once : ¬ OriginatesAtMostOnceIn C' (Na : 𝔸) := by
  refute_at_most_once_in ⟨s_ini1, 0⟩ ⟨s_ini2, 0⟩

/-- And the conjunct that freshness protects does fail: the initiator session is not
unique. Compare `injective_agreement_sanity`, where the same conjunct holds because `Na`
originates once. -/
theorem injectivity_fails :
    ¬ ∀ s'', IsStrandOf s'' C' → SAInitiatorStrand A B Na s'' → s'' = s_ini1 := by
  intro h
  have := h s_ini2 s_ini2_strand_C' (.sasInit 2)
  simp at this

end SimpleAuthReplay

end StrandsLean.Original.SimpleAuth
