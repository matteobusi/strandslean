/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/simple_auth/SimpleAuthFlawed.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances
public import StrandsLean.Original.Instances.Penetrator

@[expose] public section

/-!
# Example: a FLAWED simple unilateral authentication protocol

NOTE: This is a FLAWED variant of `SimpleAuth.lean` with no identifier in the payload.
```
A → B :  A ⋅ B ⋅ Na
B → A :  ⟪Na⟫_(SK A B)
```
The proof of non-injective agreement of `SimpleAuth.lean` fails here: the ciphertext
`⟪Na⟫_(SK A B)` may have been produced by `A` itself, acting as a responder for `B`
(a reflection attack). We prove what remains true, and exhibit the attack.

## Main definitions

* `SAInitiatorStrand A B Na`, `SAResponderStrand A B Na`: the two protocol roles
  (Rocq `SA_initiator_strand`, `SA_responder_strand`).
* `KP_AB A B`: the keys known to the penetrator: all but `SK A B` (Rocq `K__P_AB`).
* `SAStrandSpace KP`: the strand space, i.e. penetrator, initiator and responder strands
  (Rocq `SA_StrandSpace`).
* `Ncp A B Na`, `nc C A B Na`: the property "contains `⟪Na⟫_(SK A B)`" and the set
  of nodes of `C` satisfying it (Rocq `Ncp`, `Nc`).

## Main statements

* `SK_AB_never_originates_regular`: honest principals never send shared keys.
* `noninjective_agreement_weak`: if the initiator completes, a responder with parameters
  `A`, `B` or `B`, `A` ran the protocol; `noninjective_agreement_of_eq`: hence agreement
  holds when `A = B`.
* `C'_is_strandspace_bundle`, `no_responder_for_B`: the reflection attack, a bundle where
  the initiator completes but `B` never runs.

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
* Rocq states `noninjective_agreement` and then `Abort`s its proof, after showing that the
  only stuck case is the reflection (closing it with `give_up` under `A = B`). Lean has no
  `Abort` for a declaration that is kept, so we state and prove instead the weakest true
  version, `noninjective_agreement_weak`, whose second disjunct is exactly the stuck case,
  and its corollary `noninjective_agreement_of_eq` for `A = B`. Both are new names.

## References

* CSF 2025 paper on StrandsRocq, Section IV (flawed variant of the running example).
* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998 (the "S&P paper").
* Rocq: `Original/Examples/simple_auth/SimpleAuthFlawed.v`.
-/

namespace StrandsLean.Original.SimpleAuthFlawed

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
`⟪Na⟫_(SK A B)` from the responder. Since `Na : T` is an atomic term, it is coerced
into a term of type `𝔸` (Rocq writes `$Na`). `⊕` represents an output node and `⊖` an
input node, thus the corresponding trace is `[⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na⟫_(SK A B)]`
(Rocq `SA_initiator_strand`). -/
inductive SAInitiatorStrand (A B Na : T) : Strand → Prop
  /-- The initiator trace, for any strand identifier `i` (Rocq `SAS_Init`). -/
  | sasInit (i : ℕ) : SAInitiatorStrand A B Na (i, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na⟫_(SK A B)])

/-- The responder receives `A ⋅ B ⋅ Na` and answers with `⟪Na⟫_(SK A B)`
(Rocq `SA_responder_strand`). -/
inductive SAResponderStrand (A B Na : T) : Strand → Prop
  /-- The responder trace, for any strand identifier `i` (Rocq `SAS_Resp`). -/
  | sasResp (i : ℕ) : SAResponderStrand A B Na (i, [⊖ A ⋅ B ⋅ Na, ⊕ ⟪Na⟫_(SK A B)])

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
As in `SimpleAuth.lean`, the proof attempt revolves around showing that only the responder
can generate the expected ciphertext `⟪Na⟫_(SK A B)` that we note `c` in the following.
Here, however, `c` does not determine the roles of `A` and `B`, and the property fails.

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
/-- The term `t` contains `c = ⟪Na⟫_(SK A B)` (Rocq `Ncp`). -/
def Ncp (t : 𝔸) : Prop := ⟪Na⟫_(SK A B) ⊏ t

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
    refine List.ne_nil_of_mem (a := ⟨(i, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na⟫_(SK A B)]), 1⟩) ?_
    rw [Nc_iff_inC_Ncp]
    exact ⟨hsC _ rfl (by simp), by unfold Ncp; simplify_term⟩

include hinit hsC hC in
/-- **Weak non-injective agreement** (new, replaces the aborted Rocq
`noninjective_agreement`). The proof follows that of `SimpleAuth.noninjective_agreement`:
the minimal node of `nc` can lie neither on a penetrator nor on an initiator strand, so it
lies on a responder strand. But since `c` mentions neither `A` nor `B` in the payload, the
parameters of the responder are only known up to the symmetry of `SK A B`: we get a
responder `A`, `B` (the expected one) or `B`, `A`. -/
theorem noninjective_agreement_weak :
    ∃ s', (SAResponderStrand A B Na s' ∨ SAResponderStrand B A Na s') ∧ IsStrandOf s' C := by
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
  encryption case `[⊖ SK A B, ⊖ Na, ⊕ c]`. -/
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
    /- `simplify_prop` derives `Na' = Na` and `SK A' B' = SK A B`, i.e. either `A' = A`
    and `B' = B`, or `A' = B` and `B' = A`. In the second case, we encounter
    `SAResponderStrand B A Na` with trace `[⊖ B ⋅ A ⋅ Na, ⊕ ⟪Na⟫_(SK B A)]`, indicating a
    well-known reflection attack where `⟪Na⟫_(SK A B)` is generated by `A` itself acting as
    the responder. Proving the expected agreement `SAResponderStrand A B Na`, with `A` and
    `B` swapped, is not possible, unless we are in the specific scenario where `A = B`. In
    this particular case, `A` is persuaded to communicate with `A`, which holds true even
    if the attacker reflects messages between two distinct sessions (see
    `noninjective_agreement_of_eq`). Rocq aborts the proof here: this is the weak
    conclusion we can draw. -/
    all_goals first
      | exact ⟨_, .inl (.sasResp _), last_node_implies_is_strand_of (C_is_bundle hC) rfl hinC⟩
      | exact ⟨_, .inr (.sasResp _), last_node_implies_is_strand_of (C_is_bundle hC) rfl hinC⟩

include hinit hsC hC in
/-- When `A = B`, the reflection is harmless and non-injective agreement holds (new: Rocq
shows it inside the aborted proof, closing the reflection case with `A = B` given up). -/
theorem noninjective_agreement_of_eq (hAB : A = B) :
    ∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C := by
  subst hAB
  obtain ⟨s', hres | hres, hs'⟩ := noninjective_agreement_weak hinit hsC hC <;>
    exact ⟨s', hres, hs'⟩

end SimpleAuthSecurity

/-! ## The reflection attack

We exhibit the reflection attack the weak agreement above runs into: `A` speaks to itself
believing it speaks to `B`, and the penetrator uses it as an encryption oracle. No strand
of `B` occurs in the bundle at all. -/

namespace SimpleAuthReflection

/-- The initiator `A` (Rocq notation `A := Text 0`). -/
abbrev A : T := .text 0
/-- The intended responder `B` (Rocq notation `B := Text 1`). -/
abbrev B : T := .text 1
/-- The nonce `Na` (Rocq notation `Na := Text 2`). -/
abbrev Na : T := .text 2

/-- The initiator strand of `A`, towards `B`. -/
abbrev s_ini : Strand := (0, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na⟫_(SK A B)])
/-- `A` again, answering a request it believes comes from `B`. -/
abbrev s_res : Strand := (1, [⊖ B ⋅ A ⋅ Na, ⊕ ⟪Na⟫_(SK B A)])
/-- The penetrator only reorders the names, which needs no key: separation of the first
message. -/
abbrev s_sep1 : Strand := (2, [⊖ A ⋅ B ⋅ Na, ⊕ A ⋅ B, ⊕ Na])
/-- Separation of the names. -/
abbrev s_sep2 : Strand := (3, [⊖ A ⋅ B, ⊕ A, ⊕ B])
/-- Concatenation of the swapped names. -/
abbrev s_cat1 : Strand := (4, [⊖ B, ⊖ A, ⊕ B ⋅ A])
/-- Concatenation of the swapped names with the nonce. -/
abbrev s_cat2 : Strand := (5, [⊖ B ⋅ A, ⊖ Na, ⊕ B ⋅ A ⋅ Na])

/-- The reflection attack: the penetrator swaps the names in the first message of `A` and
sends it back to `A`, whose answer is exactly what `A` waits for. -/
def C' : Bundle Strand where
  nodes := [⟨s_ini, 0⟩,
    ⟨s_sep1, 0⟩, ⟨s_sep1, 1⟩, ⟨s_sep1, 2⟩,
    ⟨s_sep2, 0⟩, ⟨s_sep2, 1⟩, ⟨s_sep2, 2⟩,
    ⟨s_cat1, 0⟩, ⟨s_cat1, 1⟩, ⟨s_cat1, 2⟩,
    ⟨s_cat2, 0⟩, ⟨s_cat2, 1⟩, ⟨s_cat2, 2⟩,
    ⟨s_res, 0⟩, ⟨s_res, 1⟩,
    ⟨s_ini, 1⟩].reverse
  intra := [(⟨s_sep1, 0⟩, ⟨s_sep1, 1⟩), (⟨s_sep1, 1⟩, ⟨s_sep1, 2⟩),
    (⟨s_sep2, 0⟩, ⟨s_sep2, 1⟩), (⟨s_sep2, 1⟩, ⟨s_sep2, 2⟩),
    (⟨s_cat1, 0⟩, ⟨s_cat1, 1⟩), (⟨s_cat1, 1⟩, ⟨s_cat1, 2⟩),
    (⟨s_cat2, 0⟩, ⟨s_cat2, 1⟩), (⟨s_cat2, 1⟩, ⟨s_cat2, 2⟩),
    (⟨s_res, 0⟩, ⟨s_res, 1⟩),
    (⟨s_ini, 0⟩, ⟨s_ini, 1⟩)].reverse
  inter := [(⟨s_ini, 0⟩, ⟨s_sep1, 0⟩),    -- A → P : A ⋅ B ⋅ Na
            (⟨s_sep1, 1⟩, ⟨s_sep2, 0⟩),   -- P → P : A ⋅ B
            (⟨s_sep2, 2⟩, ⟨s_cat1, 0⟩),   -- P → P : B
            (⟨s_sep2, 1⟩, ⟨s_cat1, 1⟩),   -- P → P : A
            (⟨s_cat1, 2⟩, ⟨s_cat2, 0⟩),   -- P → P : B ⋅ A
            (⟨s_sep1, 2⟩, ⟨s_cat2, 1⟩),   -- P → P : Na
            (⟨s_cat2, 2⟩, ⟨s_res, 0⟩),    -- P → A : B ⋅ A ⋅ Na
            (⟨s_res, 1⟩, ⟨s_ini, 1⟩)      -- A → A : ⟪Na⟫_(SK A B)
            ].reverse

/-- `C'` is a bundle of the strand space: nothing in the attack breaks the rules. -/
theorem C'_is_strandspace_bundle : StrandspaceBundle C' (SAStrandSpace (KP_AB A B)) := by
  solve_strandspace_bundle

/-- The initiator strand is a strand of `C'`. -/
theorem s_ini_strand_C' : IsStrandOf s_ini C' := by solve_is_strand_of

/-- The responder strand of `A` is a strand of `C'`. -/
theorem s_res_strand_C' : IsStrandOf s_res C' := by solve_is_strand_of

/-- `A` runs both roles: initiator towards `B`, and responder for `B`. -/
theorem A_plays_both_roles :
    (SAInitiatorStrand A B Na s_ini ∧ IsStrandOf s_ini C') ∧
      (SAResponderStrand B A Na s_res ∧ IsStrandOf s_res C') :=
  ⟨⟨.sasInit _, s_ini_strand_C'⟩, ⟨.sasResp _, s_res_strand_C'⟩⟩

/-- The oracle step: what `A` answers is exactly what `A` is waiting for. This holds
because `SK A B = SK B A`. -/
theorem the_answer_is_the_challenge :
    unsTerm (⟨s_res, 1⟩ : Node Strand) = unsTerm (⟨s_ini, 1⟩ : Node Strand) := by
  decide

/-- And `B` is absent: no responder strand of `C'` has `B` answering `A`, so the agreement
the initiator expects does not hold here. -/
theorem no_responder_for_B : ¬ ∃ s, SAResponderStrand A B Na s ∧ IsStrandOf s C' := by
  solve_no_strand

end SimpleAuthReflection

end StrandsLean.Original.SimpleAuthFlawed
