/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/simple_auth/SimpleAuthDual.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances
public import StrandsLean.Original.Instances.Penetrator

@[expose] public section

/-!
# Example: the dual of the simple unilateral authentication protocol

This protocol is the "dual" of `SimpleAuth.lean`: it sends `Na` and `A` encrypted and
expects `Na` in the clear. This version does not send `B` in the clear in the first
message. This allows us to use the same proof technique used in the original strand space
paper.
```
A → B :  ⟪Na ⋅ A⟫_(SK A B)
B → A :  Na
```

## Main definitions

* `SAInitiatorStrand A B Na`, `SAResponderStrand A B Na`, `KP_AB A B`, `SAStrandSpace KP`:
  roles, penetrator keys and strand space, as in `SimpleAuth.lean`.
* `Ncp A B Na`: `Na` occurs in a term outside of the ciphertext `c = ⟪Na ⋅ A⟫_(SK A B)`;
  `nc C A B Na` is the set of nodes of `C` satisfying it (Rocq `Ncp`, `Nc`).

## Main statements

* `pair_not_regular_Ncp_r`: regular strands never build pairs one of whose components
  contains `c`.
* `noninjective_agreement`, `injectivity`, `injective_agreement`: if `Na` is fresh, the
  initiator agrees with a responder, injectively.
* `SimpleAuthDualSanity.injective_agreement_sanity`: an honest run.
* `SimpleAuthDualImpersonation`: without freshness, the penetrator answers for `B`.

## Implementation notes

* As in the S&P paper, `Ncp` is a conjunction `p1 t ∧ p2 t` with `p1 t := Na ⊏ t` and
  `p2 t := ¬ c ⊏ t`: it is `P1AndP2 p1 p2` of `Penetrator.lean`, and `nc` is
  `np1AndP2 p1 p2 C`, so that the lemmas `penetrator_pair_not_minimal_g`/`_h` apply to it
  directly.
* `Na_originates_s_0` is a new helper factoring the origination argument the Rocq proof
  repeats in several cases.
* See `SimpleAuth.lean` for the translation of the section hypotheses and tactics. The
  pairing notation `⋅` is left-associative, as in Rocq.

## References

* CSF 2025 paper on StrandsRocq, Section IV.
* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998 (the "S&P paper").
* Rocq: `Original/Examples/simple_auth/SimpleAuthDual.v`.
-/

namespace StrandsLean.Original.SimpleAuthDual

open Node Bundle

/-! ## Protocol specification and roles -/

/-- The initiator sends `⟪Na ⋅ A⟫_(SK A B)` and expects `Na` back
(Rocq `SA_initiator_strand`). -/
inductive SAInitiatorStrand (A B Na : T) : Strand → Prop
  /-- The initiator trace (Rocq `SAS_Init`). -/
  | sasInit (i : ℕ) : SAInitiatorStrand A B Na (i, [⊕ ⟪Na ⋅ A⟫_(SK A B), ⊖ Na])

/-- The responder decrypts `⟪Na ⋅ A⟫_(SK A B)` and answers `Na`
(Rocq `SA_responder_strand`). -/
inductive SAResponderStrand (A B Na : T) : Strand → Prop
  /-- The responder trace (Rocq `SAS_Resp`). -/
  | sasResp (i : ℕ) : SAResponderStrand A B Na (i, [⊖ ⟪Na ⋅ A⟫_(SK A B), ⊕ Na])

/-- The penetrator knows every key except the shared key `SK A B` (Rocq `K__P_AB`). -/
def KP_AB (A B : T) (k : K) : Prop := k ≠ SK A B

/-- The strand space of the protocol (Rocq `SA_StrandSpace`). -/
inductive SAStrandSpace (KP : K → Prop) : Strand → Prop
  /-- Penetrator strands (Rocq `SASS_Pen`). -/
  | sassPen (s : Strand) : PenetratorStrand KP s → SAStrandSpace KP s
  /-- Initiator strands (Rocq `SASS_Init`). -/
  | sassInit (A B Na : T) (s : Strand) : SAInitiatorStrand A B Na s → SAStrandSpace KP s
  /-- Responder strands (Rocq `SASS_Resp`). -/
  | sassResp (A B Na : T) (s : Strand) : SAResponderStrand A B Na s → SAStrandSpace KP s

/-- No symmetric key `SK U U'` ever originates on regular strands. -/
theorem SK_AB_never_originates_regular {C : Bundle Strand} {KP : K → Prop}
    (hC : StrandspaceBundle C (SAStrandSpace KP)) (U U' : T) :
    NeverOriginatesRegular KP (SK U U') C := by
  intro ⟨s, j⟩ hn horig
  cases hC.2 _ hn with
  | sassPen _ hpen => exact hpen
  | sassInit A B Na _ hini =>
    cases hini
    have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt
  | sassResp A B Na _ hres =>
    cases hres
    have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt

/-- The attacker has no knowledge of the session key. -/
theorem SK_AB_npen (A B : T) : ¬ PenetratorKey (KP_AB A B) (SK A B) := by
  simp [PenetratorKey, KP_AB]

/-! ## Proof of security

We now prove unilateral authentication properties of the protocol from the initiator
perspective. -/

section SimpleAuthDualSecurity

variable {s : Strand} {C : Bundle Strand} {A B Na : T}
variable (hinit : SAInitiatorStrand A B Na s) (hsC : IsStrandOf s C)
  (hC : StrandspaceBundle C (SAStrandSpace (KP_AB A B)))

include hC in
/-- `C` is a bundle. -/
theorem C_is_bundle : IsBundle C := hC.1

include hC in
/-- Every strand of `C` is in the strand space. -/
theorem C_is_SA : ∀ n ∈ C, SAStrandSpace (KP_AB A B) n.strand := hC.2

/-! ### Non-injective agreement

This technique is used in the original strand space paper: we consider the nodes where
`Na` occurs outside of the ciphertext `c = ⟪Na ⋅ A⟫_(SK A B)`. -/

variable (A B Na) in
/-- `Na` occurs in `t` but `c = ⟪Na ⋅ A⟫_(SK A B)` does not (Rocq `Ncp`). It is
`P1AndP2 p1 p2` with `p1 t := Na ⊏ t` and `p2 t := ¬ c ⊏ t`. -/
abbrev Ncp : 𝔸 → Prop := P1AndP2 (fun t ↦ (Na : 𝔸) ⊏ t) (fun t ↦ ¬ ⟪Na ⋅ A⟫_(SK A B) ⊏ t)

/-- `Ncp` is decidable (Rocq `Ncp_dec`). -/
instance : DecidablePred (Ncp A B Na) := fun t ↦
  inferInstanceAs (Decidable (_ ⊏ t ∧ ¬ _ ⊏ t))

variable (C A B Na) in
/-- The nodes of `C` satisfying `Ncp` (Rocq `Nc`). -/
abbrev nc : List (Node Strand) :=
  np1AndP2 (fun t ↦ (Na : 𝔸) ⊏ t) (fun t ↦ ¬ ⟪Na ⋅ A⟫_(SK A B) ⊏ t) C

/-- Membership in `nc` (Rocq `Nc_iff_inC_Ncp`). -/
theorem Nc_iff_inC_Ncp {n : Node Strand} :
    n ∈ nc C A B Na ↔ n ∈ C ∧ Ncp A B Na (unsTerm n) :=
  N_iff_inC_p

include hC in
/-- A minimal node of `nc` is the minimal positive node of its trace satisfying `Ncp`
(Rocq `minimal_Nc_then_mpt`). -/
theorem minimal_Nc_then_mpt {α : List (SignedTerm 𝔸)} {n : Node Strand}
    (htr : α = tr n.strand) (hin : n ∈ nc C A B Na)
    (hmin : IsMinimal (BundleLe C.edges) n (nc C A B Na)) : Mpt n α.length α (Ncp A B Na) :=
  minimal_N_then_mpt (C_is_bundle hC) htr hin hmin

include hinit hsC in
/-- `nc` is not empty: the last node of the initiator receives `Na` in the clear. -/
theorem Nc_non_empty : nc C A B Na ≠ [] := by
  cases hinit with
  | sasInit i =>
    refine List.ne_nil_of_mem (a := ⟨(i, [⊕ ⟪Na ⋅ A⟫_(SK A B), ⊖ Na]), 1⟩) ?_
    rw [Nc_iff_inC_Ncp]
    exact ⟨hsC _ rfl (by simp), by simp [P1AndP2, strands_simp]⟩

include hC in
/-- Regular strands never originate pairs `g ⋅ h` such that `c ⊏ h` or `c ⊏ g`.

This allows for eliminating the pair destruction case of the penetrator, basically because
the penetrator is the only one that might have generated the problematic pairs that contain
`c` in one element and `Na` in the other. These are problematic in general because we could
have cases such as `Ncp g`, `c ⊏ h` which imply `¬ Ncp (g ⋅ h)`.

Notice that this really depends on the protocol syntax and it has nothing to do with its
security. Protocols that violate this property cannot be proved using this technique. -/
theorem pair_not_regular_Ncp_r :
    PairNotRegularH (KP_AB A B) C (fun t ↦ ¬ ⟪Na ⋅ A⟫_(SK A B) ⊏ t) ∧
      PairNotRegularG (KP_AB A B) C (fun t ↦ ¬ ⟪Na ⋅ A⟫_(SK A B) ⊏ t) := by
  constructor <;>
  · intro g h n n' hp hin hmin
    obtain ⟨hnC, -, -⟩ := NWp_pair_iff_inC_NWp_pair.mp hin
    obtain ⟨sn, j⟩ := n
    -- a regular strand builds no such pair: the only pair it builds is `Na ⋅ A`
    cases C_is_SA hC _ hnC with
    | sassPen _ hpen => exact hpen
    | sassInit A' B' Na' _ hini =>
      cases hini
      have hmpt := minimal_NWp_pair_then_mpt (C_is_bundle hC) g h n' rfl hin hmin
      simp only [Mpt, Mpti, PPair, strands_simp] at hmpt
      simplify_prop in hmpt
      simplify_prop in hp
    | sassResp A' B' Na' _ hres =>
      cases hres
      have hmpt := minimal_NWp_pair_then_mpt (C_is_bundle hC) g h n' rfl hin hmin
      simp only [Mpt, Mpti, PPair, strands_simp] at hmpt
      simplify_prop in hmpt

include hinit hsC in
/-- `Na` originates on the first node of `s`, a node of `C` (new helper: Rocq repeats this
argument in each case). -/
theorem Na_originates_s_0 : ⟨s, 0⟩ ∈ C ∧ Originates (Na : 𝔸) ⟨s, 0⟩ := by
  cases hinit
  exact ⟨hsC _ rfl (by simp), index_0_positive_originates (by simplify_term)
    (by simp [Node.IsPositive, strands_simp]) rfl⟩

include hinit hsC hC in
/-- **Non-injective agreement**, if `Na` is fresh. -/
theorem noninjective_agreement (huniq : OriginatesAtMostOnceIn C (Na : 𝔸)) :
    ∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C := by
  obtain ⟨m, hin, hmin⟩ := exists_minimal_bundle (C_is_bundle hC) (Nc_non_empty hinit hsC)
  obtain ⟨hinC, -⟩ := Nc_iff_inC_Ncp.mp hin
  obtain ⟨sm, j⟩ := m
  cases C_is_SA hC _ hinC with
  -- _Penetrator case_
  | sassPen _ hpen =>
    cases hpen with
    | ptM t i =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, P1AndP2, strands_simp] at hmpt
      simplify_prop in hmpt
      -- the penetrator emits `Na`: this is a second origination of `Na`, besides `s`
      obtain ⟨hs0, horig⟩ := Na_originates_s_0 hinit hsC
      have := huniq _ _ hinC hs0 (index_0_positive_originates (by simplify_term)
        (by simp [Node.IsPositive, strands_simp]) rfl) horig
      cases hinit
      simp at this
    | ptS g h i =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, P1AndP2, strands_simp] at hmpt
      simplify_prop in hmpt
      -- pair case `g`: `g` satisfies `Ncp` but `c ⊏ h`, so the pair was built by the
      -- penetrator, which received `g` before
      · exact absurd hmin (penetrator_pair_not_minimal_g (C_is_bundle hC) g h _ (.ptS g h i)
          rfl hinC (by tauto) (pair_not_regular_Ncp_r hC).1)
      -- pair case `h`: symmetrically
      · exact absurd hmin (penetrator_pair_not_minimal_h (C_is_bundle hC) g h _ (.ptS g h i)
          rfl hinC (by tauto) (pair_not_regular_Ncp_r hC).2)
    | ptD k h i =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, P1AndP2, strands_simp] at hmpt
      simplify_prop in hmpt
      -- the penetrator decrypts `c`, hence uses `SK A B`
      have hk : SK A B = k := by tauto
      have hnode : ⟨_, 0⟩ ∈ C :=
        index_lt_strand_implies_is_node_of (C_is_bundle hC) (n' := ⟨_, 2⟩) Nat.zero_lt_two
          rfl hinC
      -- we eliminate this case by exploiting the fact that the penetrator can never learn a
      -- secure symmetric key (`SK A B` is its own inverse)
      exact absurd hk.symm <| penetrator_never_learn_secure_decryption_key (C_is_bundle hC)
        (KP_AB A B) _ h k (SK A B)
        (by rw [← SK_symmetric]; exact SK_AB_never_originates_regular hC A B) (.ptD k h i)
        rfl hnode (by rw [← SK_symmetric]; exact SK_AB_npen A B)
    | _ =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, P1AndP2, strands_simp] at hmpt
      simplify_prop in hmpt
      all_goals tauto
  -- _Initiator case_
  | sassInit A' B' Na' _ hini =>
    cases hini
    have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, P1AndP2, strands_simp] at hmpt
    simplify_prop in hmpt
    -- the initiator originates `Na`: by freshness it is `s`, which then encrypts `c`
    all_goals
      obtain ⟨hs0, horig⟩ := Na_originates_s_0 hinit hsC
      have := huniq _ _ hinC hs0 (index_0_positive_originates (by simplify_term)
        (by simp [Node.IsPositive, strands_simp]) rfl) horig
      cases hinit
      simp only [Node.mk.injEq, Prod.mk.injEq, List.cons.injEq, SignedTerm.plus.injEq,
        and_true] at this
      simplify_prop in this
      all_goals tauto
  -- _Responder case_
  | sassResp A' B' Na' _ hres =>
    cases hres
    have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, P1AndP2, strands_simp] at hmpt
    simplify_prop in hmpt
    -- the responder decrypted `c`: two cases depending on whether `A` and `B` are equal or
    -- not, both a valid binding for the protocol parameters
    obtain ⟨rfl, ⟨-, rfl⟩ | ⟨rfl, rfl⟩⟩ : A = A' ∧ (A = A' ∧ B = B' ∨ A = B' ∧ B = A') := by
      clear hin hmin hinC; tauto
    all_goals exact ⟨_, .sasResp _, last_node_implies_is_strand_of (C_is_bundle hC) rfl hinC⟩

/-! ### Injective agreement -/

include hinit hsC in
/-- **Injectivity.** If `Na` originates at most once in `C`, every initiator strand of `C`
with parameters `A`, `B`, `Na` is `s`. -/
theorem injectivity (huorig : OriginatesAtMostOnceIn C (Na : 𝔸)) (s' : Strand)
    (hs' : IsStrandOf s' C) (hini' : SAInitiatorStrand A B Na s') : s' = s := by
  obtain ⟨hnode, horig⟩ := Na_originates_s_0 hinit hsC
  obtain ⟨hnode', horig'⟩ := Na_originates_s_0 hini' hs'
  exact congrArg Node.strand (huorig _ _ hnode' hnode horig' horig)

include hinit hsC hC in
/-- **Injective agreement**: from `noninjective_agreement` and `injectivity` we obtain
injective agreement as a corollary. -/
theorem injective_agreement (huniq : OriginatesAtMostOnceIn C (Na : 𝔸)) :
    (∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C) ∧
      ∀ s'', IsStrandOf s'' C → SAInitiatorStrand A B Na s'' → s'' = s :=
  ⟨noninjective_agreement hinit hsC hC huniq, injectivity hinit hsC huniq⟩

end SimpleAuthDualSecurity

/-! ## Sanity check: an honest run

We exhibit an honest protocol execution as a sanity check: the protocol executes and
satisfies all of the assumptions of the security lemmas. -/

namespace SimpleAuthDualSanity

/-- The initiator `A` (Rocq notation `A := Text 0`). -/
abbrev A : T := .text 0
/-- The responder `B` (Rocq notation `B := Text 1`). -/
abbrev B : T := .text 1
/-- The nonce `Na` (Rocq notation `Na := Text 2`). -/
abbrev Na : T := .text 2

/-- The initiator strand of the honest run. -/
abbrev s_ini : Strand := (0, [⊕ ⟪Na ⋅ A⟫_(SK A B), ⊖ Na])
/-- The responder strand of the honest run. -/
abbrev s_res : Strand := (1, [⊖ ⟪Na ⋅ A⟫_(SK A B), ⊕ Na])

/-- A single honest session: `A` sends the nonce and its name encrypted under the shared
key, `B` answers with the nonce in the clear, i.e., the dual of `SimpleAuth`, where the
plaintext comes first. The three lists are reversed because each `IndBundle` constructor
conses onto their heads, so they are written in reverse construction order. -/
def C : Bundle Strand where
  nodes := [⟨s_ini, 0⟩, ⟨s_res, 0⟩, ⟨s_res, 1⟩, ⟨s_ini, 1⟩].reverse
  intra := [(⟨s_res, 0⟩, ⟨s_res, 1⟩), (⟨s_ini, 0⟩, ⟨s_ini, 1⟩)].reverse
  inter := [(⟨s_ini, 0⟩, ⟨s_res, 0⟩),   -- A → B : ⟪Na ⋅ A⟫_(SK A B)
            (⟨s_res, 1⟩, ⟨s_ini, 1⟩)    -- B → A : Na
            ].reverse

/-- The initiator strand is a legitimate role of the protocol. -/
theorem s_ini_SA : SAInitiatorStrand A B Na s_ini := by solve_role

/-- The responder strand is a legitimate role of the protocol. -/
theorem s_res_SA : SAResponderStrand A B Na s_res := by solve_role

/-- `C` is a bundle and every strand of `C` belongs to the strand space, so nothing in it is
outside the protocol or the penetrator model. Together: `C` is a valid execution of
SimpleAuthDual. -/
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

end SimpleAuthDualSanity

/-! ## Sanity check: an impersonation

We exhibit an attack as a second sanity check: the guarantee fails exactly when its
freshness hypothesis does, so the hypothesis is not decoration. Here it fails harder than
in `SimpleAuth`: what breaks is agreement itself, not only its injectivity. -/

namespace SimpleAuthDualImpersonation

/-- The initiator `A` (Rocq notation `A := Text 0`). -/
abbrev A : T := .text 0
/-- The responder `B` (Rocq notation `B := Text 1`). -/
abbrev B : T := .text 1
/-- The nonce `Na` (Rocq notation `Na := Text 2`). -/
abbrev Na : T := .text 2

/-- The initiator strand. -/
abbrev s_ini : Strand := (0, [⊕ ⟪Na ⋅ A⟫_(SK A B), ⊖ Na])
/-- The impersonation: the reply is `Na` in the clear, so producing it needs no key at all,
only knowledge of `Na`, which `ptM` mints. In `SimpleAuth` the reply is
`⟪Na ⋅ A⟫_(SK A B)` and the penetrator can only relay one that a responder produced; here
it can speak for `B` outright. -/
abbrev s_pen : Strand := (1, [⊕ Na])

/-- `A` opens a session and the penetrator answers it directly. Nobody reads the first
message: the penetrator never needed to decrypt it. -/
def C' : Bundle Strand where
  nodes := [⟨s_ini, 0⟩,   -- the message of `A` is ignored, nobody receives it
    ⟨s_pen, 0⟩, ⟨s_ini, 1⟩].reverse
  intra := [(⟨s_ini, 0⟩, ⟨s_ini, 1⟩)].reverse
  inter := [(⟨s_pen, 0⟩, ⟨s_ini, 1⟩)    -- P → A : Na
            ].reverse

/-- Nothing here breaks the rules: `C'` is a bundle and every strand of it, the
penetrator's included, belongs to the strand space. -/
theorem C'_is_strandspace_bundle : StrandspaceBundle C' (SAStrandSpace (KP_AB A B)) := by
  solve_strandspace_bundle

/-- The initiator strand is a strand of `C'`. -/
theorem s_ini_strand_C' : IsStrandOf s_ini C' := by solve_is_strand_of

/-- The hypothesis that fails: `Na` originates twice, once where `A` sends it and once
where the penetrator mints it. This is what freshness rules out, and it is why the
hypothesis carries secrecy here and not only uniqueness: nothing else in this protocol
stops the penetrator from knowing `Na`. -/
theorem Na_not_at_most_once : ¬ OriginatesAtMostOnceIn C' (Na : 𝔸) := by
  refute_at_most_once_in ⟨s_ini, 0⟩ ⟨s_pen, 0⟩

/-- And `B` is absent: the conjunct that fails is agreement itself, not its injectivity. -/
theorem no_responder_for_B : ¬ ∃ s, SAResponderStrand A B Na s ∧ IsStrandOf s C' := by
  solve_no_strand

end SimpleAuthDualImpersonation

end StrandsLean.Original.SimpleAuthDual
