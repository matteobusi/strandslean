/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/simple_auth/SimpleAuthDualBProtected.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances
public import StrandsLean.Original.Instances.Penetrator

@[expose] public section

/-!
# Example: the dual protocol with `B` in the clear, by the protected-predicate technique

This protocol adds `B` in the clear in the first message of `SimpleAuthDual.lean`:
```
A → B :  B ⋅ ⟪Na ⋅ A⟫_(SK A B)
B → A :  Na
```
This breaks the property that regular strands never originate pairs `g ⋅ h` such that
`c ⊏ h` or `c ⊏ g` (where `c` is `⟪Na ⋅ A⟫_(SK A B)`) since, in fact, the initiator exactly
generates such a pair. So we cannot use the techniques used in the original strand space
paper and we use our new *protected predicate* technique, as explained in Section IV.E of
the StrandsRocq paper.

## Main definitions

* `SAInitiatorStrand`, `SAResponderStrand`, `KP_AB`, `SAStrandSpace`: as in
  `SimpleAuthDual.lean`, with `B` in the clear.
* `Protected A B Na t`: every occurrence of `Na` in `t` is inside `c` (Rocq `protected`).
* `Ncp A B Na t := ¬ Protected A B Na t`, and `nc C A B Na`, the set `S` of Lemma 4.4
  (Rocq `Ncp`, `Nc`).

## Main statements

* `Na_originates_only_in_s_0`: by freshness, `Na` only originates on `s`.
* `noninjective_agreement`, `injectivity`, `injective_agreement`: if `Na` is fresh and
  `B ≠ Na`, the initiator agrees with a responder, injectively.
* `SimpleAuthSanity.injective_agreement_sanity`: an honest run.
* `SimpleAuthImpersonation`: if `Na = B`, agreement fails although `Na` is fresh.

## Implementation notes

* The Rocq `Fixpoint protected` has an overlapping pattern `⟨g ⋅ h⟩_k` before `⟨g⟩_k`; Lean
  accepts the same definition by pattern matching. `protected_dec` becomes a
  `DecidablePred` instance; `dec_protected` and the `Terms_decidability` hint database are
  not needed (Lean is classical).
* The Rocq `Definition Nc_has_minimal := exists_minimal_bundle …` is a theorem.
* On terms `⟪h⟫_k` with an unknown `h`, `Protected` does not compute: as Rocq
  (`destruct h; try tauto`), we split on the shape of `h`.
* See `SimpleAuth.lean` for the translation of the section hypotheses and tactics.

## References

* CSF 2025 paper on StrandsRocq, Section IV.E (the protected predicate technique).
* Rocq: `Original/Examples/simple_auth/SimpleAuthDualBProtected.v`.
-/

namespace StrandsLean.Original.SimpleAuthDualBProtected

open Node Bundle

/-! ## Protocol specification

### Protocol roles -/

/-- The initiator sends `B ⋅ ⟪Na ⋅ A⟫_(SK A B)` and expects `Na` back
(Rocq `SA_initiator_strand`). -/
inductive SAInitiatorStrand (A B Na : T) : Strand → Prop
  /-- The initiator trace (Rocq `SAS_Init`). -/
  | sasInit (i : ℕ) : SAInitiatorStrand A B Na (i, [⊕ B ⋅ ⟪Na ⋅ A⟫_(SK A B), ⊖ Na])

/-- The responder receives `B ⋅ ⟪Na ⋅ A⟫_(SK A B)` and answers `Na`
(Rocq `SA_responder_strand`). -/
inductive SAResponderStrand (A B Na : T) : Strand → Prop
  /-- The responder trace (Rocq `SAS_Resp`). -/
  | sasResp (i : ℕ) : SAResponderStrand A B Na (i, [⊖ B ⋅ ⟪Na ⋅ A⟫_(SK A B), ⊕ Na])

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

/-! ## Proof of security -/

section SimpleAuthSecurity

variable {s : Strand} {C : Bundle Strand} {A B Na : T}
variable (hinit : SAInitiatorStrand A B Na s) (hsC : IsStrandOf s C)
  (hC : StrandspaceBundle C (SAStrandSpace (KP_AB A B)))

include hC in
/-- `C` is a bundle. -/
theorem C_is_bundle : IsBundle C := hC.1

include hC in
/-- Every strand of `C` is in the strand space. -/
theorem C_is_SA : ∀ n ∈ C, SAStrandSpace (KP_AB A B) n.strand := hC.2

/-! ### Non-injective agreement: new proof technique -/

variable (A B Na) in
/-- `t` is protected: every occurrence of `Na` in `t` is inside the ciphertext
`⟪Na ⋅ A⟫_(SK A B)` (Rocq `protected`). -/
def Protected : 𝔸 → Prop
  | .τ => True
  | .text t => t ≠ Na
  | .key _ => True
  | .encr k (.join g h) => (k = SK A B ∧ g = Na ∧ h = A) ∨ (Protected g ∧ Protected h)
  | .encr _ g => Protected g
  | .join g h => Protected g ∧ Protected h

variable (A B Na) in
/-- `Protected` is decidable (Rocq `protected_dec`). -/
def protectedDec : (t : 𝔸) → Decidable (Protected A B Na t)
  | .τ => isTrue trivial
  | .text t => inferInstanceAs (Decidable (t ≠ Na))
  | .key _ => isTrue trivial
  | .encr k (.join g h) =>
    have := protectedDec g
    have := protectedDec h
    inferInstanceAs (Decidable ((k = SK A B ∧ g = Na ∧ h = A) ∨
      (Protected A B Na g ∧ Protected A B Na h)))
  | .encr _ .τ => isTrue trivial
  | .encr _ (.text t) => inferInstanceAs (Decidable (t ≠ Na))
  | .encr _ (.key _) => isTrue trivial
  | .encr _ (.encr k g) => protectedDec (.encr k g)
  | .join g h =>
    have := protectedDec g
    have := protectedDec h
    inferInstanceAs (Decidable (Protected A B Na g ∧ Protected A B Na h))

/-- `Protected A B Na` is decidable, by the recursive function `protectedDec`. -/
instance : DecidablePred (Protected A B Na) := protectedDec A B Na

variable (A B Na) in
/-- `t` is not protected (Rocq `Ncp`). -/
def Ncp (t : 𝔸) : Prop := ¬ Protected A B Na t

/-- `Ncp` is decidable (Rocq `Ncp_dec`). -/
instance : DecidablePred (Ncp A B Na) := fun t ↦
  inferInstanceAs (Decidable (¬ Protected A B Na t))

variable (C A B Na) in
/-- The nodes of `C` whose term is not protected: the set `S` of Lemma 4.4
(Rocq `Nc`). -/
abbrev nc : List (Node Strand) := nodesWith (Ncp A B Na) C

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
/-- `nc` is not empty: the last node of the initiator receives `Na` in the clear, which is
not protected. -/
theorem Nc_non_empty : nc C A B Na ≠ [] := by
  cases hinit with
  | sasInit i =>
    refine List.ne_nil_of_mem (a := ⟨(i, [⊕ B ⋅ ⟪Na ⋅ A⟫_(SK A B), ⊖ Na]), 1⟩) ?_
    rw [Nc_iff_inC_Ncp]
    exact ⟨hsC _ rfl (by simp), by simp [Ncp, Protected, strands_simp]⟩

include hinit hsC hC in
/-- `nc` has a minimal element (Rocq `Nc_has_minimal`). -/
theorem Nc_has_minimal : ∃ m ∈ nc C A B Na, IsMinimal (BundleLe C.edges) m (nc C A B Na) :=
  exists_minimal_bundle (C_is_bundle hC) (Nc_non_empty hinit hsC)

include hinit hsC in
/-- By freshness, `Na` only originates on `s`. -/
theorem Na_originates_only_in_s_0 (huniq : OriginatesAtMostOnceIn C (Na : 𝔸)) (n : Node Strand)
    (hn : n ∈ C) (horig : Originates (Na : 𝔸) n) : n.strand = s := by
  have horig' : Originates (Na : 𝔸) ⟨s, 0⟩ := by
    cases hinit
    exact index_0_positive_originates (by simplify_term)
      (by simp [Node.IsPositive, strands_simp]) rfl
  have hnode' : ⟨s, 0⟩ ∈ C := hsC _ rfl (by cases hinit; simp)
  exact congrArg Node.strand (huniq _ _ hn hnode' horig horig')

include hinit hsC hC in
/-- **Non-injective agreement**, if `Na` is fresh.

NOTE: We need the additional assumption that `B ≠ Na` since `B` is sent in the clear in the
first message. So if `B = Na`, the nonce is leaked. -/
theorem noninjective_agreement (huniq : OriginatesAtMostOnceIn C (Na : 𝔸)) (hBNa : B ≠ Na) :
    ∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C := by
  obtain ⟨m, hin, hmin⟩ := Nc_has_minimal hinit hsC hC
  obtain ⟨hinC, -⟩ := Nc_iff_inC_Ncp.mp hin
  have horigs := Na_originates_only_in_s_0 hinit hsC huniq
  obtain ⟨sm, j⟩ := m
  cases C_is_SA hC _ hinC with
  -- _Penetrator case_
  | sassPen _ hpen =>
    cases hpen with
    | ptD k h i =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, Ncp, strands_simp] at hmpt
      simplify_prop in hmpt
      -- the received ciphertext `⟪h⟫_k` is protected but `h` is not: `h` is a pair `g ⋅ h'`
      -- and `⟪h⟫_k` is `c` itself (otherwise protection would go through the encryption)
      have hprot : Protected A B Na ⟪h⟫_k := ‹_›
      have hnprot : ¬ Protected A B Na h := ‹_›
      cases h with
      | join g h' =>
        simp only [Protected] at hprot hnprot
        obtain ⟨rfl, -, -⟩ : k = SK A B ∧ g = Na ∧ h' = A := by tauto
        have hnode : ⟨_, 0⟩ ∈ C :=
          index_lt_strand_implies_is_node_of (C_is_bundle hC) (n' := ⟨_, 2⟩) Nat.zero_lt_two
            rfl hinC
        -- we eliminate this case by exploiting the fact that the penetrator can never learn
        -- a secure symmetric key (`SK A B` is its own inverse)
        exact absurd rfl <| penetrator_never_learn_secure_decryption_key (C_is_bundle hC)
          (KP_AB A B) _ _ (SK A B) (SK A B)
          (by rw [← SK_symmetric]; exact SK_AB_never_originates_regular hC A B)
          (.ptD _ _ i) rfl hnode (by rw [← SK_symmetric]; exact SK_AB_npen A B)
      | _ => simp only [Protected] at hprot hnprot; tauto
    | ptE k h i =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, Ncp, strands_simp] at hmpt
      simplify_prop in hmpt
      -- the penetrator cannot unprotect `h` by encrypting it
      have hprot : Protected A B Na h := ‹_›
      have hnprot : ¬ Protected A B Na ⟪h⟫_k := ‹_›
      cases h <;> simp only [Protected] at hprot hnprot <;> tauto
    | ptM t i =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, Ncp, Protected, strands_simp] at hmpt
      simplify_prop in hmpt
      -- the penetrator emits `Na`: by freshness, it is the strand `s` of the initiator
      have := horigs _ hinC (index_0_positive_originates (by simplify_term)
        (by simp [Node.IsPositive, strands_simp]) rfl)
      cases hinit
      simp at this
    | ptC g h i =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, Ncp, Protected, strands_simp] at hmpt
      simplify_prop in hmpt
      -- the penetrator cannot unprotect `g` and `h` by pairing them
      tauto
    | _ =>
      have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, Ncp, Protected, strands_simp] at hmpt
      simplify_prop in hmpt
  -- _Initiator case_
  | sassInit A' B' Na' _ hini =>
    cases hini with | sasInit i =>
    have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, Ncp, Protected, strands_simp] at hmpt
    simplify_prop in hmpt
    -- the term sent is not protected, so it contains `Na` (in the clear, or under a wrong
    -- key): this node originates `Na`, hence it is on `s` by freshness
    have hsub : (Na : 𝔸) ⊏
        unsTerm (⟨(i, [⊕ B' ⋅ ⟪Na' ⋅ A'⟫_(SK A' B'), ⊖ Na']), 0⟩ : Node Strand) := by
      simp only [strands_simp, UTerms.subterm_join, UTerms.subterm_encr, UTerms.subterm_text]
      by_contra hc
      simp only [A_T_iff, reduceCtorEq, false_or, not_or] at hc
      exact Hand ⟨fun h ↦ hc.1 h.symm, .inr ⟨fun h ↦ hc.2.1 h.symm, fun h ↦ hc.2.2 h.symm⟩⟩
    have := horigs _ hinC (index_0_positive_originates hsub
      (by simp [Node.IsPositive, strands_simp]) rfl)
    cases hinit
    simp only [Prod.mk.injEq, List.cons.injEq, SignedTerm.plus.injEq, SignedTerm.minus.injEq,
      and_true] at this
    simplify_prop in this
    all_goals tauto
  -- _Responder case_
  | sassResp A' B' Na' _ hres =>
    cases hres
    have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, Ncp, Protected, strands_simp] at hmpt
    simplify_prop in hmpt
    all_goals exact ⟨_, .sasResp _, last_node_implies_is_strand_of (C_is_bundle hC) rfl hinC⟩

/-! ### Injective agreement -/

include hinit hsC in
/-- **Injectivity.** If `Na` originates at most once in `C`, every initiator strand of `C`
with parameters `A`, `B`, `Na` is `s`. -/
theorem injectivity (huorig : OriginatesAtMostOnceIn C (Na : 𝔸)) (s' : Strand)
    (hs' : IsStrandOf s' C) (hini' : SAInitiatorStrand A B Na s') : s' = s := by
  have horig' : Originates (Na : 𝔸) ⟨s', 0⟩ := by
    cases hini'
    exact index_0_positive_originates (by simplify_term)
      (by simp [Node.IsPositive, strands_simp]) rfl
  exact Na_originates_only_in_s_0 hinit hsC huorig _ (hs' _ rfl (by cases hini'; simp)) horig'

include hinit hsC hC in
/-- **Injective agreement**: from `noninjective_agreement` and `injectivity` we obtain
injective agreement as a corollary. -/
theorem injective_agreement (huniq : OriginatesAtMostOnceIn C (Na : 𝔸)) (hBNa : B ≠ Na) :
    (∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C) ∧
      ∀ s'', IsStrandOf s'' C → SAInitiatorStrand A B Na s'' → s'' = s :=
  ⟨noninjective_agreement hinit hsC hC huniq hBNa, injectivity hinit hsC huniq⟩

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
abbrev s_ini : Strand := (0, [⊕ B ⋅ ⟪Na ⋅ A⟫_(SK A B), ⊖ Na])
/-- The responder strand of the honest run. -/
abbrev s_res : Strand := (1, [⊖ B ⋅ ⟪Na ⋅ A⟫_(SK A B), ⊕ Na])

/-- A single honest session: `A` sends `B` in the clear next to the nonce and its name
encrypted under the shared key, `B` answers with the nonce in the clear. The three lists
are reversed because each `IndBundle` constructor conses onto their heads, so they are
written in reverse construction order. -/
def C : Bundle Strand where
  nodes := [⟨s_ini, 0⟩, ⟨s_res, 0⟩, ⟨s_res, 1⟩, ⟨s_ini, 1⟩].reverse
  intra := [(⟨s_res, 0⟩, ⟨s_res, 1⟩), (⟨s_ini, 0⟩, ⟨s_ini, 1⟩)].reverse
  inter := [(⟨s_ini, 0⟩, ⟨s_res, 0⟩),   -- A → B : B ⋅ ⟪Na ⋅ A⟫_(SK A B)
            (⟨s_res, 1⟩, ⟨s_ini, 1⟩)    -- B → A : Na
            ].reverse

/-- The initiator strand is a legitimate role of the protocol. -/
theorem s_ini_SA : SAInitiatorStrand A B Na s_ini := by solve_role

/-- The responder strand is a legitimate role of the protocol. -/
theorem s_res_SA : SAResponderStrand A B Na s_res := by solve_role

/-- `C` is a bundle and every strand of `C` belongs to the strand space, so nothing in it is
outside the protocol or the penetrator model. Together: `C` is a valid execution of
SimpleAuthDualBProtected. -/
theorem C_is_strandspace_bundle : StrandspaceBundle C (SAStrandSpace (KP_AB A B)) := by
  solve_strandspace_bundle using [s_ini_SA, s_res_SA]

/-- `s_ini` is a strand of `C`. This is the initiator point of view in the security
lemma. -/
theorem s_ini_strand_C : IsStrandOf s_ini C := by solve_is_strand_of

/-- `Na` is originated at most once (in fact exactly once, in `s_ini`). -/
theorem C_Na_at_most_once : OriginatesAtMostOnceIn C (Na : 𝔸) := by solve_at_most_once_in

/-- The nonce is not the name sent in the clear. -/
theorem B_neq_Na : B ≠ Na := by decide

/-- The conclusion is what we already know by construction since we have exactly one
initiator and one responder in `C`. So, the important part is that the term typechecks,
which is possible only if the five hypotheses of `injective_agreement` hold at once, i.e.,
the guarantee is not vacuous. -/
theorem injective_agreement_sanity :
    (∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C) ∧
      ∀ s'', IsStrandOf s'' C → SAInitiatorStrand A B Na s'' → s'' = s_ini :=
  injective_agreement s_ini_SA s_ini_strand_C C_is_strandspace_bundle C_Na_at_most_once
    B_neq_Na

end SimpleAuthSanity

/-! ## Sanity check: an impersonation

We exhibit an attack as a second sanity check: the guarantee fails exactly when its
hypothesis `B ≠ Na` does, although freshness still holds, so that hypothesis is not
decoration. -/

namespace SimpleAuthImpersonation

/-- The initiator `A` (Rocq notation `A := Text 0`). -/
abbrev A : T := .text 0
/-- The responder `B` (Rocq notation `B := Text 1`). -/
abbrev B : T := .text 1
/-- The nonce is chosen equal to `B` (Rocq notation `Na := B`). -/
abbrev Na : T := B

/-- The initiator strand. -/
abbrev s_ini : Strand := (0, [⊕ B ⋅ ⟪Na ⋅ A⟫_(SK A B), ⊖ Na])
/-- The impersonation: the nonce is chosen equal to `B`, the name `A` sends in the clear,
so the penetrator splits the first message and answers with the name it finds there. -/
abbrev s_pen : Strand := (1, [⊖ B ⋅ ⟪Na ⋅ A⟫_(SK A B), ⊕ B, ⊕ ⟪Na ⋅ A⟫_(SK A B)])

/-- `A` opens a session and the penetrator answers it directly, without decrypting
anything. -/
def C' : Bundle Strand where
  nodes := [⟨s_ini, 0⟩, ⟨s_pen, 0⟩, ⟨s_pen, 1⟩,
    ⟨s_pen, 2⟩,   -- the ciphertext is split off and nobody receives it
    ⟨s_ini, 1⟩].reverse
  intra := [(⟨s_pen, 0⟩, ⟨s_pen, 1⟩), (⟨s_pen, 1⟩, ⟨s_pen, 2⟩),
    (⟨s_ini, 0⟩, ⟨s_ini, 1⟩)].reverse
  inter := [(⟨s_ini, 0⟩, ⟨s_pen, 0⟩),   -- A → P : B ⋅ ⟪Na ⋅ A⟫_(SK A B)
            (⟨s_pen, 1⟩, ⟨s_ini, 1⟩)    -- P → A : B, which is Na
            ].reverse

/-- Nothing here breaks the rules: `C'` is a bundle and every strand of it, the
penetrator's included, belongs to the strand space. -/
theorem C'_is_strandspace_bundle : StrandspaceBundle C' (SAStrandSpace (KP_AB A B)) := by
  solve_strandspace_bundle

/-- The initiator strand is a strand of `C'`. -/
theorem s_ini_strand_C' : IsStrandOf s_ini C' := by solve_is_strand_of

/-- Freshness holds: `Na` originates once, where `A` sends it, since the penetrator
extracts it from the first message rather than minting it. -/
theorem C'_Na_at_most_once : OriginatesAtMostOnceIn C' (Na : 𝔸) := by solve_at_most_once_in

/-- The hypothesis that fails is `B ≠ Na`. -/
theorem B_is_Na : B = Na := rfl

/-- And `B` is absent: agreement fails although freshness holds. -/
theorem no_responder_for_B : ¬ ∃ s, SAResponderStrand A B Na s ∧ IsStrandOf s C' := by
  solve_no_strand

end SimpleAuthImpersonation

end StrandsLean.Original.SimpleAuthDualBProtected
