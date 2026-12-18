/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/simple_auth/SimpleAuthMaximalEncWithB.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances

-- we depend on `Penetrator` just to avoid code duplication
public import StrandsLean.Original.Instances.Penetrator
-- we reuse the maximal penetrator
public import StrandsLean.Original.Examples.SimpleAuth.SimpleAuthMaximalEnc

@[expose] public section

/-!
# Example: the variant with `B` in the ciphertext, against a maximal penetrator

This is the `SimpleAuth.lean` protocol in which we define a maximal penetrator that can do
everything except originating `SK A B` and `⟪p⟫_(SK A B)` without knowing `SK A B`.

NOTE: This is the variant of `SimpleAuthMaximalEnc.lean` that includes `B` instead of `A` in
the ciphertext. The proofs are identical. We only needed to adapt the definition of `Ncp`,
the ciphertext the penetrator may not forge in `NoForgeCipher_not_is_mpti`, and the
responder case of `noninjective_agreement`.
```
A → B :  A ⋅ B ⋅ Na
B → A :  ⟪Na ⋅ B⟫_(SK A B)
```

## Main definitions

* `SAInitiatorStrand`, `SAResponderStrand`: the roles, with `B` in the ciphertext.
* `Ncp A B Na t`: `t` contains `⟪Na ⋅ B⟫_(SK A B)` (Rocq `Ncp`).
* `SAStrandSpace A B`: the strand space with the maximal penetrator of
  `SimpleAuthMaximalEnc.lean` (Rocq `SA_StrandSpace`, constructors `SASS_Init2`,
  `SASS_Resp2`).

## Main statements

* `ini_penetrator`, `res_penetrator`: the maximal penetrator simulates the initiators of
  this protocol, and its responders of other pairs of principals.
* `noninjective_agreement`, `injectivity`, `injective_agreement`.
* `SimpleAuthWithBSanity.injective_agreement_sanity`: an honest run.

## Implementation notes

* Rocq redefines `NoForgeCipher` and `K__P_AB` verbatim (shadowing those of
  `SimpleAuthMaximalEnc.v`) and reuses its `SA_maximal_penetrator_strand`; Lean reuses all
  three from `SimpleAuthMaximalEnc` (they are opened here). Likewise, Rocq reproves
  `DY_is_SA_maximal_penetrator` and `SA_maximal_penetrator_not_eq_DY` verbatim: they do not
  mention the roles, so here they are restated as aliases of the `SimpleAuthMaximalEnc`
  ones.
* `injectivity` takes `U U'` before the freshness hypothesis, as in Rocq.
* See `SimpleAuth.lean` for the translation of the section hypotheses and tactics.

## References

* CSF 2025 paper on StrandsRocq, Section IV.
* Rocq: `Original/Examples/simple_auth/SimpleAuthMaximalEncWithB.v`.
-/

namespace StrandsLean.Original.SimpleAuthMaximalEncWithB

open Node Bundle
open SimpleAuthMaximalEnc (NoForgeCipher SAMaximalPenetratorStrand KP_AB)

/-! ## Protocol specification -/

/-- The initiator role (Rocq `SA_initiator_strand`). -/
inductive SAInitiatorStrand (A B Na : T) : Strand → Prop
  /-- The initiator trace (Rocq `SAS_Init`). -/
  | sasInit (i : ℕ) : SAInitiatorStrand A B Na (i, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ B⟫_(SK A B)])

/-- The responder role (Rocq `SA_responder_strand`). -/
inductive SAResponderStrand (A B Na : T) : Strand → Prop
  /-- The responder trace (Rocq `SAS_Resp`). -/
  | sasResp (i : ℕ) : SAResponderStrand A B Na (i, [⊖ A ⋅ B ⋅ Na, ⊕ ⟪Na ⋅ B⟫_(SK A B)])

/-- The term `t` contains `⟪Na ⋅ B⟫_(SK A B)` (Rocq `Ncp`). -/
def Ncp (A B Na : T) (t : 𝔸) : Prop := ⟪Na ⋅ B⟫_(SK A B) ⊏ t

/-- `Ncp` is decidable (Rocq `Ncp_dec`). -/
instance (A B Na : T) : DecidablePred (Ncp A B Na) := fun t ↦
  inferInstanceAs (Decidable (_ ⊏ t))

/-- The strand space of the protocol with the maximal penetrator against `A'`, `B'`
(Rocq `SA_StrandSpace`). -/
inductive SAStrandSpace (A' B' : T) : Strand → Prop
  /-- Penetrator strands (Rocq `SASS_Pen`). -/
  | sassPen (s : Strand) : SAMaximalPenetratorStrand A' B' s → SAStrandSpace A' B' s
  /-- Initiator strands (Rocq `SASS_Init2`). -/
  | sassInit2 (A B Na : T) (s : Strand) : SAInitiatorStrand A B Na s → SAStrandSpace A' B' s
  /-- Responder strands (Rocq `SASS_Resp2`). -/
  | sassResp2 (A B Na : T) (s : Strand) : SAResponderStrand A B Na s → SAStrandSpace A' B' s

/-- We show that the usual Dolev-Yao penetrator is subsumed by the maximal one (identical
to `SimpleAuthMaximalEnc.DY_is_SA_maximal_penetrator`). -/
theorem DY_is_SA_maximal_penetrator {A B : T} {s : Strand}
    (hpen : PenetratorStrand (KP_AB A B) s) : SAMaximalPenetratorStrand A B s :=
  SimpleAuthMaximalEnc.DY_is_SA_maximal_penetrator hpen

/-- Also, the Dolev-Yao penetrator is strictly subsumed by the maximal penetrator (identical
to `SimpleAuthMaximalEnc.SA_maximal_penetrator_not_eq_DY`). -/
theorem SA_maximal_penetrator_not_eq_DY (A B : T) :
    ∃ s, SAMaximalPenetratorStrand A B s ∧ ¬ PenetratorStrand (KP_AB A B) s :=
  SimpleAuthMaximalEnc.SA_maximal_penetrator_not_eq_DY A B

/-! The next results are useful to enable protocol composition under maximal penetrators. -/

/-- The maximal penetrator is powerful enough to simulate any initiator. -/
theorem ini_penetrator {s : Strand} {A B Na A' B' : T} (hini : SAInitiatorStrand A' B' Na s) :
    SAMaximalPenetratorStrand A B s := by
  cases hini
  refine .sasPen _ fun ⟨s', j⟩ hs ↦ ?_
  obtain rfl := hs
  refine ⟨fun horig ↦ ?_, fun p horig ↦ ?_⟩ <;>
  · have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt

/-- The maximal penetrator can simulate responders only if the pair `A B` differs from
`A' B'` and `B' A'`. -/
theorem res_penetrator {s : Strand} {A B Na A' B' : T}
    (hneq : ¬ ((A = A' ∧ B = B') ∨ (A = B' ∧ B = A'))) (hres : SAResponderStrand A' B' Na s) :
    SAMaximalPenetratorStrand A B s := by
  cases hres
  refine .sasPen _ fun ⟨s', j⟩ hs ↦ ?_
  obtain rfl := hs
  refine ⟨fun horig ↦ ?_, fun p horig ↦ ?_⟩ <;>
  · have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt
    -- the responder only encrypts under `SK A' B'`, which differs from `SK A B` by `hneq`
    all_goals simp at hneq

/-- In a bundle of the strand space, `SK A B` never originates. -/
theorem SK_AB_never_originates {C : Bundle Strand} {A B : T} {n : Node Strand}
    (hSS : BundleInSS C (SAStrandSpace A B)) (hn : n ∈ C) : ¬ Originates (SK A B : 𝔸) n := by
  intro horig
  obtain ⟨sn, j⟩ := n
  cases hSS _ hn with
  | sassPen _ hpen =>
    cases hpen with | sasPen h => exact (h ⟨sn, j⟩ rfl).1 horig
  | sassInit2 A' B' Na' _ hini =>
    cases hini
    have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt
  | sassResp2 A' B' Na' _ hres =>
    cases hres
    have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt

/-! ## Proof of security

We now prove unilateral authentication properties of the protocol from the initiator
perspective. -/

section SimpleAuthSecurity

variable {s : Strand} {C : Bundle Strand} {A B Na : T}
variable (hinit : SAInitiatorStrand A B Na s) (hsC : IsStrandOf s C)
  (hC : StrandspaceBundle C (SAStrandSpace A B))

include hC in
/-- `C` is a bundle. -/
theorem C_is_bundle : IsBundle C := hC.1

include hC in
/-- Every strand of `C` is in the strand space. -/
theorem C_is_SA : BundleInSS C (SAStrandSpace A B) := hC.2

include hC in
/-- `NoForgeCipher` is sufficient to prove that the attacker does not originate the
ciphertext `⟪Na ⋅ B⟫_(SK A B)`. This lemma is enough to reject the penetrator case in the
authentication lemma. -/
theorem NoForgeCipher_not_is_mpti {n : Node Strand} (hn : n ∈ C)
    (hnoForge : NoForgeCipher A B n) :
    ¬ IsMpti n 0 n.index (tr n.strand) (Ncp A B Na) := by
  intro hmpti
  obtain ⟨x, hintra, hterm⟩ :=
    hnoForge _ (is_mpti_then_originates (t := ⟪Na ⋅ B⟫_(SK A B)) hmpti)
  have hx := bundle_intrastrand_prefix_closed (C_is_bundle hC) hn hintra
  have hin : x ∈ nsubt C (SK A B : 𝔸) :=
    Nsubtiff_inC_p.mpr ⟨hx, by rw [unsTerm, hterm]; simplify_term⟩
  obtain ⟨m, hin', hmin⟩ := exists_minimal_bundle (C_is_bundle hC) (List.ne_nil_of_mem hin)
  exact SK_AB_never_originates (C_is_SA hC) (Nsubtiff_inC_p.mp hin').1
    (minimal_then_originates (C_is_bundle hC) hin' hmin)

/-! ### Non-injective agreement -/

variable (C A B Na) in
/-- The nodes of `C` whose term contains `⟪Na ⋅ B⟫_(SK A B)` (Rocq `Nc`). -/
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

include hC in
/-- A minimal node of `nc` is the minimal positive node of its trace satisfying `Ncp`, in
the `IsMpti` form (Rocq `minimal_Nc_then_is_mpti`). -/
theorem minimal_Nc_then_is_mpti {α : List (SignedTerm 𝔸)} {n : Node Strand}
    (htr : α = tr n.strand) (hin : n ∈ nc C A B Na)
    (hmin : IsMinimal (BundleLe C.edges) n (nc C A B Na)) :
    IsMpti n 0 n.index α (Ncp A B Na) :=
  minimal_N_then_is_mpti (C_is_bundle hC) htr hin hmin

include hinit hsC in
/-- `nc` is not empty: the last node of the initiator receives the ciphertext. -/
theorem Nc_non_empty : nc C A B Na ≠ [] := by
  cases hinit with
  | sasInit i =>
    refine List.ne_nil_of_mem (a := ⟨(i, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ B⟫_(SK A B)]), 1⟩) ?_
    rw [Nc_iff_inC_Ncp]
    exact ⟨hsC _ rfl (by simp), by simp [Ncp, strands_simp]⟩

include hinit hsC hC in
/-- **Non-injective agreement**: the initiator agrees with a responder on `A`, `B`, `Na`. -/
theorem noninjective_agreement : ∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C := by
  obtain ⟨m, hin, hmin⟩ := exists_minimal_bundle (C_is_bundle hC) (Nc_non_empty hinit hsC)
  obtain ⟨hinC, -⟩ := Nc_iff_inC_Ncp.mp hin
  obtain ⟨sm, j⟩ := m
  cases C_is_SA hC _ hinC with
  -- _Penetrator case_
  | sassPen _ hpen =>
    cases hpen with
    | sasPen hmax =>
      exact absurd (minimal_Nc_then_is_mpti hC rfl hin hmin)
        (NoForgeCipher_not_is_mpti hC hinC (hmax _ rfl).2)
  -- _Initiator case_
  | sassInit2 A' B' Na' _ hini =>
    cases hini
    have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, Ncp, strands_simp] at hmpt
    simplify_prop in hmpt
  -- _Responder case_
  | sassResp2 A' B' Na' _ hres =>
    cases hres
    have hmpt := minimal_Nc_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, Ncp, strands_simp] at hmpt
    simplify_prop in hmpt
    all_goals exact ⟨_, .sasResp _, last_node_implies_is_strand_of (C_is_bundle hC) rfl hinC⟩

/-! ### Injective agreement -/

include hinit hsC in
/-- **Injectivity.** If `Na` originates at most once in `C`, every initiator strand of `C`
with nonce `Na`, whatever its principals `U`, `U'`, is `s`. -/
theorem injectivity (U U' : T) (huorig : OriginatesAtMostOnceIn C (Na : 𝔸)) (s' : Strand)
    (hs' : IsStrandOf s' C) (hini' : SAInitiatorStrand U U' Na s') : s' = s := by
  have horig : Originates (Na : 𝔸) ⟨s, 0⟩ := by
    cases hinit; exact mpti_then_originates (by simp [Mpti, SignedTerm.IsPositive])
  have horig' : Originates (Na : 𝔸) ⟨s', 0⟩ := by
    cases hini'; exact mpti_then_originates (by simp [Mpti, SignedTerm.IsPositive])
  have hnode : ⟨s, 0⟩ ∈ C := hsC _ rfl (by cases hinit; simp)
  have hnode' : ⟨s', 0⟩ ∈ C := hs' _ rfl (by cases hini'; simp)
  exact congrArg Node.strand (huorig _ _ hnode' hnode horig' horig)

include hinit hsC hC in
/-- **Injective agreement**: from `noninjective_agreement` and `injectivity` we obtain
injective agreement as a corollary. -/
theorem injective_agreement (huniq : OriginatesAtMostOnceIn C (Na : 𝔸)) :
    (∃ s', SAResponderStrand A B Na s' ∧ IsStrandOf s' C) ∧
      ∀ s'', IsStrandOf s'' C → SAInitiatorStrand A B Na s'' → s'' = s :=
  ⟨noninjective_agreement hinit hsC hC, injectivity hinit hsC A B huniq⟩

end SimpleAuthSecurity

/-! ## Sanity check: an honest run

We exhibit an honest protocol execution as a sanity check: the protocol executes and
satisfies all of the assumptions of the security lemmas. -/

namespace SimpleAuthWithBSanity

/-- The initiator `A` (Rocq notation `A := Text 0`). -/
abbrev A : T := .text 0
/-- The responder `B` (Rocq notation `B := Text 1`). -/
abbrev B : T := .text 1
/-- The nonce `Na` (Rocq notation `Na := Text 2`). -/
abbrev Na : T := .text 2

/-- The initiator strand of the honest run. -/
abbrev s_ini : Strand := (0, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ B⟫_(SK A B)])
/-- The responder strand of the honest run. -/
abbrev s_res : Strand := (1, [⊖ A ⋅ B ⋅ Na, ⊕ ⟪Na ⋅ B⟫_(SK A B)])

/-- A single honest session: `A` sends its name, `B`'s name and the nonce, `B` answers with
the nonce encrypted under the shared key. The three lists are reversed because each
`IndBundle` constructor conses onto their heads, so they are written in reverse
construction order. -/
def C : Bundle Strand where
  nodes := [⟨s_ini, 0⟩, ⟨s_res, 0⟩, ⟨s_res, 1⟩, ⟨s_ini, 1⟩].reverse
  intra := [(⟨s_res, 0⟩, ⟨s_res, 1⟩), (⟨s_ini, 0⟩, ⟨s_ini, 1⟩)].reverse
  inter := [(⟨s_ini, 0⟩, ⟨s_res, 0⟩),   -- A → B : A ⋅ B ⋅ Na
            (⟨s_res, 1⟩, ⟨s_ini, 1⟩)    -- B → A : ⟪Na ⋅ B⟫_(SK A B)
            ].reverse

/-- The initiator strand is a legitimate role of the protocol. -/
theorem s_ini_SA : SAInitiatorStrand A B Na s_ini := by solve_role

/-- The responder strand is a legitimate role of the protocol. -/
theorem s_res_SA : SAResponderStrand A B Na s_res := by solve_role

/-- `C` is a bundle and every strand of `C` belongs to the strand space, so nothing in it is
outside the protocol or the penetrator model. Together: `C` is a valid execution of
SimpleAuthMaximalEncWithB. -/
theorem C_is_strandspace_bundle : StrandspaceBundle C (SAStrandSpace A B) := by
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

end SimpleAuthWithBSanity

end StrandsLean.Original.SimpleAuthMaximalEncWithB
