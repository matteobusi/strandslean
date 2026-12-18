/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/simple_auth/SimpleAuthMaximalEncComposition.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances
public import StrandsLean.Original.Instances.Penetrator
public import StrandsLean.Original.Examples.SimpleAuth.SimpleAuthMaximalEnc
public import StrandsLean.Original.Examples.SimpleAuth.SimpleAuthMaximalEncWithB

@[expose] public section

/-!
# Example: composition of two simple authentication protocols, against a maximal penetrator

We consider the composition of the SimpleAuth protocol of `SimpleAuthMaximalEnc.lean` and its
variant with `B` in place of `A` of `SimpleAuthMaximalEncWithB.lean`, under maximal attacker.

NOTE: The guarantees of each protocol carry over to the composition when the other protocol
never runs between the target pair `A B`, in either direction. The proofs reduce the
composition to the single protocol, since the maximal penetrator simulates the strands of the
other one (`ini_penetrator`, `res_penetrator`).
```
A → B :  A ⋅ B ⋅ Na
B → A :  ⟪Na ⋅ A⟫_(SK A B)
```
with
```
A → B :  A ⋅ B ⋅ Na
B → A :  ⟪Na ⋅ B⟫_(SK A B)
```

## Main definitions

* `SAStrandSpace p1 p2 A' B'`: the composed strand space; `p1` and `p2` restrict the pairs
  of principals running each protocol (Rocq `SA_StrandSpace`).
* `p1_1`, `p1_2 A B`, `p2_2`, `p2_1 A B`: the participant predicates ensuring key
  separation for the target pair `A B`.

## Main statements

* `comp_is_protocol1`, `comp_is_protocol2`: under key separation, a composed bundle is a
  bundle of the single protocol.
* `noninjective_agreement1`, `injective_agreement1`, `noninjective_agreement2`,
  `injective_agreement`: the guarantees of each protocol carry over to the composition.
* `CompositionalSanity`: one honest run of each protocol.
* `CompositionalReflection.separation_excludes_C'`: without key separation, a reflection
  attack.

## Implementation notes

* Rocq's section-local `Definition`s `p1_2` and `p2_1` abstract over the section variables
  `A B` they use; in Lean they take `A B` explicitly (`p1_2 A B A' B'`), as Rocq's
  closed-section versions do. `p1_1` and `p2_2` take only `A' B'`, as in Rocq.
* See `SimpleAuth.lean` for the translation of the section hypotheses and tactics.

## References

* CSF 2025 paper on StrandsRocq, Section IV.
* Rocq: `Original/Examples/simple_auth/SimpleAuthMaximalEncComposition.v`.
-/

namespace StrandsLean.Original.SimpleAuthMaximalEncComposition

open Node Bundle
open SimpleAuthMaximalEnc (SAMaximalPenetratorStrand)

/-! ## Protocol specification

We just compose the strands of the two protocols together. `p1` and `p2` are predicates that
we use to enforce key separation and achieve compositionality thanks to the maximal
penetrator. -/

/-- The composed strand space (Rocq `SA_StrandSpace`). -/
inductive SAStrandSpace (p1 p2 : T → T → Prop) (A' B' : T) : Strand → Prop
  /-- Penetrator strands (Rocq `SASS_Pen`). -/
  | sassPen (s : Strand) : SAMaximalPenetratorStrand A' B' s → SAStrandSpace p1 p2 A' B' s
  /-- Initiator strands of protocol 1 (Rocq `SASS_Initc1`). -/
  | sassInitc1 (A B Na : T) (s : Strand) : p1 A B →
      SimpleAuthMaximalEnc.SAInitiatorStrand A B Na s → SAStrandSpace p1 p2 A' B' s
  /-- Responder strands of protocol 1 (Rocq `SASS_Respc1`). -/
  | sassRespc1 (A B Na : T) (s : Strand) : p1 A B →
      SimpleAuthMaximalEnc.SAResponderStrand A B Na s → SAStrandSpace p1 p2 A' B' s
  /-- Initiator strands of protocol 2 (Rocq `SASS_Initc2`). -/
  | sassInitc2 (A B Na : T) (s : Strand) : p2 A B →
      SimpleAuthMaximalEncWithB.SAInitiatorStrand A B Na s → SAStrandSpace p1 p2 A' B' s
  /-- Responder strands of protocol 2 (Rocq `SASS_Respc2`). -/
  | sassRespc2 (A B Na : T) (s : Strand) : p2 A B →
      SimpleAuthMaximalEncWithB.SAResponderStrand A B Na s → SAStrandSpace p1 p2 A' B' s

/-! ## Proof of security: protocol 1

We now prove unilateral authentication properties of the protocol from the initiator
perspective. -/

section CompositionalSecurityProtocol1

/-- We consider all possible participants for protocol 1. -/
def p1_1 (_A' _B' : T) : Prop := True

/-- We consider all possible participants except pairs `A' B'` matching with `A B` or `B A`
for protocol 2. This ensures key-separation. -/
def p1_2 (A B A' B' : T) : Prop := ¬ ((A = A' ∧ B = B') ∨ (A = B' ∧ B = A'))

variable {s : Strand} {C : Bundle Strand} {A B Na : T}
variable (hinit : SimpleAuthMaximalEnc.SAInitiatorStrand A B Na s) (hsC : IsStrandOf s C)
  (hC : StrandspaceBundle C (SAStrandSpace p1_1 (p1_2 A B) A B))

include hC in
/-- `C` is a bundle. -/
theorem C_is_bundle : IsBundle C := hC.1

include hC in
/-- Every strand of `C` is in the composed strand space. -/
theorem C_is_SA : BundleInSS C (SAStrandSpace p1_1 (p1_2 A B) A B) := hC.2

/-! ### Non-injective agreement -/

include hC in
/-- The composition is the same as protocol 1. This result is due to the fact that the
maximal penetrator is able to simulate protocol 2. -/
theorem comp_is_protocol1 :
    StrandspaceBundle C (SimpleAuthMaximalEnc.SAStrandSpace A B) := by
  refine ⟨C_is_bundle hC, fun n hn ↦ ?_⟩
  cases C_is_SA hC n hn with
  | sassPen _ hpen => exact .sassPen _ hpen
  | sassInitc1 A' B' Na' _ _ hini => exact .sassInit1 A' B' Na' _ hini
  | sassRespc1 A' B' Na' _ _ hres => exact .sassResp1 A' B' Na' _ hres
  | sassInitc2 A' B' Na' _ _ hini =>
    exact .sassPen _ (SimpleAuthMaximalEncWithB.ini_penetrator hini)
  | sassRespc2 A' B' Na' _ hp1 hres =>
    exact .sassPen _ (SimpleAuthMaximalEncWithB.res_penetrator hp1 hres)

include hinit hsC hC in
/-- **Non-injective agreement** for protocol 1 in the composition. -/
theorem noninjective_agreement1 :
    ∃ s', SimpleAuthMaximalEnc.SAResponderStrand A B Na s' ∧ IsStrandOf s' C :=
  SimpleAuthMaximalEnc.noninjective_agreement hinit hsC (comp_is_protocol1 hC)

include hinit hsC hC in
/-- **Injective agreement** for protocol 1 in the composition. -/
theorem injective_agreement1 (huniq : OriginatesAtMostOnceIn C (Na : 𝔸)) :
    (∃ s', SimpleAuthMaximalEnc.SAResponderStrand A B Na s' ∧ IsStrandOf s' C) ∧
      ∀ s'', IsStrandOf s'' C → SimpleAuthMaximalEnc.SAInitiatorStrand A B Na s'' →
        s'' = s :=
  ⟨noninjective_agreement1 hinit hsC hC,
    SimpleAuthMaximalEnc.injectivity hinit hsC huniq A B⟩

end CompositionalSecurityProtocol1

/-! ## Proof of security: protocol 2

We now prove unilateral authentication properties of the protocol from the initiator
perspective. -/

section CompositionalSecurityProtocol2

-- just swap these

/-- We consider all possible participants for protocol 2. -/
def p2_2 (_A' _B' : T) : Prop := True

/-- We consider all possible participants except pairs `A' B'` matching with `A B` or `B A`
for protocol 1. This ensures key-separation. -/
def p2_1 (A B A' B' : T) : Prop := ¬ ((A = A' ∧ B = B') ∨ (A = B' ∧ B = A'))

variable {s : Strand} {C : Bundle Strand} {A B Na : T}
variable (hinit : SimpleAuthMaximalEncWithB.SAInitiatorStrand A B Na s) (hsC : IsStrandOf s C)
  (hC : StrandspaceBundle C (SAStrandSpace (p2_1 A B) p2_2 A B))

include hC in
/-- `C` is a bundle. -/
theorem C_is_bundle2 : IsBundle C := hC.1

include hC in
/-- Every strand of `C` is in the composed strand space. -/
theorem C_is_SA2 : BundleInSS C (SAStrandSpace (p2_1 A B) p2_2 A B) := hC.2

/-! ### Non-injective agreement -/

include hC in
/-- The composition is the same as protocol 2. This result is due to the fact that the
maximal penetrator is able to simulate protocol 1. -/
theorem comp_is_protocol2 :
    StrandspaceBundle C (SimpleAuthMaximalEncWithB.SAStrandSpace A B) := by
  refine ⟨C_is_bundle2 hC, fun n hn ↦ ?_⟩
  cases C_is_SA2 hC n hn with
  | sassPen _ hpen => exact .sassPen _ hpen
  | sassInitc1 A' B' Na' _ _ hini =>
    exact .sassPen _ (SimpleAuthMaximalEnc.ini_penetrator hini)
  | sassRespc1 A' B' Na' _ hp1 hres =>
    exact .sassPen _ (SimpleAuthMaximalEnc.res_penetrator hp1 hres)
  | sassInitc2 A' B' Na' _ _ hini => exact .sassInit2 A' B' Na' _ hini
  | sassRespc2 A' B' Na' _ _ hres => exact .sassResp2 A' B' Na' _ hres

include hinit hsC hC in
/-- **Non-injective agreement** for protocol 2 in the composition. -/
theorem noninjective_agreement2 :
    ∃ s', SimpleAuthMaximalEncWithB.SAResponderStrand A B Na s' ∧ IsStrandOf s' C :=
  SimpleAuthMaximalEncWithB.noninjective_agreement hinit hsC (comp_is_protocol2 hC)

include hinit hsC hC in
/-- **Injective agreement** for protocol 2 in the composition. -/
theorem injective_agreement (huniq : OriginatesAtMostOnceIn C (Na : 𝔸)) :
    (∃ s', SimpleAuthMaximalEncWithB.SAResponderStrand A B Na s' ∧ IsStrandOf s' C) ∧
      ∀ s'', IsStrandOf s'' C → SimpleAuthMaximalEncWithB.SAInitiatorStrand A B Na s'' →
        s'' = s :=
  ⟨noninjective_agreement2 hinit hsC hC,
    SimpleAuthMaximalEncWithB.injectivity hinit hsC A B huniq⟩

end CompositionalSecurityProtocol2

/-! ## Sanity check: one honest run of each protocol -/

namespace CompositionalSanity

/-- The initiator `A` (Rocq notation `A := Text 0`). -/
abbrev A : T := .text 0
/-- The responder `B` (Rocq notation `B := Text 1`). -/
abbrev B : T := .text 1
/-- The nonce `Na` (Rocq notation `Na := Text 2`). -/
abbrev Na : T := .text 2
/-- Protocol 2 runs between `A` and another responder: `p1_2 A B` excludes only `A B` and
`B A` (Rocq notation `B2 := Text 3`). -/
abbrev B2 : T := .text 3
/-- The nonce of protocol 2 (Rocq notation `Nb := Text 4`). -/
abbrev Nb : T := .text 4

/-- The initiator strand of protocol 1. -/
abbrev s_ini1 : Strand := (0, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)])
/-- The responder strand of protocol 1. -/
abbrev s_res1 : Strand := (1, [⊖ A ⋅ B ⋅ Na, ⊕ ⟪Na ⋅ A⟫_(SK A B)])
/-- The initiator strand of protocol 2. -/
abbrev s_ini2 : Strand := (2, [⊕ A ⋅ B2 ⋅ Nb, ⊖ ⟪Nb ⋅ B2⟫_(SK A B2)])
/-- The responder strand of protocol 2. -/
abbrev s_res2 : Strand := (3, [⊖ A ⋅ B2 ⋅ Nb, ⊕ ⟪Nb ⋅ B2⟫_(SK A B2)])

/-- One honest session of protocol 1 between `A` and `B`, then one of protocol 2 between `A`
and `B2`, in reverse construction order. -/
def C : Bundle Strand where
  nodes := [⟨s_ini1, 0⟩, ⟨s_res1, 0⟩, ⟨s_res1, 1⟩, ⟨s_ini1, 1⟩,
    ⟨s_ini2, 0⟩, ⟨s_res2, 0⟩, ⟨s_res2, 1⟩, ⟨s_ini2, 1⟩].reverse
  intra := [(⟨s_res1, 0⟩, ⟨s_res1, 1⟩), (⟨s_ini1, 0⟩, ⟨s_ini1, 1⟩),
    (⟨s_res2, 0⟩, ⟨s_res2, 1⟩), (⟨s_ini2, 0⟩, ⟨s_ini2, 1⟩)].reverse
  inter := [(⟨s_ini1, 0⟩, ⟨s_res1, 0⟩),   -- A → B   : A ⋅ B ⋅ Na
            (⟨s_res1, 1⟩, ⟨s_ini1, 1⟩),   -- B → A   : ⟪Na ⋅ A⟫_(SK A B)
            (⟨s_ini2, 0⟩, ⟨s_res2, 0⟩),   -- A → B2  : A ⋅ B2 ⋅ Nb
            (⟨s_res2, 1⟩, ⟨s_ini2, 1⟩)    -- B2 → A  : ⟪Nb ⋅ B2⟫_(SK A B2)
            ].reverse

/-- The four strands are legitimate roles of the two protocols. -/
theorem s_ini1_SA : SimpleAuthMaximalEnc.SAInitiatorStrand A B Na s_ini1 := by solve_role

/-- See `s_ini1_SA`. -/
theorem s_res1_SA : SimpleAuthMaximalEnc.SAResponderStrand A B Na s_res1 := by solve_role

/-- See `s_ini1_SA`. -/
theorem s_ini2_SA : SimpleAuthMaximalEncWithB.SAInitiatorStrand A B2 Nb s_ini2 := by
  solve_role

/-- See `s_ini1_SA`. -/
theorem s_res2_SA : SimpleAuthMaximalEncWithB.SAResponderStrand A B2 Nb s_res2 := by
  solve_role

/-- The participant predicates admit both sessions. -/
theorem p1_1_AB : p1_1 A B := trivial

/-- See `p1_1_AB`. -/
theorem p1_2_AB2 : p1_2 A B A B2 := by
  rintro (⟨_, h⟩ | ⟨h, _⟩) <;> simp at h

/-- See `p1_1_AB`. -/
theorem p2_2_AB2 : p2_2 A B2 := trivial

/-- See `p1_1_AB`. -/
theorem p2_1_AB : p2_1 A B2 A B := by
  rintro (⟨_, h⟩ | ⟨h, _⟩) <;> simp at h

/-- `C` is a bundle and every strand of `C` belongs to the composed strand space. -/
theorem C_is_strandspace_bundle :
    StrandspaceBundle C (SAStrandSpace p1_1 (p1_2 A B) A B) := by
  solve_strandspace_bundle using [s_ini1_SA, s_res1_SA, s_ini2_SA, s_res2_SA, p1_1_AB,
    p1_2_AB2, p2_2_AB2, p2_1_AB]

/-- `s_ini1` is a strand of `C`. -/
theorem s_ini1_strand_C : IsStrandOf s_ini1 C := by solve_is_strand_of

/-- `Na` is originated at most once (in fact exactly once, in `s_ini1`). -/
theorem C_Na_at_most_once : OriginatesAtMostOnceIn C (Na : 𝔸) := by solve_at_most_once_in

/-- The hypotheses of `injective_agreement1` hold at once, so the guarantee is not
vacuous. -/
theorem injective_agreement1_sanity :
    (∃ s', SimpleAuthMaximalEnc.SAResponderStrand A B Na s' ∧ IsStrandOf s' C) ∧
      ∀ s'', IsStrandOf s'' C → SimpleAuthMaximalEnc.SAInitiatorStrand A B Na s'' →
        s'' = s_ini1 :=
  injective_agreement1 s_ini1_SA s_ini1_strand_C C_is_strandspace_bundle C_Na_at_most_once

/-- The same `C` seen from protocol 2: the target pair is `A B2`, and the protocol 1 session
is admitted by `p2_1 A B2`. -/
theorem C_is_strandspace_bundle2 :
    StrandspaceBundle C (SAStrandSpace (p2_1 A B2) p2_2 A B2) := by
  solve_strandspace_bundle using [s_ini1_SA, s_res1_SA, s_ini2_SA, s_res2_SA, p1_1_AB,
    p1_2_AB2, p2_2_AB2, p2_1_AB]

/-- `s_ini2` is a strand of `C`. -/
theorem s_ini2_strand_C : IsStrandOf s_ini2 C := by solve_is_strand_of

/-- `Nb` is originated at most once (in fact exactly once, in `s_ini2`). -/
theorem C_Nb_at_most_once : OriginatesAtMostOnceIn C (Nb : 𝔸) := by solve_at_most_once_in

/-- The hypotheses of `injective_agreement` hold at once, so the guarantee is not
vacuous. -/
theorem injective_agreement2_sanity :
    (∃ s', SimpleAuthMaximalEncWithB.SAResponderStrand A B2 Nb s' ∧ IsStrandOf s' C) ∧
      ∀ s'', IsStrandOf s'' C → SimpleAuthMaximalEncWithB.SAInitiatorStrand A B2 Nb s'' →
        s'' = s_ini2 :=
  injective_agreement s_ini2_SA s_ini2_strand_C C_is_strandspace_bundle2 C_Nb_at_most_once

end CompositionalSanity

/-! ## Sanity check: a reflection attack without key separation

We exhibit the reflection attack that key separation rules out: without it, protocol 2 can
run between `A` and `B`, and the penetrator uses `A` as a protocol 2 responder to answer its
own protocol 1 challenge. No strand of `B` occurs in the bundle at all. -/

namespace CompositionalReflection

/-- The initiator `A` (Rocq notation `A := Text 0`). -/
abbrev A : T := .text 0
/-- The intended responder `B` (Rocq notation `B := Text 1`). -/
abbrev B : T := .text 1
/-- The nonce `Na` (Rocq notation `Na := Text 2`). -/
abbrev Na : T := .text 2

/-- The protocol 1 initiator strand of `A`. -/
abbrev s_ini : Strand := (0, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)])
/-- `A` again, as protocol 2 responder to a request it believes comes from `B`. -/
abbrev s_res : Strand := (1, [⊖ B ⋅ A ⋅ Na, ⊕ ⟪Na ⋅ A⟫_(SK B A)])
/-- The penetrator only reorders the names, which needs no key: separation of the
request. -/
abbrev s_sep1 : Strand := (2, [⊖ A ⋅ B ⋅ Na, ⊕ A ⋅ B, ⊕ Na])
/-- Separation of the names. -/
abbrev s_sep2 : Strand := (3, [⊖ A ⋅ B, ⊕ A, ⊕ B])
/-- Concatenation of the names, swapped. -/
abbrev s_cat1 : Strand := (4, [⊖ B, ⊖ A, ⊕ B ⋅ A])
/-- Concatenation of the swapped names with the nonce. -/
abbrev s_cat2 : Strand := (5, [⊖ B ⋅ A, ⊖ Na, ⊕ B ⋅ A ⋅ Na])

/-- The reflection attack. -/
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
            (⟨s_res, 1⟩, ⟨s_ini, 1⟩)      -- A → A : ⟪Na ⋅ A⟫_(SK A B)
            ].reverse

/-- `A` plays the protocol 1 initiator towards `B`. -/
theorem s_ini_SA : SimpleAuthMaximalEnc.SAInitiatorStrand A B Na s_ini := by solve_role

/-- `A` plays the protocol 2 responder for `B`. -/
theorem s_res_SA : SimpleAuthMaximalEncWithB.SAResponderStrand B A Na s_res := by solve_role

/-- No key separation: both protocols admit every pair of participants. -/
def any_pair (_A' _B' : T) : Prop := True

/-- `any_pair` holds for every pair. -/
theorem any_pair_holds (A' B' : T) : any_pair A' B' := trivial

/-- The Dolev-Yao strands of the penetrator are strands of the maximal one. -/
theorem DY_pen_is_maximal {s : Strand}
    (hs : PenetratorStrand (SimpleAuthMaximalEnc.KP_AB A B) s) :
    SAMaximalPenetratorStrand A B s :=
  SimpleAuthMaximalEnc.DY_is_SA_maximal_penetrator hs

/-- `C'` is a bundle of the composition without key separation. -/
theorem C'_is_strandspace_bundle :
    StrandspaceBundle C' (SAStrandSpace any_pair any_pair A B) := by
  solve_strandspace_bundle using [s_ini_SA, s_res_SA, DY_pen_is_maximal, any_pair_holds]

/-- `s_ini` is a strand of `C'`. -/
theorem s_ini_strand_C' : IsStrandOf s_ini C' := by solve_is_strand_of

/-- The oracle step: what `A` answers in protocol 2 is what `A` waits for in protocol 1,
since `SK B A = SK A B`. -/
theorem the_answer_is_the_challenge :
    unsTerm (⟨s_res, 1⟩ : Node Strand) = unsTerm (⟨s_ini, 1⟩ : Node Strand) := by
  decide

/-- And `B` is absent: no protocol 1 responder strand of `C'` has `B` answering `A`. -/
theorem no_responder_for_B :
    ¬ ∃ s, SimpleAuthMaximalEnc.SAResponderStrand A B Na s ∧ IsStrandOf s C' := by
  solve_no_strand

/-- So key separation is what excludes `C'`: with `p1_2 A B`, `noninjective_agreement1`
would give the missing responder. -/
theorem separation_excludes_C' :
    ¬ StrandspaceBundle C' (SAStrandSpace p1_1 (p1_2 A B) A B) := fun h ↦
  no_responder_for_B (noninjective_agreement1 s_ini_SA s_ini_strand_C' h)

end CompositionalReflection

end StrandsLean.Original.SimpleAuthMaximalEncComposition
