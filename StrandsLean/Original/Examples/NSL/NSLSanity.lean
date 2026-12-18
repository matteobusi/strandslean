/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/nsl/NSL_sanity.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.NSL.NSLAuthInitiator
public import StrandsLean.Original.Examples.NSL.NSLAuthResponder
public import StrandsLean.Original.Examples.NSL.NSLAuthResponderSimple
public import StrandsLean.Original.Examples.NSL.NSLSecrecyInitiator
public import StrandsLean.Original.Examples.NSL.NSLSecrecyResponder
public import StrandsLean.Original.Examples.NSL.NSLSecrecyResponderSimple

@[expose] public section

/-!
# Sanity checks for NSL

The NSL honest run, and a nonce-collapse attack on the responder, as concrete bundles on
which the hypotheses of the NSL guarantees are discharged by the tactics of
`SanityTactics.lean`.

## Main definitions

None: this file only states results about definitions of the files it imports.

## Main statements

* `NSLSanity.C`: one honest session; `C_is_bundle`, `C_is_NSL`, `s_ini_strand_C`,
  `s_res_strand_C`, `C_Na_at_most_once`, `C_Nb_at_most_once`, `Na_neq_Nb`: the hypotheses
  of the NSL guarantees hold on it, for the roles `s_ini_NSL`, `s_res_NSL`.
* `NSLResponderAttack.C'`: the penetrator makes `B` complete a session with nobody by
  choosing `Na = Nb`; `Nb_not_secret` and `no_initiator_for_A` show that responder
  secrecy and agreement fail when their hypothesis `Na ≠ Nb` does.

## Implementation notes

* Rocq's `Section`s with local `Notation`s (`A`, `B`, `s_ini`, …) become the namespaces
  `NSLSanity` and `NSLResponderAttack` with `abbrev`s, since the two sections reuse the
  same names for different terms.
* Rocq's `Hint Constructors NSL_StrandSpace penetrator_strand : sanity` is implicit in
  `solve_bundle_in_SS`, which tries the constructors of any inductive; the
  `Hint Resolve s_ini_NSL s_res_NSL : sanity` becomes `using [s_ini_NSL, s_res_NSL]`.
* The guarantee lemmas (`auth_initiator_sanity`, …) are proved by applying the guarantee
  to the hypotheses proved here, as in Rocq: what matters is that the term typechecks.

## References

* Rocq: `Original/Examples/nsl/NSL_sanity.v`.
-/

namespace StrandsLean.Original.NSL

open Node Bundle

namespace NSLSanity

/-! ### Sanity check: an honest run

We exhibit an honest protocol execution as a sanity check: the protocol executes and
satisfies all of the assumptions of the security lemmas. -/

/-- The initiator's name (Rocq notation `A`). -/
abbrev A : T := .text 0
/-- The responder's name (Rocq notation `B`). -/
abbrev B : T := .text 1
/-- The initiator's nonce (Rocq notation `Na`). -/
abbrev Na : T := .text 2
/-- The responder's nonce (Rocq notation `Nb`). -/
abbrev Nb : T := .text 3
/-- The names are `A` and `B` (Rocq notation `Tname`). -/
abbrev Tname : T → Prop := fun t ↦ t = .text 0 ∨ t = .text 1

/-- The initiator strand of the run (Rocq notation `s_ini`). -/
abbrev s_ini : Strand :=
  (0, [⊕ ⟪Na ⋅ A⟫_(PK B), ⊖ ⟪Na ⋅ Nb ⋅ B⟫_(PK A), ⊕ ⟪Nb⟫_(PK B)])

/-- The responder strand of the run (Rocq notation `s_res`). -/
abbrev s_res : Strand :=
  (1, [⊖ ⟪Na ⋅ A⟫_(PK B), ⊕ ⟪Na ⋅ Nb ⋅ B⟫_(PK A), ⊖ ⟪Nb⟫_(PK B)])

/-- One honest session, the three messages exchanged in order. The lists are reversed
because each `IndBundle` constructor conses onto their heads (Rocq `C`). -/
def C : Bundle Strand where
  nodes := [
    ⟨s_ini, 0⟩,
    ⟨s_res, 0⟩,
    ⟨s_res, 1⟩,
    ⟨s_ini, 1⟩,
    ⟨s_ini, 2⟩,
    ⟨s_res, 2⟩].reverse
  intra := [
    (⟨s_res, 0⟩, ⟨s_res, 1⟩),
    (⟨s_ini, 0⟩, ⟨s_ini, 1⟩),
    (⟨s_ini, 1⟩, ⟨s_ini, 2⟩),
    (⟨s_res, 1⟩, ⟨s_res, 2⟩)].reverse
  inter := [
    (⟨s_ini, 0⟩, ⟨s_res, 0⟩),  -- A → B : ⟪Na ⋅ A⟫_(PK B)
    (⟨s_res, 1⟩, ⟨s_ini, 1⟩),  -- B → A : ⟪Na ⋅ Nb ⋅ B⟫_(PK A)
    (⟨s_ini, 2⟩, ⟨s_res, 2⟩)   -- A → B : ⟪Nb⟫_(PK B)
    ].reverse

/-- The roles carry a premise: `Tname` must hold of the two names and not of the nonces.
This is where the choice of `Tname` is validated, since an empty one would leave the roles
uninhabited and the whole guarantee vacuous (Rocq `s_ini_NSL`). -/
theorem s_ini_NSL : NSLInitiatorStrand Tname A B Na Nb s_ini := by solve_role

/-- `s_res` is a responder strand (Rocq `s_res_NSL`). -/
theorem s_res_NSL : NSLResponderStrand Tname A B Na Nb s_res := by solve_role

/-- `C` is a bundle (Rocq `C_is_bundle`). -/
theorem C_is_bundle : IsBundle C := by ind_bundle

/-- `s_ini` is a strand of `C` (Rocq `s_ini_strand_C`). -/
theorem s_ini_strand_C : IsStrandOf s_ini C := by solve_is_strand_of

/-- `s_res` is a strand of `C` (Rocq `s_res_strand_C`). -/
theorem s_res_strand_C : IsStrandOf s_res C := by solve_is_strand_of

/-- `C` belongs to the NSL strand space for every set of penetrator keys
(Rocq `C_is_NSL`). -/
theorem C_is_NSL (KP : K → Prop) : BundleInSS C (NSLStrandSpace Tname KP) := by
  solve_bundle_in_SS using [s_ini_NSL, s_res_NSL]

/-- `C` is a bundle of the NSL strand space (not in Rocq: a test of
`solve_strandspace_bundle`). -/
example (KP : K → Prop) : StrandspaceBundle C (NSLStrandSpace Tname KP) := by
  solve_strandspace_bundle using [s_ini_NSL, s_res_NSL]

/-- `Na` is originated at most once, in fact exactly once at `⟨s_ini, 0⟩`
(Rocq `C_Na_at_most_once`). -/
theorem C_Na_at_most_once : OriginatesAtMostOnceIn C (Na : 𝔸) := by solve_at_most_once_in

/-- `Nb` is originated at most once, in fact exactly once at `⟨s_res, 1⟩`
(Rocq `C_Nb_at_most_once`). -/
theorem C_Nb_at_most_once : OriginatesAtMostOnceIn C (Nb : 𝔸) := by solve_at_most_once_in

/-- The two nonces differ (Rocq `Na_neq_Nb`). -/
theorem Na_neq_Nb : (Na : 𝔸) ≠ Nb := by decide

/-! Each conclusion below is what we already know by construction, since `C` is one honest
session. So, the important part is that the term typechecks, which is possible only if the
hypotheses of the guarantee hold at once, i.e., the guarantee is not vacuous. -/

/-- Initiator authentication, from `NSLAuthInitiator` (Rocq `auth_initiator_sanity`). -/
theorem auth_initiator_sanity :
    (∃ s₀ : Strand, NSLResponderStrand Tname A B Na Nb s₀ ∧ ∀ i, i < 2 → ⟨s₀, i⟩ ∈ C) ∧
    (∀ s' : Strand, IsStrandOf s' C → NSLInitiatorStrand Tname A B Na Nb s' → s' = s_ini) :=
  NSLAuthInitiator.injective_agreement s_ini_NSL s_ini_strand_C C_is_bundle (C_is_NSL _)
    C_Na_at_most_once

/-- Responder authentication, from `NSLAuthResponder` (Rocq `auth_responder_sanity`). -/
theorem auth_responder_sanity :
    (∃ s₀ : Strand, NSLInitiatorStrand Tname A B Na Nb s₀ ∧ IsStrandOf s₀ C) ∧
    (∀ s' : Strand, IsStrandOf s' C → NSLResponderStrand Tname A B Na Nb s' → s' = s_res) :=
  NSLAuthResponder.injective_agreement s_res_NSL s_res_strand_C C_is_bundle (C_is_NSL _)
    Na_neq_Nb C_Nb_at_most_once

/-- Responder authentication, from `NSLAuthResponderSimple`
(Rocq `auth_responder_simple_sanity`). -/
theorem auth_responder_simple_sanity :
    (∃ s₀ : Strand, NSLInitiatorStrand Tname A B Na Nb s₀ ∧ IsStrandOf s₀ C) ∧
    (∀ s' : Strand, IsStrandOf s' C → NSLResponderStrand Tname A B Na Nb s' → s' = s_res) :=
  NSLAuthResponderSimple.injective_agreement s_res_NSL s_res_strand_C C_is_bundle
    (C_is_NSL _) Na_neq_Nb C_Nb_at_most_once

/-- Initiator secrecy, from `NSLSecrecyInitiator` (Rocq `secrecy_initiator_sanity`). -/
theorem secrecy_initiator_sanity : ∀ m, m ∈ C → (Na : 𝔸) ≠ unsTerm m :=
  NSLSecrecyInitiator.secrecy_of_Na_neq s_ini_NSL s_ini_strand_C C_is_bundle (C_is_NSL _)
    C_Na_at_most_once

/-- Initiator secrecy, from `NSLSecrecyInitiatorSimple`
(Rocq `secrecy_initiator_simple_sanity`). -/
theorem secrecy_initiator_simple_sanity : ∀ m, m ∈ C → (Na : 𝔸) ≠ unsTerm m :=
  NSLSecrecyInitiatorSimple.secrecy_of_Na_neq s_ini_NSL s_ini_strand_C C_is_bundle
    (C_is_NSL _) C_Na_at_most_once

/-- Responder secrecy, from `NSLSecrecyResponder` (Rocq `secrecy_responder_sanity`). -/
theorem secrecy_responder_sanity : ∀ m, m ∈ C → (Nb : 𝔸) ≠ unsTerm m :=
  NSLSecrecyResponder.secrecy_of_Nb_neq s_res_NSL s_res_strand_C C_is_bundle (C_is_NSL _)
    Na_neq_Nb C_Nb_at_most_once

/-- Responder secrecy, from `NSLSecrecyResponderSimple`
(Rocq `secrecy_responder_simple_sanity`). -/
theorem secrecy_responder_simple_sanity : ∀ m, m ∈ C → (Nb : 𝔸) ≠ unsTerm m :=
  NSLSecrecyResponderSimple.secrecy_of_Nb_neq s_res_NSL s_res_strand_C C_is_bundle
    (C_is_NSL _) Na_neq_Nb C_Nb_at_most_once

/-- `s_ini` is the only initiator strand of `C` with these parameters (not in Rocq: a test
of `solve_unique_strand`; the guarantees prove it in general). -/
example : ∀ s, IsStrandOf s C → NSLInitiatorStrand Tname A B Na Nb s → s = s_ini := by
  solve_unique_strand

/-- `Na` originates at `⟨s_ini, 0⟩` (not in Rocq: a test of `solve_originates`). -/
example : Originates (Na : 𝔸) (⟨s_ini, 0⟩ : Node Strand) := by solve_originates

/-- `Nb` cannot originate at the first node of `s_ini` (not in Rocq: a test of
`origin_to_mpt`). -/
example (h : Originates (Nb : 𝔸) (⟨s_ini, 0⟩ : Node Strand)) : False := by
  origin_to_mpt h

end NSLSanity

namespace NSLResponderAttack

/-! ### Sanity check: a nonce collapse

We exhibit an attack as a second sanity check: responder secrecy and responder agreement
both fail exactly when their common hypothesis `Na ≠ Nb` does. The penetrator chooses a
nonce `N`, sends it to `B` as `Na`, and `B` picks the same `N` as `Nb`, so `Nb` is
originated by the penetrator itself. Freshness still holds, since
`OriginatesAtMostOnceIn` bounds how many nodes originate `Nb` but not which ones, so an
origination by the penetrator satisfies it. No initiator strand occurs in the bundle, so
`B` completes a session with nobody. -/

/-- The initiator's name (Rocq notation `A`). -/
abbrev A : T := .text 0
/-- The responder's name (Rocq notation `B`). -/
abbrev B : T := .text 1
/-- The nonce chosen by the penetrator and by `B` (Rocq notation `N`). -/
abbrev N : T := .text 2
/-- The names are `A` and `B` (Rocq notation `Tname`). -/
abbrev Tname : T → Prop := fun t ↦ t = .text 0 ∨ t = .text 1

/-- The responder strand, with the same nonce for `Na` and `Nb` (Rocq notation `s_res`). -/
abbrev s_res : Strand :=
  (1, [⊖ ⟪N ⋅ A⟫_(PK B), ⊕ ⟪N ⋅ N ⋅ B⟫_(PK A), ⊖ ⟪N⟫_(PK B)])

-- the penetrator mints `N` and takes `PK B` once each, and both nodes feed both
-- encryptions
/-- The penetrator mints `N` (Rocq notation `s_N`). -/
abbrev s_N : Strand := (2, [⊕ N])
/-- The penetrator emits `A` (Rocq notation `s_A`). -/
abbrev s_A : Strand := (3, [⊕ A])
/-- The penetrator concatenates `N` and `A` (Rocq notation `s_cat`). -/
abbrev s_cat : Strand := (4, [⊖ N, ⊖ A, ⊕ N ⋅ A])
/-- The penetrator emits `PK B` (Rocq notation `s_kB`). -/
abbrev s_kB : Strand := (5, [⊕ ↑(PK B)])
/-- The penetrator encrypts `N ⋅ A` with `PK B` (Rocq notation `s_enc1`). -/
abbrev s_enc1 : Strand := (6, [⊖ ↑(PK B), ⊖ N ⋅ A, ⊕ ⟪N ⋅ A⟫_(PK B)])
/-- The penetrator encrypts `N` with `PK B` (Rocq notation `s_enc2`). -/
abbrev s_enc2 : Strand := (7, [⊖ ↑(PK B), ⊖ N, ⊕ ⟪N⟫_(PK B)])

/-- The attack bundle (Rocq `C'`). -/
def C' : Bundle Strand where
  nodes := [
    ⟨s_N, 0⟩,
    ⟨s_A, 0⟩,
    ⟨s_cat, 0⟩, ⟨s_cat, 1⟩, ⟨s_cat, 2⟩,
    ⟨s_kB, 0⟩,
    ⟨s_enc1, 0⟩, ⟨s_enc1, 1⟩, ⟨s_enc1, 2⟩,
    ⟨s_res, 0⟩, ⟨s_res, 1⟩,  -- the second message is sent and nobody receives it
    ⟨s_enc2, 0⟩, ⟨s_enc2, 1⟩, ⟨s_enc2, 2⟩,
    ⟨s_res, 2⟩].reverse
  intra := [
    (⟨s_cat, 0⟩, ⟨s_cat, 1⟩), (⟨s_cat, 1⟩, ⟨s_cat, 2⟩),
    (⟨s_enc1, 0⟩, ⟨s_enc1, 1⟩), (⟨s_enc1, 1⟩, ⟨s_enc1, 2⟩),
    (⟨s_res, 0⟩, ⟨s_res, 1⟩),
    (⟨s_enc2, 0⟩, ⟨s_enc2, 1⟩), (⟨s_enc2, 1⟩, ⟨s_enc2, 2⟩),
    (⟨s_res, 1⟩, ⟨s_res, 2⟩)].reverse
  inter := [
    (⟨s_N, 0⟩, ⟨s_cat, 0⟩),      -- P → P : N
    (⟨s_A, 0⟩, ⟨s_cat, 1⟩),      -- P → P : A
    (⟨s_kB, 0⟩, ⟨s_enc1, 0⟩),    -- P → P : PK B
    (⟨s_cat, 2⟩, ⟨s_enc1, 1⟩),   -- P → P : N ⋅ A
    (⟨s_enc1, 2⟩, ⟨s_res, 0⟩),   -- P → B : ⟪N ⋅ A⟫_(PK B)
    (⟨s_kB, 0⟩, ⟨s_enc2, 0⟩),    -- P → P : PK B, the same node again
    (⟨s_N, 0⟩, ⟨s_enc2, 1⟩),     -- P → P : N, the same node again
    (⟨s_enc2, 2⟩, ⟨s_res, 2⟩)    -- P → B : ⟪N⟫_(PK B)
    ].reverse

/-- `B` is a legitimate responder, with the same nonce as `Na` and `Nb`
(Rocq `s_res_NSL'`). -/
theorem s_res_NSL' : NSLResponderStrand Tname A B N N s_res := by solve_role

/-- `C'` is a bundle (Rocq `C'_is_bundle`). -/
theorem C'_is_bundle : IsBundle C' := by ind_bundle

/-- `s_res` is a strand of `C'` (Rocq `s_res_strand_C'`). -/
theorem s_res_strand_C' : IsStrandOf s_res C' := by solve_is_strand_of

/-- Nothing here breaks the rules: every strand of `C'` belongs to the NSL strand space,
for every set of penetrator keys that contains the public key of `B`
(Rocq `C'_is_NSL`). -/
theorem C'_is_NSL (KP : K → Prop) (hK : KP (PK B)) :
    BundleInSS C' (NSLStrandSpace Tname KP) := by
  solve_bundle_in_SS using [s_res_NSL']

/-- The set of penetrator keys of the responder's secrecy guarantee contains the public key
of `B` (Rocq `PK_B_pen_secrecy`). -/
theorem PK_B_pen_secrecy : NSLSecrecyResponder.KP_AB A B (PK B) := by
  constructor <;> decide

/-- The set of penetrator keys of the responder's authentication guarantee contains the
public key of `B` (Rocq `PK_B_pen_auth`). -/
theorem PK_B_pen_auth : NSLAuthResponder.KP_A A (PK B) := by
  unfold NSLAuthResponder.KP_A
  decide

/-- Freshness holds: `N` originates once, at `⟨s_N, 0⟩`, a penetrator node
(Rocq `C'_N_at_most_once`). -/
theorem C'_N_at_most_once : OriginatesAtMostOnceIn C' (N : 𝔸) := by solve_at_most_once_in

/-- `Nb` is on the network in the clear, at the node where the penetrator mints it
(Rocq `Nb_in_the_clear`). -/
theorem Nb_in_the_clear :
    (⟨s_N, 0⟩ : Node Strand) ∈ C' ∧ unsTerm (⟨s_N, 0⟩ : Node Strand) = (N : 𝔸) :=
  ⟨by indb_in, rfl⟩

/-- Secrecy fails: `Nb` is the term of a node of `C'`. Every other hypothesis of
`NSLSecrecyResponder.secrecy_of_Nb_neq` holds above, so the guarantee does not apply only
because `Na` and `Nb` collapse into `N` (Rocq `Nb_not_secret`). -/
theorem Nb_not_secret : ¬ ∀ m, m ∈ C' → (N : 𝔸) ≠ unsTerm m := fun h ↦
  h _ Nb_in_the_clear.1 Nb_in_the_clear.2.symm

/-- Agreement fails too: no initiator strand of `C'` has `A` talking to `B`. Again every
other hypothesis of `NSLAuthResponder.injective_agreement` holds above
(Rocq `no_initiator_for_A`). -/
theorem no_initiator_for_A :
    ¬ ∃ s₀, NSLInitiatorStrand Tname A B N N s₀ ∧ IsStrandOf s₀ C' := by
  solve_no_strand

/-- `N` originates at two nodes of the ill-formed variant of `C'` where `B` also mints
it (not in Rocq: a test of `refute_at_most_once_in`). -/
example : ¬ OriginatesAtMostOnceIn
    ⟨[⟨s_N, 0⟩, ⟨(8, [⊕ ↑N]), 0⟩], [], []⟩ (N : 𝔸) := by
  refute_at_most_once_in ⟨s_N, 0⟩ ⟨(8, [⊕ ↑N]), 0⟩

end NSLResponderAttack

end StrandsLean.Original.NSL
