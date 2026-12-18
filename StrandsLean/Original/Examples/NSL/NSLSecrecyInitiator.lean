/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/nsl/NSL_secrecy_initiator.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.NSL.NSLInitiator

@[expose] public section

/-!
# NSL: secrecy of the initiator's nonce

If `s` is an initiator strand of NSL with parameters `A`, `B`, `Na`, `Nb` in a bundle `C`
of the NSL strand space where the penetrator does not know the private keys of `A` and
`B`, and `Na` originates at most once in `C`, then `Na` only ever travels inside the
protocol messages encrypted for `A` or `B`: in particular, it never travels in clear.

## Main definitions

* `KP_AB A B`: the penetrator keys, all but the private keys of `A` and `B`
  (Rocq `K__P_AB`).
* `Protected A B Na t`: `t` contains `Na` only inside protocol messages for `A` or `B`
  (Rocq `protected`).
* `NSp A B Na`, `ns`: the terms containing `Na` unprotected, and the nodes of `C` with such
  a term (set `S` of Lemma 4.4 of [S&P'98]; Rocq `NSp`, `NS`).

## Main statements

* `pair_not_regular_NSp_r`: regular strands never build pairs with a protected component.
* `NS_no_minimal`: `ns` has no minimal node.
* `initiator_secrecy`, `secrecy_of_Na_neq`: secrecy of `Na`.

## Implementation notes

* `protected` is a Lean keyword, hence `Protected`; it takes `A B Na` explicitly, like
  every definition depending on Rocq section variables.
* Rocq proves `protected_dec`, `protected_prop_dec1`, `protected_prop_dec2` and `NSp_dec`
  constructively to filter the nodes of `C`; here the `DecidablePred` instance of `NSp` is
  classical (no computation on it is ever needed).
* The case analyses follow Rocq: penetrator strands (cases M, S, E, D of Lemma 4.4),
  initiator and responder strands, each reduced by the MPT characterization and
  `simplify_prop`.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Section 4.
* Rocq: `Original/Examples/nsl/NSL_secrecy_initiator.v`.
-/

namespace StrandsLean.Original.NSL.NSLSecrecyInitiator

open Node Bundle NSLInitiator

/-- The penetrator knows all keys but the private keys of `A` and `B` (Rocq `K__P_AB`). -/
def KP_AB (A B : T) (k : K) : Prop := k ≠ (PK A)⁻¹ ∧ k ≠ (PK B)⁻¹

/-- `t` contains `Na` only inside protocol messages for `A` or `B` (Rocq `protected`):
the first message `⟪Na ⋅ A⟫_(PK B)`, the second `⟪Na ⋅ g' ⋅ B⟫_(PK A)`, and the third
`⟪Na⟫_(PK B)` (which covers a responder using `Na` as its own nonce). Atoms are not
protected. -/
def Protected (A B Na : T) : 𝔸 → Prop
  | .τ | .text _ | .key _ => False
  | ⟪g ⋅ g' ⋅ h⟫_k =>
    (k = PK A ∧ h = B ∧ g = Na) ∨ Protected A B Na g ∨ Protected A B Na g' ∨
      Protected A B Na h
  | ⟪g ⋅ h⟫_k => (k = PK B ∧ h = A ∧ g = Na) ∨ Protected A B Na g ∨ Protected A B Na h
  | ⟪g⟫_k => (k = PK B ∧ g = Na) ∨ Protected A B Na g
  | g ⋅ h => Protected A B Na g ∨ Protected A B Na h

/-- The terms containing `Na` unprotected (Rocq `NSp`). -/
def NSp (A B Na : T) (t : 𝔸) : Prop := (Na : 𝔸) ⊏ t ∧ ¬ Protected A B Na t

open Classical in
/-- `NSp` is decidable, classically (Rocq `NSp_dec`). -/
noncomputable instance instDecidablePredNSp (A B Na : T) : DecidablePred (NSp A B Na) :=
  Classical.decPred _

/-- The nodes of `C` whose term contains `Na` unprotected (set `S` of Lemma 4.4 of
[S&P'98], Rocq `NS`). -/
noncomputable abbrev ns (A B Na : T) (C : Bundle Strand) : List (Node Strand) :=
  nodesWith (NSp A B Na) C

/-- Membership in `ns` (Rocq `NS_iff_inC_NSp`). -/
theorem NS_iff_inC_NSp {A B Na : T} {C : Bundle Strand} {n : Node Strand} :
    n ∈ ns A B Na C ↔ n ∈ C ∧ NSp A B Na (unsTerm n) :=
  N_iff_inC_p

variable {s : Strand} {A B Na Nb : T} {Tname : T → Prop} {C : Bundle Strand}

/-- Encrypting a protected term keeps it protected. -/
theorem protected_encr {k : K} {h : 𝔸} (hp : Protected A B Na h) :
    Protected A B Na ⟪h⟫_k := by
  rcases h with _ | _ | _ | _ | ⟨_ | _ | _ | _ | _, _⟩ <;> simp only [Protected] at hp ⊢ <;>
    tauto

/-- If `⟪h⟫_k` is protected but `h` is not, then `k` is the public key of `A` or `B`. -/
theorem protected_encr_key {k : K} {h : 𝔸} (hp : Protected A B Na ⟪h⟫_k)
    (hnp : ¬ Protected A B Na h) : k = PK A ∨ k = PK B := by
  rcases h with _ | _ | _ | _ | ⟨_ | _ | _ | _ | _, _⟩ <;> simp only [Protected] at hp hnp <;>
    tauto

section SecrecyInitiatorGuarantee

variable (hs : NSLInitiatorStrand Tname A B Na Nb s) (hsC : IsStrandOf s C) (hC : IsBundle C)
  (hNSL : BundleInSS C (NSLStrandSpace Tname (KP_AB A B)))

include hC hNSL in
/-- Regular strands never build a pair `g ⋅ h` with a protected component: the minimal
node of `nwpPair` is a penetrator node (the initiator's version of Lemma 4.11 of [S&P'98],
Rocq `pair_not_regular_NSp_r`). -/
theorem pair_not_regular_NSp_r :
    PairNotRegularH (KP_AB A B) C (fun t ↦ ¬ Protected A B Na t) ∧
    PairNotRegularG (KP_AB A B) C (fun t ↦ ¬ Protected A B Na t) := by
  constructor <;>
  · intro g h ⟨sn, j⟩ n' hprot hin hmin
    have hnC := (NWp_pair_iff_inC_NWp_pair.mp hin).1
    rcases hNSL _ hnC with hpen | hrole | hrole
    · exact hpen
    all_goals
      dsimp only at hrole
      cases hrole
      have hmpt := minimal_NWp_pair_then_mpt hC g h _ rfl hin hmin
      simp only [Mpt, Mpti, PPair, strands_simp] at hmpt
      simplify_prop in hmpt
      all_goals simp [Protected] at hprot

-- the closing tactics are shared by goals on which they behave differently
set_option linter.unusedTactic false in
include hs hsC hC hNSL in
/-- The set `ns` has no minimal node, if `Na` originates at most once in `C`
(Lemma 4.4 of [S&P'98] for the initiator's nonce, Rocq `NS_no_minimal`). -/
theorem NS_no_minimal (hamo : OriginatesAtMostOnceIn C (Na : 𝔸)) (m : Node Strand)
    (hin : m ∈ ns A B Na C) : ¬ IsMinimal (BundleLe C.edges) m (ns A B Na C) := by
  intro hmin
  have hmC := (NS_iff_inC_NSp.mp hin).1
  -- if `Na` originates at `m`, then `m = ⟨s, 0⟩`, whose trace is an initiator's one
  have horig_s0 {n : Node Strand} (hn : n ∈ C) (ho : Originates (Na : 𝔸) n) :
      n = ⟨s, 0⟩ := originates_Na_implies_s0 hs hsC hamo hn ho
  obtain ⟨sm, j⟩ := m
  rcases hNSL _ hmC with hpen | hrole | hrole
  · -- penetrator strands
    dsimp only at hpen
    have hpen' := hpen
    cases hpen with
    | ptM t i => ?_ | ptF g i => ?_ | ptT g i => ?_ | ptC g h i => ?_ | ptS g h i => ?_
    | ptK k hk i => ?_ | ptE k h i => ?_ | ptD k h i => ?_
    all_goals
      have hmpt := minimal_N_then_mpt hC rfl hin hmin
      simp only [Mpt, Mpti, NSp, strands_simp] at hmpt
      simplify_prop in hmpt
    all_goals try simp only [Protected] at *
    all_goals try tauto
    case ptM =>
      -- case M: `Na` originates on a penetrator strand
      have heq := horig_s0 hmC (index_0_positive_originates (by simp [unsTerm, term,
        eq_then_sub]) trivial rfl)
      cases hs; simp at heq
    case ptS.inl =>
      -- case S, the left component: the pair was built by the penetrator
      have hph : Protected A B Na h := by tauto
      exact @penetrator_pair_not_minimal_g (KP_AB A B) ((Na : 𝔸) ⊏ ·) (¬ Protected A B Na ·)
        (instDecidablePredNSp A B Na) C hC g h _ hpen' rfl hmC ⟨Hand0, Hand3, not_not.mpr hph⟩
        (pair_not_regular_NSp_r hC hNSL).1 hmin
    case ptS.inr =>
      -- case S, the right component: the pair was built by the penetrator
      have hpg : Protected A B Na g := by tauto
      exact @penetrator_pair_not_minimal_h (KP_AB A B) ((Na : 𝔸) ⊏ ·) (¬ Protected A B Na ·)
        (instDecidablePredNSp A B Na) C hC g h _ hpen' rfl hmC ⟨Hand2, Hand4, not_not.mpr hpg⟩
        (pair_not_regular_NSp_r hC hNSL).2 hmin
    case ptE =>
      -- case E: encrypting a protected term yields a protected term
      exact Hand3 (protected_encr (by tauto))
    case ptD =>
      -- case D: decrypting needs the private key of `A` or `B`, unknown to the penetrator
      have hkey := protected_encr_key (k := k) (h := h) (by tauto) Hand3
      have hin0 : (⟨(i, [⊖ ↑k⁻¹, ⊖ ⟪h⟫_k, ⊕ h]), 0⟩ : Node Strand) ∈ C :=
        index_lt_strand_implies_is_node_of hC (n' := ⟨_, 2⟩) (by simp) rfl hmC
      have hA := penetrator_never_learn_secure_decryption_key hC (KP_AB A B) _ h k (PK A)
        (inv_PK_U_never_originates_regular hNSL A) hpen' rfl hin0
        (by simp [PenetratorKey, KP_AB])
      have hB := penetrator_never_learn_secure_decryption_key hC (KP_AB A B) _ h k (PK B)
        (inv_PK_U_never_originates_regular hNSL B) hpen' rfl hin0
        (by simp [PenetratorKey, KP_AB])
      tauto
  all_goals
    -- regular strands: either the term is protected, or `Na` originates at `m`, which is
    -- then the first node of `s`, and the traces do not match
    dsimp only at hrole
    cases hrole
    have hmpt := minimal_N_then_mpt hC rfl hin hmin
    simp only [Mpt, Mpti, NSp, Protected, strands_simp] at hmpt
    simplify_prop in hmpt
    all_goals first
      | tauto
      | have heq := horig_s0 hmC (by
          rw [originates_iff_forall_lt]
          simp [Occurs, unsTerm, term, IsPositive]
          all_goals tauto)
        cases hs
        simp [UTerms.PKerase] at heq
        all_goals tauto

include hs hsC hC hNSL in
/-- Secrecy of `Na`: every term of `C` containing `Na` contains it protected
(Rocq `initiator_secrecy`). -/
theorem initiator_secrecy (hamo : OriginatesAtMostOnceIn C (Na : 𝔸)) (m : Node Strand)
    (hm : m ∈ C) (hsub : (Na : 𝔸) ⊏ unsTerm m) : Protected A B Na (unsTerm m) := by
  by_contra hp
  -- otherwise `ns` is nonempty, hence it has a minimal node
  have hin : m ∈ ns A B Na C := NS_iff_inC_NSp.mpr ⟨hm, hsub, hp⟩
  obtain ⟨m', hin', hmin'⟩ := exists_minimal_bundle hC (List.ne_nil_of_mem hin)
  exact NS_no_minimal hs hsC hC hNSL hamo m' hin' hmin'

include hs hsC hC hNSL in
/-- `Na` never travels in clear (Rocq `secrecy_of_Na_neq`). -/
theorem secrecy_of_Na_neq (hamo : OriginatesAtMostOnceIn C (Na : 𝔸)) (m : Node Strand)
    (hm : m ∈ C) : (Na : 𝔸) ≠ unsTerm m := by
  intro heq
  have hp := initiator_secrecy hs hsC hC hNSL hamo m hm (heq ▸ eq_then_sub _)
  rw [← heq] at hp
  simp [Protected] at hp

end SecrecyInitiatorGuarantee

end StrandsLean.Original.NSL.NSLSecrecyInitiator
