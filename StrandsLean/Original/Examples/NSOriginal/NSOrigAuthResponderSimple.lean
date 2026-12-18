/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/ns_original/NS_orig_auth_responder_simple.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.NSOriginal.NSOrigInitiator
public import StrandsLean.Original.Examples.NSOriginal.NSOrigResponder

@[expose] public section

/-!
# Responder's guarantee in the original Needham-Schroeder protocol

The authentication guarantee of the responder `B` of the original NS protocol, as in
Section 4 of the S&P paper, and Lowe's attack as a sanity check.

If a responder strand `s` with parameters `A`, `B`, `Na`, `Nb` is in a bundle `C` where the
penetrator does not know the private key of `A` and `Nb` is fresh, then an initiator strand
with parameters `A`, `B'`, `Na`, `Nb` is in `C`, for some `B'`: the initiator `A` may
believe it is talking to `B' ≠ B`. This is exactly Lowe's attack, which motivated the NSL
fix, and it is not excluded by the guarantee: the binding of `B` is missing.

## Main definitions

* `KP_A A`: the penetrator keys, all but the private key of `A` (Rocq `K__P_A`).
* `Protected A Na Nb t`: `t` does not reveal `Nb`, except inside the second protocol
  message `⟪Na ⋅ Nb⟫_(PK A)` (Rocq `protected`).
* `NSp A Na Nb`, `ns C A Na Nb`: the terms that are not protected, and the nodes of `C`
  carrying them, i.e. the set `S` of Lemma 4.4 of the S&P paper (Rocq `NSp`, `NS`).

## Main statements

* `NS_non_empty`, `NS_has_minimal`: first part of Lemma 4.4, `S` has a minimal node.
* `noninjective_agreement`: Proposition 4.2, non-injective agreement without the binding of
  the responder's name.
* `injective_agreement_orig`: Proposition 4.8, injective agreement as in the S&P paper.
* `injectivity`, `injective_agreement`: injective agreement in the StrandsRocq form, with no
  extra assumption with respect to non-injective agreement.
* `NSResponderSanity.injective_agreement_sanity`: Lowe's attack satisfies all the hypotheses
  of `injective_agreement`.

## Implementation notes

* Rocq's section hypotheses `s_is_NS_resp`, `s_strand_of_C`, `C_is_bundle`, `C_is_NS`
  become the section variables `hresp`, `hsC`, `hC`, `hNS`, explicit arguments (in this
  order) of the results that use them.
* `protected` is a Lean keyword, hence `Protected` (a `Prop`-valued definition). Rocq's
  nested pattern `⟨ g ⋅ g' ⟩_(k) => (k = PK A /\ g = $Na /\ g' = $Nb) \/ (protected g /\
  protected g')`, followed by the catch-all `⟨g⟩_(k) => protected g`, is written as the
  single equation `⟪g⟫_k => (k = PK A ∧ g = Na ⋅ Nb) ∨ Protected g`, which is equivalent
  (`protected_encr_join`) and makes the decidability instance a plain structural recursion.
* `protected_dec`, `dec_protected`, `NSp_dec` become `DecidablePred` instances; Rocq's
  partial instantiations `NS`, `NS_iff_inC_NSp`, `minimal_NS_then_mpt` of `MinimalMPT`
  become an `abbrev` and two theorems; the `Definition NS_has_minimal` is a theorem.
* The proof of `noninjective_agreement` follows Rocq: the MPT characterization of the
  minimal node of `S`, unfolded by `simp only [Mpt, Mpti, NSp, Protected, strands_simp]`
  and split by `simplify_prop … using decidability`; every surviving case is closed either
  by the penetrator never learning the private key of `A`, or by `Nb` originating at most
  once (`originates_Nb_implies_c`), or it is the expected initiator strand. The role
  premises (`Tname`) are destructured first, so that `simplify_prop` closes the cases where
  a name would equal the nonce `Nb`.
* Rocq's `exists ! s B', P` is `∃! s, ∃! B', P`, written `∃! s : Strand, ∃! B' : T, P`
  (Lean rejects the multi-binder form as ambiguous).
* The sanity section (Rocq `Section NSResponderSanity` with local `Notation`s) becomes the
  namespace `NSResponderSanity` with `abbrev`s. Rocq's `Hint Constructors`/`Hint Resolve`
  are implicit in, or passed to, `solve_bundle_in_SS`.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Section 4 (Lemma 4.4, Propositions 4.2 and 4.8).
* G. Lowe, *Breaking and fixing the Needham-Schroeder public-key protocol using FDR*,
  TACAS 1996.
* Rocq: `Original/Examples/ns_original/NS_orig_auth_responder_simple.v`.
-/

namespace StrandsLean.Original.NSOriginal

open Node Bundle Initiator Responder

/-- The penetrator knows every key except the private key of `A` (Rocq `K__P_A`). -/
def KP_A (A : T) (k : K) : Prop := k ≠ (PK A)⁻¹

/-- `KP_A A` is decidable. -/
instance (A : T) : DecidablePred (KP_A A) := fun k ↦ inferInstanceAs (Decidable (k ≠ _))

/-! ### The responder's guarantee -/

section auth_responder_guarantee

/-! We define the set `ns` in terms of a characteristic predicate `NSp`. This set
corresponds to the set `S` of Lemma 4.4. We exploit the MPT library that provides a
characterization of minimal elements as a single `Prop` which can be easily destructed and
analyzed.

This technique does not require the property that regular strands never originate pairs
`g ⋅ h` such that `s1 ⊏ h` or `s1 ⊏ g`, as done in the original strand spaces paper. It
leverages the fact that `Nb` is secret before `s2`. -/

variable (A Na Nb : T) in
/-- The term does not reveal `Nb`, except inside the second protocol message
`⟪Na ⋅ Nb⟫_(PK A)`, which only `A` can decrypt (Rocq `protected`). -/
def Protected : 𝔸 → Prop
  | .τ | .key _ => True
  | .text t => t ≠ Nb
  -- the second protocol message
  | ⟪g⟫_k => (k = PK A ∧ g = Na ⋅ Nb) ∨ Protected g
  | g ⋅ h => Protected g ∧ Protected h

/-- The equation of Rocq `protected` on an encrypted pair. -/
theorem protected_encr_join (A Na Nb : T) (k : K) (g g' : 𝔸) :
    Protected A Na Nb ⟪g ⋅ g'⟫_k ↔
      (k = PK A ∧ g = Na ∧ g' = Nb) ∨ (Protected A Na Nb g ∧ Protected A Na Nb g') := by
  simp [Protected]

/-- `Protected` is decidable (Rocq `protected_dec`, `dec_protected`). -/
instance instDecidableProtected (A Na Nb : T) : DecidablePred (Protected A Na Nb)
  | .τ | .key _ => inferInstanceAs (Decidable True)
  | .text t => inferInstanceAs (Decidable (t ≠ Nb))
  | ⟪g⟫_k =>
    have := instDecidableProtected A Na Nb g
    inferInstanceAs (Decidable ((k = PK A ∧ g = Na ⋅ Nb) ∨ Protected A Na Nb g))
  | g ⋅ h =>
    have := instDecidableProtected A Na Nb g
    have := instDecidableProtected A Na Nb h
    inferInstanceAs (Decidable (Protected A Na Nb g ∧ Protected A Na Nb h))

variable (A Na Nb : T) in
/-- The term is not protected (Rocq `NSp`). -/
def NSp (t : 𝔸) : Prop := ¬ Protected A Na Nb t

/-- `NSp` is decidable (Rocq `NSp_dec`). -/
instance (A Na Nb : T) : DecidablePred (NSp A Na Nb) := fun _ ↦
  inferInstanceAs (Decidable (¬ _))

variable {s : Strand} {C : Bundle Strand} {A B Na Nb : T} {Tname : T → Prop}
variable (hresp : NSResponderStrand Tname A B Na Nb s) (hsC : IsStrandOf s C)
  (hC : IsBundle C) (hNS : BundleInSS C (NSStrandSpace Tname (KP_A A)))

variable (C A Na Nb) in
/-- The nodes of `C` whose term is not protected: the set `S` of Lemma 4.4 (Rocq `NS`). -/
abbrev ns : List (Node Strand) := nodesWith (NSp A Na Nb) C

/-- Membership in `ns` (Rocq `NS_iff_inC_NSp`). -/
theorem NS_iff_inC_NSp {n : Node Strand} :
    n ∈ ns C A Na Nb ↔ n ∈ C ∧ NSp A Na Nb (unsTerm n) :=
  N_iff_inC_p

include hC in
/-- A minimal node of `ns` is the minimal positive node of its trace whose term is not
protected: the characterization through the MPT library (Rocq `minimal_NS_then_mpt`). -/
theorem minimal_NS_then_mpt {α : List (SignedTerm 𝔸)} {n : Node Strand}
    (htr : α = tr n.strand) (hin : n ∈ ns C A Na Nb)
    (hmin : IsMinimal (BundleLe C.edges) n (ns C A Na Nb)) :
    Mpt n α.length α (NSp A Na Nb) :=
  minimal_N_then_mpt hC htr hin hmin

include hresp hsC in
/-- First part of Lemma 4.4: `ns` is not empty, since the last node of `s` receives
`⟪Nb⟫_(PK B)`, which is not protected (Rocq `NS_non_empty`). -/
theorem NS_non_empty : ns C A Na Nb ≠ [] := by
  cases hresp with
  | nsResp i _ =>
    refine List.ne_nil_of_mem (a := ⟨(i, _), 2⟩)
      (NS_iff_inC_NSp.mpr ⟨hsC _ rfl (by simp), ?_⟩)
    simp [NSp, Protected, strands_simp]

include hresp hsC hC in
/-- Lemma 4.4: `ns` has a minimal node (Rocq `NS_has_minimal`, a `Definition` there). -/
theorem NS_has_minimal :
    ∃ m ∈ ns C A Na Nb, IsMinimal (BundleLe C.edges) m (ns C A Na Nb) :=
  exists_minimal_bundle hC (NS_non_empty hresp hsC)

include hresp hsC hC hNS in
/-- Proposition 4.2: non-injective agreement. Here `B` cannot be bound to the actual
responder. This is the issue found by Gavin Lowe and then fixed in the NS protocol: `A` and
`B` do not agree on the respective identities, `B` talks to `A` but `A` thinks she is
talking to `B'` (Rocq `noninjective_agreement`). -/
theorem noninjective_agreement (hdiff : (Na : 𝔸) ≠ Nb)
    (hNb : OriginatesAtMostOnceIn C (Nb : 𝔸)) :
    ∃ (s' : Strand) (B' : T), NSInitiatorStrand Tname A B' Na Nb s' ∧ IsStrandOf s' C := by
  obtain ⟨m, hin, hmin⟩ := NS_has_minimal hresp hsC hC
  obtain ⟨hinC, -⟩ := NS_iff_inC_NSp.mp hin
  -- `Nb` originates only at the second node of `s`
  have huniq := originates_Nb_implies_c hresp hsC hdiff hNb
  have hmpt := minimal_NS_then_mpt hC rfl hin hmin
  obtain ⟨sm, j⟩ := m
  cases hresp with | nsResp i hroles =>
  obtain ⟨hA, hB, hNbname⟩ := hroles
  cases hNS _ hinC with
  | pen hpen =>
    cases hpen with
    | ptM t i' =>
      simp only [Mpt, Mpti, NSp, Protected, strands_simp] at hmpt
      simplify_prop in hmpt using decidability
      -- the penetrator emits `Nb`: it originates there, not on `s`
      have h := huniq _ hinC (mpti_then_originates (by simp [Mpti, SignedTerm.IsPositive]))
      simp at h
    | ptD k h i' =>
      simp only [Mpt, Mpti, NSp, Protected, strands_simp] at hmpt
      simplify_prop in hmpt using decidability
      -- the penetrator decrypts `⟪Na ⋅ Nb⟫_(PK A)`: we eliminate this case by exploiting
      -- the fact that the penetrator can never learn the private key of `A`
      have hnode : ⟨_, 0⟩ ∈ C :=
        index_lt_strand_implies_is_node_of hC (n' := ⟨_, 2⟩) Nat.zero_lt_two rfl hinC
      exact absurd rfl (penetrator_never_learn_secure_decryption_key hC (KP_A A) _ _ _ (PK A)
        (inv_PK_U_never_originates_regular hNS A) (.ptD _ _ _) rfl hnode
        (by simp [PenetratorKey, KP_A]))
    | _ =>
      simp only [Mpt, Mpti, NSp, Protected, strands_simp] at hmpt
      simplify_prop in hmpt using decidability
  | init hini =>
    cases hini with | nsInit i' hroles' =>
    obtain ⟨hA', hB', hNa'⟩ := hroles'
    simp only [Mpt, Mpti, NSp, Protected, strands_simp] at hmpt
    simplify_prop in hmpt using decidability
    -- either the minimal node is the last one, and the initiator agrees on `A`, `Na`, `Nb`,
    -- or it is the first one, where `Nb` would originate
    all_goals first
      | exact ⟨_, _, .nsInit _ ⟨hA', hB', hNa'⟩, last_node_implies_is_strand_of hC rfl hinC⟩
      | have h := huniq _ hinC (mpti_then_originates
          (by simp_all [Mpti, SignedTerm.IsPositive, eq_comm (a := Nb)]))
        simp_all
  | resp hres =>
    cases hres with | nsResp i' hroles' =>
    obtain ⟨hA', hB', hNb'⟩ := hroles'
    simp only [Mpt, Mpti, NSp, Protected, strands_simp] at hmpt
    simplify_prop in hmpt using decidability
    -- `Nb` would originate on the second node of another responder strand
    all_goals
      have h := huniq _ hinC (mpti_then_originates
        (by simp_all [Mpti, SignedTerm.IsPositive, eq_comm (a := Nb)]))
      simp_all

include hresp hsC hC hNS in
/-- Proposition 4.8: injective agreement as in the original strand spaces paper, where
moreover `Na` originates at most once: the initiator strand, and its parameter `B'`, are
unique (Rocq `injective_agreement_orig`). -/
theorem injective_agreement_orig (hdiff : (Na : 𝔸) ≠ Nb)
    (hNb : OriginatesAtMostOnceIn C (Nb : 𝔸)) (hNa : OriginatesAtMostOnceIn C (Na : 𝔸)) :
    ∃! s' : Strand, ∃! B' : T, NSInitiatorStrand Tname A B' Na Nb s' ∧ IsStrandOf s' C := by
  obtain ⟨s₀, B', hini, hstr⟩ := noninjective_agreement hresp hsC hC hNS hdiff hNb
  refine ⟨s₀, ⟨B', ⟨hini, hstr⟩, fun B'' ⟨hini', _⟩ ↦ ?_⟩,
    fun s' ⟨B'', ⟨hini', hstr'⟩, _⟩ ↦ ?_⟩
  · -- `B'` is determined by the first message of the trace
    cases hini; cases hini'; rfl
  · -- `Na` originates at the first node of both initiator strands
    exact congrArg Node.strand (originates_Na_implies_s0 hini hstr hNa _
      (is_node_of_s0_C hini' hstr') (Na_originates_in_s0 hini'))

include hresp hsC in
/-- Injectivity: if `Nb` originates at most once in `C`, every responder strand of `C`
using the nonces `Na` and `Nb` (with any parameters `U`, `U'`) is `s`. This is standard
injective agreement with no extra assumptions with respect to non-injective agreement
(Rocq `injectivity`). -/
theorem injectivity (hdiff : (Na : 𝔸) ≠ Nb) (hNb : OriginatesAtMostOnceIn C (Nb : 𝔸))
    (U U' : T) (s' : Strand) (hs' : IsStrandOf s' C)
    (hres' : NSResponderStrand Tname U U' Na Nb s') : s' = s :=
  -- `Nb` originates at the second node of both responder strands
  congrArg Node.strand (hNb _ _ (is_node_of_s1_C hres' hs') (is_node_of_s1_C hresp hsC)
    (Nb_originates_in_c hres' hdiff) (Nb_originates_in_c hresp hdiff))

include hresp hsC hC hNS in
/-- Injective agreement, a corollary of `noninjective_agreement` and `injectivity`
(Rocq `injective_agreement`). -/
theorem injective_agreement (hdiff : (Na : 𝔸) ≠ Nb)
    (hNb : OriginatesAtMostOnceIn C (Nb : 𝔸)) :
    (∃ (s' : Strand) (B' : T), NSInitiatorStrand Tname A B' Na Nb s' ∧ IsStrandOf s' C) ∧
      ∀ s', IsStrandOf s' C → NSResponderStrand Tname A B Na Nb s' → s' = s :=
  ⟨noninjective_agreement hresp hsC hC hNS hdiff hNb,
    fun s' hs' hres' ↦ injectivity hresp hsC hdiff hNb A B s' hs' hres'⟩

end auth_responder_guarantee

namespace NSResponderSanity

/-! ### Sanity check: Lowe's attack

We exhibit Lowe's attack on the original Needham-Schroeder protocol as a sanity check: the
protocol executes and satisfies all of the assumptions of the security lemmas that, in
fact, do not constrain `B`'s identifier. So the attack is actually accounted for in the
agreement result. -/

/-- The initiator's name (Rocq notation `A`). -/
abbrev A : T := .text 0
/-- The responder's name (Rocq notation `B`). -/
abbrev B : T := .text 1
/-- The initiator's nonce (Rocq notation `Na`). -/
abbrev Na : T := .text 2
/-- The responder's nonce (Rocq notation `Nb`). -/
abbrev Nb : T := .text 3
/-- The penetrator's participant (Rocq notation `P`). -/
abbrev P : T := .text 4
/-- The names are `A`, `B` and `P` (Rocq notation `Tname`). -/
abbrev Tname : T → Prop := fun t ↦ t = .text 0 ∨ t = .text 1 ∨ t = .text 4

/-- The initiator runs a session with `P`, the penetrator (Rocq notation `s_ini`). -/
abbrev s_ini : Strand :=
  (0, [⊕ ⟪Na ⋅ A⟫_(PK P),
       ⊖ ⟪Na ⋅ Nb⟫_(PK A),  -- here `P` is missing, which allows the attack
       ⊕ ⟪Nb⟫_(PK P)])

/-- The responder believes `A` wants to establish the session with them
(Rocq notation `s_res`). -/
abbrev s_res : Strand :=
  (1, [⊖ ⟪Na ⋅ A⟫_(PK B),
       ⊕ ⟪Na ⋅ Nb⟫_(PK A),  -- here `B` is missing, which allows the attack
       ⊖ ⟪Nb⟫_(PK B)])

/-- `P` knows their inverse key (Rocq notation `s_pen_K1`). -/
abbrev s_pen_K1 : Strand := (2, [⊕ ↑(PK P)⁻¹])
/-- `P` knows `B`'s public key (Rocq notation `s_pen_K2`). -/
abbrev s_pen_K2 : Strand := (3, [⊕ ↑(PK B)])
/-- Decrypt the first message (Rocq notation `s_pen_D1`). -/
abbrev s_pen_D1 : Strand := (4, [⊖ ↑(PK P)⁻¹, ⊖ ⟪Na ⋅ A⟫_(PK P), ⊕ Na ⋅ A])
/-- Re-encrypt under `PK B` (Rocq notation `s_pen_E1`). -/
abbrev s_pen_E1 : Strand := (5, [⊖ ↑(PK B), ⊖ Na ⋅ A, ⊕ ⟪Na ⋅ A⟫_(PK B)])
/-- Decrypt the last message (Rocq notation `s_pen_D2`). -/
abbrev s_pen_D2 : Strand := (6, [⊖ ↑(PK P)⁻¹, ⊖ ⟪Nb⟫_(PK P), ⊕ Nb])
/-- Re-encrypt under `PK B` (Rocq notation `s_pen_E2`). -/
abbrev s_pen_E2 : Strand := (7, [⊖ ↑(PK B), ⊖ Nb, ⊕ ⟪Nb⟫_(PK B)])

/-- Lowe's attack. The lists are reversed because each `IndBundle` constructor conses onto
their heads (Rocq `C`). -/
def C : Bundle Strand where
  nodes := [
    ⟨s_pen_K1, 0⟩,  -- P → P : (PK P)⁻¹
    ⟨s_pen_D1, 0⟩,
    ⟨s_pen_K2, 0⟩,  -- P → P : PK B
    ⟨s_pen_E1, 0⟩,
    ⟨s_pen_D2, 0⟩,
    ⟨s_pen_E2, 0⟩,
    ⟨s_ini, 0⟩,     -- A → P : ⟪Na ⋅ A⟫_(PK P)
    ⟨s_pen_D1, 1⟩,
    ⟨s_pen_D1, 2⟩,  -- P → P : Na ⋅ A
    ⟨s_pen_E1, 1⟩,
    ⟨s_pen_E1, 2⟩,  -- P → B : ⟪Na ⋅ A⟫_(PK B)
    ⟨s_res, 0⟩,
    ⟨s_res, 1⟩,     -- B → A : ⟪Na ⋅ Nb⟫_(PK A)
    ⟨s_ini, 1⟩,
    ⟨s_ini, 2⟩,     -- A → P : ⟪Nb⟫_(PK P)
    ⟨s_pen_D2, 1⟩,
    ⟨s_pen_D2, 2⟩,  -- P → P : Nb
    ⟨s_pen_E2, 1⟩,
    ⟨s_pen_E2, 2⟩,  -- P → B : ⟪Nb⟫_(PK B)
    ⟨s_res, 2⟩].reverse
  intra := [
    (⟨s_pen_D1, 0⟩, ⟨s_pen_D1, 1⟩),
    (⟨s_pen_D1, 1⟩, ⟨s_pen_D1, 2⟩),
    (⟨s_pen_E1, 0⟩, ⟨s_pen_E1, 1⟩),
    (⟨s_pen_E1, 1⟩, ⟨s_pen_E1, 2⟩),
    (⟨s_res, 0⟩, ⟨s_res, 1⟩),
    (⟨s_ini, 0⟩, ⟨s_ini, 1⟩),
    (⟨s_ini, 1⟩, ⟨s_ini, 2⟩),
    (⟨s_pen_D2, 0⟩, ⟨s_pen_D2, 1⟩),
    (⟨s_pen_D2, 1⟩, ⟨s_pen_D2, 2⟩),
    (⟨s_pen_E2, 0⟩, ⟨s_pen_E2, 1⟩),
    (⟨s_pen_E2, 1⟩, ⟨s_pen_E2, 2⟩),
    (⟨s_res, 1⟩, ⟨s_res, 2⟩)].reverse
  inter := [
    (⟨s_pen_K1, 0⟩, ⟨s_pen_D1, 0⟩),  -- P → P : (PK P)⁻¹
    (⟨s_pen_K2, 0⟩, ⟨s_pen_E1, 0⟩),  -- P → P : PK B
    (⟨s_pen_K1, 0⟩, ⟨s_pen_D2, 0⟩),  -- P → P : (PK P)⁻¹
    (⟨s_pen_K2, 0⟩, ⟨s_pen_E2, 0⟩),  -- P → P : PK B
    (⟨s_ini, 0⟩, ⟨s_pen_D1, 1⟩),     -- A → P : ⟪Na ⋅ A⟫_(PK P)
    (⟨s_pen_D1, 2⟩, ⟨s_pen_E1, 1⟩),  -- P → P : Na ⋅ A
    (⟨s_pen_E1, 2⟩, ⟨s_res, 0⟩),     -- P → B : ⟪Na ⋅ A⟫_(PK B)
    (⟨s_res, 1⟩, ⟨s_ini, 1⟩),        -- B → A : ⟪Na ⋅ Nb⟫_(PK A)
    (⟨s_ini, 2⟩, ⟨s_pen_D2, 1⟩),     -- A → P : ⟪Nb⟫_(PK P)
    (⟨s_pen_D2, 2⟩, ⟨s_pen_E2, 1⟩),  -- P → P : Nb
    (⟨s_pen_E2, 2⟩, ⟨s_res, 2⟩)      -- P → B : ⟪Nb⟫_(PK B)
    ].reverse

/-- The roles carry a premise: `Tname` must hold of the two names and not of the nonces.
This is where the choice of `Tname` is validated, since an empty one would leave the roles
uninhabited and the whole guarantee vacuous (Rocq `s_ini_NS`). -/
theorem s_ini_NS : NSInitiatorStrand Tname A P Na Nb s_ini := by solve_role
/-- `s_res` is a responder strand (Rocq `s_res_NS`). -/
theorem s_res_NS : NSResponderStrand Tname A B Na Nb s_res := by solve_role
/-- `s_pen_K1` is a penetrator strand (Rocq `s_pen_K1_NS`). -/
theorem s_pen_K1_NS : PenetratorStrand (KP_A A) s_pen_K1 := by solve_role
/-- `s_pen_K2` is a penetrator strand (Rocq `s_pen_K2_NS`). -/
theorem s_pen_K2_NS : PenetratorStrand (KP_A A) s_pen_K2 := by solve_role
/-- `s_pen_E1` is a penetrator strand (Rocq `s_pen_E1_NS`). -/
theorem s_pen_E1_NS : PenetratorStrand (KP_A A) s_pen_E1 := by solve_role
/-- `s_pen_E2` is a penetrator strand (Rocq `s_pen_E2_NS`). -/
theorem s_pen_E2_NS : PenetratorStrand (KP_A A) s_pen_E2 := by solve_role
/-- `s_pen_D1` is a penetrator strand (Rocq `s_pen_D1_NS`). -/
theorem s_pen_D1_NS : PenetratorStrand (KP_A A) s_pen_D1 := by solve_role
/-- `s_pen_D2` is a penetrator strand (Rocq `s_pen_D2_NS`). -/
theorem s_pen_D2_NS : PenetratorStrand (KP_A A) s_pen_D2 := by solve_role

/-- `C` is a bundle (Rocq `C_is_bundle`). -/
theorem C_is_bundle : IsBundle C := by ind_bundle

/-- `s_res` is a strand of `C` (Rocq `s_res_strand_C`). -/
theorem s_res_strand_C : IsStrandOf s_res C := by solve_is_strand_of

/-- `C` is a bundle of the NS strand space where the penetrator does not know the private
key of `A` (Rocq `C_is_NS`). -/
theorem C_is_NS : BundleInSS C (NSStrandSpace Tname (KP_A A)) := by
  solve_bundle_in_SS using [s_ini_NS, s_res_NS, s_pen_K1_NS, s_pen_K2_NS, s_pen_E1_NS,
    s_pen_E2_NS, s_pen_D1_NS, s_pen_D2_NS]

/-- `Nb` is originated at most once, in fact exactly once at `⟨s_res, 1⟩`
(Rocq `C_Nb_at_most_once`). -/
theorem C_Nb_at_most_once : OriginatesAtMostOnceIn C (Nb : 𝔸) := by solve_at_most_once_in

/-- The two nonces differ (Rocq `Na_neq_Nb`). -/
theorem Na_neq_Nb : (Na : 𝔸) ≠ Nb := by decide

/-- The conclusion is what we already know by construction since we have exactly one
initiator and one responder in `C`. So, the important part is that the term typechecks,
which is possible only if the six hypotheses of `injective_agreement` hold at once, i.e.,
the guarantee is not vacuous (Rocq `injective_agreement_sanity`). -/
theorem injective_agreement_sanity :
    (∃ (s₀ : Strand) (B' : T), NSInitiatorStrand Tname A B' Na Nb s₀ ∧ IsStrandOf s₀ C) ∧
      ∀ s' : Strand, IsStrandOf s' C → NSResponderStrand Tname A B Na Nb s' → s' = s_res :=
  injective_agreement s_res_NS s_res_strand_C C_is_bundle C_is_NS Na_neq_Nb
    C_Nb_at_most_once

end NSResponderSanity

end StrandsLean.Original.NSOriginal
