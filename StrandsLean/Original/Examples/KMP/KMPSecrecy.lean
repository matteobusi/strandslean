/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_secrecy.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.KMP.KMPProtocol
public import StrandsLean.Original.Examples.KMP.KMPClosure

@[expose] public section

/-!
# Secrecy of key management policies

The secrecy guarantees from Focardi and Luccio, *Secure Key Management Policies in Strand
Spaces*, using their original closure. Given a bundle `B` of the strand space of a policy
`π`, in which the keys declared fresh originate at most once, and a closure `(ϕ, ℜ)` of
`π`:

* every term on the network is *protected* (Theorem 1, `device_key_secrecy`);
* hence a device key whose initial type does not reach `D` never appears in the clear
  (Theorem 2, `secrecy`).

The proof is by minimality: the set `nKMP` of nodes carrying an unprotected term has no
minimal element, since regular strands (`no_minimal_is_regular`) and penetrator strands
(`no_minimal_is_penetrator`) only emit protected terms when they receive protected ones.

## Main definitions

* `initialType B m`: the type a device key was created with in `B`, `D` for any other term
  (Rocq `initial_type`).
* `WfCipherMaster`, `WfCipherNonmaster`: well-formed handles and ciphertexts
  (Rocq `wf_cipher_master`, `wf_cipher_nonmaster`).
* `Protected B ϕ ℜ t`: `t` is protected under the closure `(ϕ, ℜ)` (Rocq `protected`).
* `KMPp`, `nKMP`: unprotected terms and the nodes carrying them (Rocq `KMP_p`, `N_KMP`).
* `SecrecyClosure π Ψ`: the properties of a closure used by the proof (new).

## Main statements

* `initial_type_char`, `create_implies_initial_type`, `initial_type_symm`.
* `no_minimal_is_regular`, `KMP_never_originates_mk`, `no_minimal_is_penetrator`,
  `N_KMP_no_minimal`.
* `device_key_secrecy` (Theorem 1), `secrecy` (Theorem 2).

## Implementation notes

* Rocq's section variables `π`, `Fresh`, `B` and hypotheses `B_is_bundle`, `B_is_KMP`,
  `fresh_sound` are the variables `hB`, `hKMP`, `hfresh`; `ϕ` and `ℜ` are explicit
  arguments of the definitions. The Rocq definition `ϕ_ℜ_closes_π` is not ported: the
  theorems take `hcl : IsClosure π (ϕ, ℜ)` directly.
* The facts about initial types need fewer hypotheses than in Rocq: only the device case of
  `initial_type_char` (and `create_implies_initial_type`) uses the bundle hypotheses, via
  the uniqueness of the create strand of a fresh key (`create_unique`).
* Rocq's `KMP_secrecy_closure_improved.v` repeats this whole file for the improved closure.
  Here the proof is done once, for any closure satisfying `SecrecyClosure` (the theorems
  `SecrecyClosure.no_minimal_is_regular`, …), whose field `reach_of_wrap` packages the only
  step where the two closures differ: the rule chain "5 twice, 6, 4" of the original
  closure. The Rocq-named theorems below instantiate it with `IsClosure.secrecyClosure`.
* The case analyses on the roles use the `Mpt` characterization of `MinimalMPT.lean`, as
  in Rocq, but discharge each case with an explicit term instead of `simplify_prop` and
  `st_implication` on the (large) unfolded `protected` hypotheses.
* `protected` is a structural recursion with overlapping patterns, as in Rocq; its
  decidability instance enumerates the non-overlapping cases.

## References

* R. Focardi, F. L. Luccio, *Secure Key Management Policies in Strand Spaces*,
  Theorems 1 and 2.
* Rocq: `Original/Examples/kmp/KMP_secrecy.v`.
-/

namespace StrandsLean.Original.KMP

open Node Bundle

/-! ### Initial types -/

/-- The initial type of `m` read off the nodes `N`: for a device key `k`, the type `KT`
of the first create node `[⊕ ⟪k ⋅ KT⟫_mk]` of `N` (with `mk` a master key); any other term
(including keys that are not device keys) has initial type `D` (Rocq `initial_type_rec`). -/
def initialTypeRec : List (Node Strand) → 𝔸 → KeyDataT
  | n :: N, .key k =>
    match tr n.strand with
    | [.plus (.encr km (.join (.key k') (.text KT)))] =>
      if k = k' ∧ IsDeviceKey k ∧ IsMasterKey km then KDn KT else initialTypeRec N (.key k)
    | _ => initialTypeRec N (.key k)
  | _, _ => D

/-- Terms have an initial type. If a key `k` is a device key, its initial type is the type
assigned when it originated, at its creation in `B`; any other term `m` (including keys that
are not device keys) has initial type `D` (Rocq `initial_type`). -/
def initialType (B : Bundle Strand) : 𝔸 → KeyDataT := initialTypeRec B.nodes

/-- A term that is not a key has initial type `D`. -/
theorem initialTypeRec_of_not_key {m : 𝔸} (hm : ∀ k : K, m ≠ k) :
    ∀ N, initialTypeRec N m = D
  | [] => by cases m <;> rfl
  | _ :: _ => by cases m <;> first | rfl | exact absurd rfl (hm _)

/-- A key that is not a device key has initial type `D`. -/
theorem initialTypeRec_of_not_device {k : K} (hk : ¬ IsDeviceKey k) :
    ∀ N, initialTypeRec N k = D
  | [] => rfl
  | n :: N => by
    have ih := initialTypeRec_of_not_device hk N
    simp only [initialTypeRec]
    split <;> simp_all

/-- If `N` contains a create node for the device key `k` with type `KT`, and every create
node for `k` in `N` assigns it the type `KT`, then the initial type of `k` is `KT`. -/
theorem initialTypeRec_of_mem {k mk : K} {KT : KeyT} (hd : IsDeviceKey k) (hm : IsMasterKey mk) :
    ∀ {N : List (Node Strand)} {n : Node Strand}, n ∈ N → [⊕ ⟪↑k ⋅ ↑KT⟫_mk] = tr n.strand →
    (∀ n' ∈ N, ∀ (KT' : KeyT) (mk' : K), IsMasterKey mk' →
      [⊕ ⟪↑k ⋅ ↑KT'⟫_mk'] = tr n'.strand → KT' = KT) →
    initialTypeRec N k = KDn KT
  | n' :: N, n, hn, htr, huniq => by
    simp only [initialTypeRec]
    split
    · rename_i mk' k' KT' heq
      split_ifs with hc
      · obtain ⟨rfl, -, hm'⟩ := hc
        rw [huniq n' (.head _) KT' mk' hm' heq.symm]
      · rcases List.mem_cons.mp hn with rfl | hn
        · rw [← htr] at heq; simp at heq; simp_all
        · exact initialTypeRec_of_mem hd hm hn htr fun n'' h ↦ huniq n'' (.tail _ h)
    · rename_i hne
      rcases List.mem_cons.mp hn with rfl | hn
      · exact absurd htr.symm (hne _ _ _)
      · exact initialTypeRec_of_mem hd hm hn htr fun n'' h ↦ huniq n'' (.tail _ h)

/-- A strand of the strand space with a create trace for `k` is a create strand, so `k` is
declared fresh (the penetrator has no such trace). -/
theorem create_fresh {π : Policy} {Fresh : 𝔸 → Prop} {s : Strand} {k mk : K} {KT : KeyT}
    (hs : KMPStrandSpace π Fresh s) (htr : [⊕ ⟪↑k ⋅ ↑KT⟫_mk] = tr s) : Fresh k := by
  obtain ⟨i, α⟩ := s
  rcases hs with h | h <;> cases h <;> simp_all

section SecrecyGuarantee

variable {π : Policy} {Fresh : 𝔸 → Prop} {B : Bundle Strand}
  (hB : IsBundle B) (hKMP : BundleInSS B (KMPStrandSpace π Fresh))
  (hfresh : FreshSoundFor Fresh B)

include hB in
/-- A device key originates at the (first and only) node of its create strand, which
belongs to the bundle. -/
theorem create_originates {n : Node Strand} {k mk : K} {KT : KeyT} (hn : n ∈ B)
    (htr : [⊕ ⟪↑k ⋅ ↑KT⟫_mk] = tr n.strand) :
    ⟨n.strand, 0⟩ ∈ B ∧ Originates (k : 𝔸) (⟨n.strand, 0⟩ : Node Strand) := by
  refine ⟨?_, index_0_positive_originates ?_ ?_ rfl⟩
  · rcases Nat.eq_zero_or_pos n.index with h | h
    · exact h ▸ hn
    · exact index_lt_strand_implies_is_node_of hB (n' := n) h rfl hn
  · simp [unsTerm, term, ← htr]
  · simp [IsPositive, term, ← htr]

include hB hKMP hfresh in
/-- A device key is created with a single type: freshness makes its create strand unique.
-/
theorem create_unique {n n' : Node Strand} {k mk mk' : K} {KT KT' : KeyT} (hn : n ∈ B)
    (hn' : n' ∈ B) (htr : [⊕ ⟪↑k ⋅ ↑KT⟫_mk] = tr n.strand)
    (htr' : [⊕ ⟪↑k ⋅ ↑KT'⟫_mk'] = tr n'.strand) : KT' = KT := by
  obtain ⟨h0, ho⟩ := create_originates hB hn htr
  obtain ⟨h0', ho'⟩ := create_originates hB hn' htr'
  have heq := hfresh _ (create_fresh (hKMP n hn) htr) _ _ h0 h0' ho ho'
  simp only [Node.mk.injEq, and_true] at heq
  rw [heq] at htr
  have h := htr.trans htr'.symm
  simp only [List.cons.injEq, SignedTerm.plus.injEq, UTerms.𝔸.encr.injEq, UTerms.𝔸.join.injEq,
    UTerms.𝔸.text.injEq, and_true] at h
  exact h.2.2.symm

include hB hKMP hfresh in
/-- The initial type of a device key `k` created in `B` with type `KT` is `KT`
(Rocq `create_implies_initial_type`). -/
theorem create_implies_initial_type {k : K} {KT : KeyT} {mk : K} {m : Node Strand}
    (hmk : IsMasterKey mk) (hk : IsDeviceKey k) (hm : m ∈ B)
    (htr : [⊕ ⟪↑k ⋅ ↑KT⟫_mk] = tr m.strand) : initialType B k = KDn KT :=
  initialTypeRec_of_mem hk hmk hm htr fun _ hn' _ _ _ htr' ↦
    create_unique hB hKMP hfresh hm hn' htr htr'

/-- `τ` has initial type `D`. -/
@[simp] theorem initialType_τ : initialType B .τ = D := initialTypeRec_of_not_key (by simp) _
/-- Texts have initial type `D`. -/
@[simp] theorem initialType_text (t : T) : initialType B t = D :=
  initialTypeRec_of_not_key (by simp) _
/-- Ciphertexts have initial type `D`. -/
@[simp] theorem initialType_encr (k : K) (m : 𝔸) : initialType B ⟪m⟫_k = D :=
  initialTypeRec_of_not_key (by simp) _
/-- Pairs have initial type `D`. -/
@[simp] theorem initialType_join (g h : 𝔸) : initialType B (g ⋅ h) = D :=
  initialTypeRec_of_not_key (by simp) _
/-- Keys that are not device keys have initial type `D`. -/
theorem initialType_of_not_device {k : K} (hk : ¬ IsDeviceKey k) : initialType B k = D :=
  initialTypeRec_of_not_device hk _

include hB hKMP hfresh in
/-- Characterization of initial types: a device key created with type `KT` has initial
type `KT`, and every other term has initial type `D` (Rocq `initial_type_char`). -/
theorem initial_type_char (m : 𝔸) :
    match m with
    | .key k =>
      (IsDeviceKey k → ∀ (n : Node Strand) (KT : KeyT) (mk : K), IsMasterKey mk → n ∈ B →
        [⊕ ⟪↑k ⋅ ↑KT⟫_mk] = tr n.strand → initialType B k = KDn KT) ∧
      (¬ IsDeviceKey k → initialType B k = D)
    | m => initialType B m = D := by
  cases m with
  | key k =>
    exact ⟨fun hk _ _ _ hmk hn htr ↦ create_implies_initial_type hB hKMP hfresh hmk hk hn htr,
      initialType_of_not_device⟩
  | _ => simp

/-- The inverse of a key is a device key iff the key is. -/
theorem isDeviceKey_inv {k : K} : IsDeviceKey k⁻¹ ↔ IsDeviceKey k := by
  cases k <;> simp [isDeviceKey_iff, UTerms.K.inv_def, UTerms.K.inv]

/-- Either `k` is a device key, hence symmetric, or `k` and `k⁻¹` both have initial type
`D`. This lemma and the following corollary are useful to prove security with terms
supporting asymmetric ciphers (Rocq `initial_type_symm_K_d`). -/
theorem initial_type_symm_K_d (k : K) :
    (IsDeviceKey k ∧ k = k⁻¹) ∨ (¬ IsDeviceKey k ∧ initialType B k = initialType B ↑k⁻¹) := by
  by_cases hk : IsDeviceKey k
  · exact .inl ⟨hk, by obtain ⟨u⟩ := hk; rfl⟩
  · refine .inr ⟨hk, ?_⟩
    rw [initialType_of_not_device hk, initialType_of_not_device (isDeviceKey_inv.not.mpr hk)]

/-- A key and its inverse have the same initial type (Rocq `initial_type_symm`). -/
theorem initial_type_symm (k : K) : initialType B k = initialType B ↑k⁻¹ := by
  rcases initial_type_symm_K_d (B := B) k with ⟨-, h⟩ | ⟨-, h⟩
  · rw [← h]
  · exact h

end SecrecyGuarantee

/-! ### Protected terms -/

section Protected

variable (B : Bundle Strand) (ϕ : ClPolicy) (ℜ : Reachable)

/-- A handle `⟪k ⋅ KT⟫_mk` under a master key is well formed when the type `KT` is
reachable from the initial type of `k` (Rocq `wf_cipher_master`). -/
def WfCipherMaster (k : 𝔸) (KT : KeyT) : Prop := (ϕ, ℜ) ⊢ KDn KT ∈ initialType B k

/-- `WfCipherMaster` is decidable (Rocq `wf_cipher_master_dec`). -/
instance wf_cipher_master_dec (k : 𝔸) (KT : KeyT) : Decidable (WfCipherMaster B ϕ ℜ k KT) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- The entry `el` of `ϕ` witnesses `WfCipherNonmaster k k'` (Rocq `P_wcnmb`). -/
def PWcnmb (k k' : 𝔸) (el : ClPolicyEl) : Prop :=
  el.2.1 = Enc ∧ (el.2.2, initialType B k) ∈ ℜ ∧ (el.1, initialType B k') ∈ ℜ

/-- `PWcnmb` is decidable (Rocq `P_wcnmb_dec`). -/
instance P_wcnmb_dec (k k' : 𝔸) : DecidablePred (PWcnmb B ℜ k k') := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

/-- A ciphertext `⟪k⟫_k'` under a key that is not a master key is well formed when some
entry `KT' =[Enc]=> KT` of the closure has `KT` reachable from the initial type of `k` and
`KT'` reachable from that of `k'` (Rocq `wf_cipher_nonmaster`). -/
def WfCipherNonmaster (k k' : 𝔸) : Prop :=
  ∃ KT KT', (ϕ, ℜ) ⊢ KT' =[Enc]=> KT ∧ (ϕ, ℜ) ⊢ KT ∈ initialType B k ∧
    (ϕ, ℜ) ⊢ KT' ∈ initialType B k'

/-- `WfCipherNonmaster` is witnessed by an entry of `ϕ` (Rocq `wcnmb_iff_wcnm`, with
`List.Exists` written as a bounded existential). -/
theorem wcnmb_iff_wcnm (k k' : 𝔸) :
    (∃ el ∈ ϕ, PWcnmb B ℜ k k' el) ↔ WfCipherNonmaster B ϕ ℜ k k' := by
  constructor
  · rintro ⟨⟨KT', e, KT⟩, hin, rfl, hit, hit'⟩
    exact ⟨KT, KT', hin, hit, hit'⟩
  · rintro ⟨KT, KT', henc, hit, hit'⟩
    exact ⟨(KT', Enc, KT), henc, rfl, hit, hit'⟩

/-- `WfCipherNonmaster` is decidable (Rocq `wf_cipher_nonmaster_dec`). -/
instance wf_cipher_nonmaster_dec (k k' : 𝔸) : Decidable (WfCipherNonmaster B ϕ ℜ k k') :=
  decidable_of_iff _ (wcnmb_iff_wcnm B ϕ ℜ k k')

/-- The term is a master key (Rocq `isMK`). -/
def IsMK : 𝔸 → Prop
  | .key k => IsMasterKey k
  | _ => False

/-- The term is a device key (Rocq `isDK`). -/
def IsDK : 𝔸 → Prop
  | .key k => IsDeviceKey k
  | _ => False

/-- `IsMK` is decidable. -/
instance : DecidablePred IsMK
  | .key k => inferInstanceAs (Decidable (IsMasterKey k))
  | .τ | .text _ | .encr _ _ | .join _ _ => isFalse id

/-- `IsDK` is decidable (Rocq `isDK_dec`). -/
instance isDK_dec : DecidablePred IsDK
  | .key k => inferInstanceAs (Decidable (IsDeviceKey k))
  | .τ | .text _ | .encr _ _ | .join _ _ => isFalse id

/-- A term is protected under the closure `(ϕ, ℜ)` (Rocq `protected`): handles
`⟪k ⋅ KT⟫_mk` and ciphertexts `⟪k⟫_k'` are well formed, and their contents are protected
unless they are device keys; pairs are protected componentwise; atomic terms are protected
when `D` is reachable from their initial type. This should imply that a protected term is
not a device key `k` from whose initial type `D` is not reachable. -/
def Protected : 𝔸 → Prop
  | ⟪k ⋅ .text KT'⟫_km =>
    (IsMK km → WfCipherMaster B ϕ ℜ k KT') ∧
    (¬ IsMK km → WfCipherNonmaster B ϕ ℜ k km ∧ WfCipherNonmaster B ϕ ℜ (.text KT') km) ∧
    (¬ IsDK k → Protected k ∧ Protected (.text KT'))
  | .encr _ (.join k KT) => Protected k ∧ Protected KT
  | ⟪k⟫_k' => WfCipherNonmaster B ϕ ℜ k k' ∧ (¬ IsDK k → Protected k)
  | g ⋅ h => Protected g ∧ Protected h
  | t => (ϕ, ℜ) ⊢ D ∈ initialType B t

/-- `Protected` is decidable (Rocq `protected_dec`). -/
instance protected_dec : (t : 𝔸) → Decidable (Protected B ϕ ℜ t)
  | .encr _ (.join k (.text KT)) =>
    have := protected_dec k
    have := protected_dec (.text KT)
    inferInstanceAs (Decidable ((_ → _) ∧ (_ → _) ∧ (_ → _)))
  | .encr _ (.join k .τ) =>
    have := protected_dec k
    have := protected_dec (.τ)
    inferInstanceAs (Decidable (_ ∧ _))
  | .encr _ (.join k (.key x)) =>
    have := protected_dec k
    have := protected_dec (.key x)
    inferInstanceAs (Decidable (_ ∧ _))
  | .encr _ (.join k (.encr x y)) =>
    have := protected_dec k
    have := protected_dec (.encr x y)
    inferInstanceAs (Decidable (_ ∧ _))
  | .encr _ (.join k (.join x y)) =>
    have := protected_dec k
    have := protected_dec (.join x y)
    inferInstanceAs (Decidable (_ ∧ _))
  | .encr _ .τ =>
    have := protected_dec (.τ)
    inferInstanceAs (Decidable (_ ∧ (_ → _)))
  | .encr _ (.text x) =>
    have := protected_dec (.text x)
    inferInstanceAs (Decidable (_ ∧ (_ → _)))
  | .encr _ (.key x) =>
    have := protected_dec (.key x)
    inferInstanceAs (Decidable (_ ∧ (_ → _)))
  | .encr _ (.encr x y) =>
    have := protected_dec (.encr x y)
    inferInstanceAs (Decidable (_ ∧ (_ → _)))
  | g ⋅ h =>
    have := protected_dec g
    have := protected_dec h
    inferInstanceAs (Decidable (_ ∧ _))
  | .τ | .text _ | .key _ => inferInstanceAs (Decidable (_ ∈ _))

end Protected

/-! ### Closure properties used by the proof -/

section Closure

variable (π : Policy) (Ψ : Closure)

/-- The properties of a closure `Ψ` of `π` that the secrecy proof uses: clauses 1 to 3 of
the closure, and `reach_of_wrap`, which follows from clauses 4 to 6 (by different rule
chains for the original and the improved closures). New definition (no Rocq counterpart),
shared by `KMPSecrecy.lean` and `KMPSecrecyClosureImproved.lean`. -/
structure SecrecyClosure : Prop where
  policy_sub : ∀ KT ℓ JT, π ⊢ KT -[ℓ]-> JT → Ψ ⊢ KDn KT =[ℓ]=> JT
  refl : ∀ KT, KT ∈ policyTypes π → Ψ ⊢ KT ∈ KT
  D_enc : Ψ ⊢ D =[Enc]=> D
  D_dec : Ψ ⊢ D =[Dec]=> D
  reach_of_wrap : ∀ KA KB X Y KT J, Ψ ⊢ KB =[Enc]=> KA → Ψ ⊢ KA ∈ X → Ψ ⊢ KB ∈ Y →
    Ψ ⊢ KT ∈ Y → Ψ ⊢ KT =[Dec]=> J → Ψ ⊢ J ∈ X

variable {π Ψ}

/-- An (original) closure has the properties used by the secrecy proof. -/
theorem IsClosure.secrecyClosure (hcl : IsClosure π Ψ) : SecrecyClosure π Ψ where
  policy_sub := hcl.policy_sub
  refl := hcl.refl
  D_enc := hcl.D_enc
  D_dec := hcl.D_dec
  reach_of_wrap KA KB X Y KT J henc hA hB hK hdec := by
    -- we apply the rules: 5 twice (enc head), 6 (enc tail), 4 (enc/dec)
    have h1 := hcl.enc_head _ _ _ henc (.inl hB)
    have h2 := hcl.enc_head _ _ _ h1 (.inr hK)
    have h3 := hcl.enc_tail _ _ _ h2 (.inl hA)
    exact hcl.enc_dec _ _ _ h3 hdec

end Closure

/-! ### The secrecy guarantee -/

section Secrecy

variable (B : Bundle Strand) (ϕ : ClPolicy) (ℜ : Reachable)

/-- The term is not protected (Rocq `KMP_p`). -/
def KMPp (t : 𝔸) : Prop := ¬ Protected B ϕ ℜ t

/-- `KMPp` is decidable, as `Protected` is (Rocq `KMP_p_dec`). -/
instance KMP_p_dec : DecidablePred (KMPp B ϕ ℜ) := fun _ ↦ inferInstanceAs (Decidable (¬ _))

/-- The nodes of `B` carrying an unprotected term (Rocq `N_KMP`). -/
abbrev nKMP : List (Node Strand) := nodesWith (KMPp B ϕ ℜ) B

variable {π : Policy} {Fresh : 𝔸 → Prop} {B ϕ ℜ}
  (hB : IsBundle B) (hKMP : BundleInSS B (KMPStrandSpace π Fresh))
  (hfresh : FreshSoundFor Fresh B)

include hB hKMP hfresh in
/-- A minimal node of `nKMP` is not on a regular strand: each role emits a protected
term when it receives protected ones (Rocq `no_minimal_is_regular`, for any
`SecrecyClosure`). -/
theorem SecrecyClosure.no_minimal_is_regular (hcl : SecrecyClosure π (ϕ, ℜ)) {m : Node Strand}
    (hin : m ∈ nKMP B ϕ ℜ) (hmin : IsMinimal (BundleLe B.edges) m (nKMP B ϕ ℜ)) :
    ¬ KMPStrand π Fresh m.strand := by
  intro hreg
  have hDD : (ϕ, ℜ) ⊢ D ∈ D := hcl.refl _ (by simp [policyTypes])
  have hmB := (N_iff_inC_p.mp hin).1
  have hmpt := minimal_N_then_mpt hB rfl hin hmin
  obtain ⟨s, j⟩ := m
  cases hreg with
  | kmpC k mk KT h i =>
    -- the created handle is well formed: the initial type of `k` is `KT` itself
    obtain ⟨hk, hmk, -, hKT⟩ := h
    simp [Mpt, Mpti, KMPp, SignedTerm.IsPositive] at hmpt
    apply hmpt.1
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd hmk h, fun h ↦ absurd hk h⟩
    show (ϕ, ℜ) ⊢ KDn KT ∈ initialType B k
    rw [create_implies_initial_type hB hKMP hfresh hmk hk hmB rfl]
    exact hcl.refl _ hKT
  | kmpE k mk KT m h i =>
    -- the ciphertext is well formed by the entry `KT =[Enc]=> D`
    obtain ⟨hmk, hpol⟩ := h
    simp [Mpt, Mpti, KMPp, SignedTerm.IsPositive] at hmpt
    obtain ⟨hpa, hpb, hnc, -⟩ := hmpt
    exact hnc ⟨⟨D, KDn KT, hcl.policy_sub _ _ _ hpol, hpa, hpb.1 hmk⟩, fun _ ↦ hpa⟩
  | kmpD k mk KT m h i =>
    -- decryption returns a key, so this case is not trivial: it is the mirror of the
    -- unwrap case below, with the same rule chain
    obtain ⟨hmk, hpol⟩ := h
    simp [Mpt, Mpti, KMPp, SignedTerm.IsPositive] at hmpt
    obtain ⟨hpa, hpb, hnc, -⟩ := hmpt
    obtain ⟨KA, KB, henc, hA, hB'⟩ := hpa.1
    exact hnc (hcl.reach_of_wrap _ _ _ _ _ _ henc hA hB' (hpb.1 hmk)
      (hcl.policy_sub _ _ _ hpol))
  | kmpW k1 k2 mk KT1 KT2 h i =>
    obtain ⟨hmk, hpol⟩ := h
    simp [Mpt, Mpti, KMPp, SignedTerm.IsPositive] at hmpt
    obtain ⟨hpa, hpb, hnc, -⟩ := hmpt
    -- the wrapped key need not be a device key, so the second conjunct is not vacuous: it
    -- is what the incoming handle already guarantees
    exact hnc ⟨⟨KDn KT1, KDn KT2, hcl.policy_sub _ _ _ hpol, hpa.1 hmk, hpb.1 hmk⟩,
      fun h ↦ (hpa.2.2 h).1⟩
  | kmpU k1 k2 mk KT1 KT2 h i =>
    obtain ⟨hmk, hpol⟩ := h
    simp [Mpt, Mpti, KMPp, SignedTerm.IsPositive] at hmpt
    obtain ⟨hpa, hpb, hnc, -⟩ := hmpt
    obtain ⟨KA, KB, henc, hA, hB'⟩ := hpa.1
    -- the imported key need not be a device key: it is protected by the incoming wrap
    refine hnc ⟨fun _ ↦ hcl.reach_of_wrap _ _ _ _ _ _ henc hA hB' (hpb.1 hmk)
      (hcl.policy_sub _ _ _ hpol), fun h ↦ absurd hmk h, fun h ↦ ⟨hpa.2 h, ?_⟩⟩
    simpa [Protected] using hDD

include hKMP in
/-- Master keys never originate on regular strands (Rocq `KMP_never_originates_mk`). -/
theorem KMP_never_originates_mk {k : K} (hk : IsMasterKey k) :
    NeverOriginatesRegular KPmd k B := by
  intro n hn horig
  rcases hKMP n hn with hreg | hpen
  · exfalso
    obtain ⟨s, j⟩ := n
    cases hreg with
    | kmpC k' mk KT h i =>
      origin_to_mpt horig
      exact K_d_then_not_K_m h.1 hk
    | _ => origin_to_mpt horig
  · exact hpen

/-- `D` is reachable from the initial type of a protected term (from `D` itself when the
term is not a key). -/
theorem protected_then_reach_D (hDD : (ϕ, ℜ) ⊢ D ∈ D) (x : 𝔸) (hx : Protected B ϕ ℜ x) :
    (ϕ, ℜ) ⊢ D ∈ initialType B x := by
  cases x <;> first | exact hx | simpa using hDD

include hB hKMP in
/-- A minimal node of `nKMP` is not a penetrator node: penetrator strands emit protected
terms when they receive protected ones, master keys being out of the penetrator's reach
(Rocq `no_minimal_is_penetrator`, for any `SecrecyClosure`). -/
theorem SecrecyClosure.no_minimal_is_penetrator (hcl : SecrecyClosure π (ϕ, ℜ))
    {m : Node Strand} (hin : m ∈ nKMP B ϕ ℜ)
    (hmin : IsMinimal (BundleLe B.edges) m (nKMP B ϕ ℜ)) : ¬ PenetratorNode KPmd m := by
  intro hpen
  have hDD : (ϕ, ℜ) ⊢ D ∈ D := hcl.refl _ (by simp [policyTypes])
  have hmB := (N_iff_inC_p.mp hin).1
  have hmpt := minimal_N_then_mpt hB rfl hin hmin
  -- master keys never occur on penetrator nodes (penetrator bound)
  have hbound : ∀ k, IsMasterKey k → ∀ n ∈ B, PenetratorNode KPmd n → ¬ (k : 𝔸) ⊏ unsTerm n :=
    fun k hk n hn hp ↦
      penetrator_bound hB KPmd k (K_m_then_not_K__P_md hk) (KMP_never_originates_mk hKMP hk) n
        hn hp
  obtain ⟨s, j⟩ := m
  unfold PenetratorNode at hpen
  cases hpen with
  | ptM t i =>
    -- texts are protected
    simp [Mpt, Mpti, KMPp, SignedTerm.IsPositive] at hmpt
    exact hmpt.1 (by simpa [Protected] using hDD)
  | ptK k i hk =>
    -- the penetrator's keys are not device keys: their initial type is `D`
    simp [Mpt, Mpti, KMPp, SignedTerm.IsPositive] at hmpt
    apply hmpt.1
    show (ϕ, ℜ) ⊢ D ∈ initialType B k
    rw [initialType_of_not_device (K__P_md_then_not_K_d hk)]
    exact hDD
  | ptE k h i =>
    simp [Mpt, Mpti, KMPp, SignedTerm.IsPositive] at hmpt
    obtain ⟨hpk, hph, hnc, rfl⟩ := hmpt
    have hk : (ϕ, ℜ) ⊢ D ∈ initialType B k := hpk
    -- anything protected is encrypted under `k` with the rights of `D` on `D`
    have wc : ∀ x, Protected B ϕ ℜ x → WfCipherNonmaster B ϕ ℜ x k := fun x hx ↦
      ⟨D, D, hcl.D_enc, protected_then_reach_D hDD x hx, hk⟩
    apply hnc
    rcases h with _ | t | k' | ⟨k', g⟩ | ⟨g, h2⟩
    · simp only [Protected]; exact ⟨wc _ hph, fun _ ↦ hph⟩
    · simp only [Protected]; exact ⟨wc _ hph, fun _ ↦ hph⟩
    · simp only [Protected]; exact ⟨wc _ hph, fun _ ↦ hph⟩
    · simp only [Protected]; exact ⟨wc _ hph, fun _ ↦ hph⟩
    · rcases h2 with _ | t | k' | ⟨k', g'⟩ | ⟨g', h'⟩ <;> simp only [Protected] at hph ⊢
      · exact hph
      · -- under a master key: impossible, the penetrator never holds one
        refine ⟨fun hmk ↦
          (hbound k hmk ⟨(i, [⊖ ↑k, ⊖ g ⋅ ↑t, ⊕ ⟪g ⋅ ↑t⟫_k]), 0⟩ ?_ ?_ ?_).elim, fun _ ↦
          ⟨wc _ hph.1, wc _ (by simpa [Protected] using hDD)⟩, fun _ ↦ hph⟩
        · exact index_lt_strand_implies_is_node_of hB (n' := ⟨_, 2⟩) (by simp) rfl hmB
        · constructor
        · simp [unsTerm, term, eq_then_sub]
      all_goals exact hph
  | ptD k h i =>
    simp [Mpt, Mpti, KMPp, SignedTerm.IsPositive] at hmpt
    obtain ⟨hpk, hph, hnc, rfl⟩ := hmpt
    have hk : (ϕ, ℜ) ⊢ D ∈ initialType B k := by rw [initial_type_symm]; exact hpk
    -- a ciphertext under `k` decrypts to something from which `D` is reachable
    have hreach : ∀ x, WfCipherNonmaster B ϕ ℜ x k → (ϕ, ℜ) ⊢ D ∈ initialType B x :=
      fun _ ⟨_, _, henc, hA, hB'⟩ ↦ hcl.reach_of_wrap _ _ _ _ _ _ henc hA hB' hk hcl.D_dec
    apply hnc
    rcases h with _ | t | k' | ⟨k', g⟩ | ⟨g, h2⟩ <;> try simp only [Protected] at hph
    · exact hph.2 id
    · exact hph.2 id
    · exact hreach _ hph.1
    · exact hph.2 id
    · rcases h2 with _ | t | k' | ⟨k', g'⟩ | ⟨g', h'⟩ <;> simp only [Protected] at hph ⊢
      · exact hph
      · refine ⟨?_, by simpa using hDD⟩
        by_cases hdk : IsDK g
        · cases g with
          | key k0 =>
            by_cases hmk : IsMK (k : 𝔸)
            · -- the penetrator would hold the master key `k = k⁻¹`
              refine (hbound k hmk ⟨(i, [⊖ ↑k⁻¹, ⊖ ⟪↑k0 ⋅ ↑t⟫_k, ⊕ ↑k0 ⋅ ↑t]), 0⟩ ?_ ?_ ?_).elim
              · exact index_lt_strand_implies_is_node_of hB (n' := ⟨_, 2⟩) (by simp) rfl hmB
              · constructor
              · obtain ⟨u⟩ := hmk; simp [unsTerm, term]
            · exact hreach _ (hph.2.1 hmk).1
          | _ => exact absurd hdk id
        · exact (hph.2.2 hdk).1
      all_goals exact hph
  | ptF g i => simp [Mpt, Mpti, SignedTerm.IsPositive] at hmpt
  | _ =>
    -- tee, concatenation and separation preserve protection
    simp [Mpt, Mpti, KMPp, SignedTerm.IsPositive, Protected] at hmpt
    tauto

include hB hKMP hfresh in
/-- `nKMP` has no minimal element (Rocq `N_KMP_no_minimal`, for any `SecrecyClosure`). -/
theorem SecrecyClosure.N_KMP_no_minimal (hcl : SecrecyClosure π (ϕ, ℜ)) {m : Node Strand}
    (hin : m ∈ nKMP B ϕ ℜ) : ¬ IsMinimal (BundleLe B.edges) m (nKMP B ϕ ℜ) := by
  intro hmin
  rcases hKMP m (N_iff_inC_p.mp hin).1 with hreg | hpen
  · exact hcl.no_minimal_is_regular hB hKMP hfresh hin hmin hreg
  · exact hcl.no_minimal_is_penetrator hB hKMP hin hmin hpen

include hB hKMP hfresh in
/-- Theorem 1 of the paper: every term on the network is protected (Rocq
`device_key_secrecy`, for any `SecrecyClosure`). -/
theorem SecrecyClosure.device_key_secrecy (hcl : SecrecyClosure π (ϕ, ℜ)) (m : Node Strand)
    (hm : m ∈ B) : Protected B ϕ ℜ (unsTerm m) := by
  by_contra hnp
  have hin : m ∈ nKMP B ϕ ℜ := N_iff_inC_p.mpr ⟨hm, hnp⟩
  obtain ⟨m', hin', hmin'⟩ := exists_minimal_bundle hB (List.ne_nil_of_mem hin)
  exact hcl.N_KMP_no_minimal hB hKMP hfresh hin' hmin'

include hB hKMP hfresh in
/-- Theorem 2 of the paper: a device key never appears as plaintext if `D` is not
reachable from its initial type (Rocq `secrecy`, for any `SecrecyClosure`). -/
theorem SecrecyClosure.secrecy (hcl : SecrecyClosure π (ϕ, ℜ)) (k : K) (m : Node Strand)
    (hm : m ∈ B) (_hdev : IsDeviceKey k) (hreach : ¬ (ϕ, ℜ) ⊢ D ∈ initialType B k) :
    (k : 𝔸) ≠ unsTerm m := by
  intro heq
  have hp := hcl.device_key_secrecy hB hKMP hfresh m hm
  rw [← heq] at hp
  exact hreach hp

/-- Texts are always protected (Rocq `texts_are_always_protected`).

Why the encrypt and decrypt roles take a key payload and no text one: a text carries no
type. Its initial type is `D` and it is protected under every closure, so it can never be
the reason a key leaks, and the unwrap role cannot consume it either. A datum is therefore
modelled by a key the penetrator knows, whose initial type is likewise `D`. That is not a
restriction but the opposite: such a value can also be offered to unwrap, which a text
never could, so the penetrator has strictly more moves than before. -/
theorem texts_are_always_protected (hcl : IsClosure π (ϕ, ℜ)) (t : T) :
    Protected B ϕ ℜ t := by
  simpa [Protected] using hcl.refl D (by simp [policyTypes])

/-- Membership in `nKMP` (Rocq `N_iff_inC_p_KMP`). -/
theorem N_iff_inC_p_KMP {n : Node Strand} :
    n ∈ nKMP B ϕ ℜ ↔ n ∈ B ∧ KMPp B ϕ ℜ (unsTerm n) :=
  N_iff_inC_p

include hB in
/-- `minimal_N_then_mpt` for `nKMP` (Rocq `minimal_N_KMP_then_mpt`). -/
theorem minimal_N_KMP_then_mpt {α : List (SignedTerm 𝔸)} {n : Node Strand}
    (htr : α = tr n.strand) (hin : n ∈ nKMP B ϕ ℜ)
    (hmin : IsMinimal (BundleLe B.edges) n (nKMP B ϕ ℜ)) :
    Mpt n α.length α (KMPp B ϕ ℜ) :=
  minimal_N_then_mpt hB htr hin hmin

/-! ### The guarantees for the original closure -/

include hB hKMP hfresh in
/-- A minimal node of `nKMP` is not on a regular strand (Rocq `no_minimal_is_regular`). -/
theorem no_minimal_is_regular (hcl : IsClosure π (ϕ, ℜ)) {m : Node Strand}
    (hin : m ∈ nKMP B ϕ ℜ) (hmin : IsMinimal (BundleLe B.edges) m (nKMP B ϕ ℜ)) :
    ¬ KMPStrand π Fresh m.strand :=
  hcl.secrecyClosure.no_minimal_is_regular hB hKMP hfresh hin hmin

include hB hKMP in
/-- A minimal node of `nKMP` is not a penetrator node (Rocq `no_minimal_is_penetrator`).
-/
theorem no_minimal_is_penetrator (hcl : IsClosure π (ϕ, ℜ)) {m : Node Strand}
    (hin : m ∈ nKMP B ϕ ℜ) (hmin : IsMinimal (BundleLe B.edges) m (nKMP B ϕ ℜ)) :
    ¬ PenetratorNode KPmd m :=
  hcl.secrecyClosure.no_minimal_is_penetrator hB hKMP hin hmin

include hB hKMP hfresh in
/-- Putting everything together: `nKMP` has no minimal element (Rocq
`N_KMP_no_minimal`). -/
theorem N_KMP_no_minimal (hcl : IsClosure π (ϕ, ℜ)) {m : Node Strand}
    (hin : m ∈ nKMP B ϕ ℜ) : ¬ IsMinimal (BundleLe B.edges) m (nKMP B ϕ ℜ) :=
  hcl.secrecyClosure.N_KMP_no_minimal hB hKMP hfresh hin

include hB hKMP hfresh in
/-- Theorem 1 of the paper: every term on the network is protected (Rocq
`device_key_secrecy`). -/
theorem device_key_secrecy (hcl : IsClosure π (ϕ, ℜ)) (m : Node Strand) (hm : m ∈ B) :
    Protected B ϕ ℜ (unsTerm m) :=
  hcl.secrecyClosure.device_key_secrecy hB hKMP hfresh m hm

include hB hKMP hfresh in
/-- Theorem 2 (Security) of the paper. This gives a necessary condition for policies to be
secure: a device key `k` never appears as plaintext if `D` is not reachable from its
initial type (Rocq `secrecy`). -/
theorem secrecy (hcl : IsClosure π (ϕ, ℜ)) (k : K) (m : Node Strand) (hm : m ∈ B)
    (hdev : IsDeviceKey k) (hreach : ¬ (ϕ, ℜ) ⊢ D ∈ initialType B k) :
    (k : 𝔸) ≠ unsTerm m :=
  hcl.secrecyClosure.secrecy hB hKMP hfresh k m hm hdev hreach

end Secrecy

end StrandsLean.Original.KMP
