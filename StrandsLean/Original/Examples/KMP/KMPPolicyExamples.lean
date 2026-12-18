/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_policy_examples.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.KMP.KMPProtocol
public import StrandsLean.Original.Examples.KMP.KMPClosure

@[expose] public section

/-!
# Example policies and the original closure

Three example policies, and what the original closure (`KMPClosure.lean`) concludes about
each: a two level key hierarchy, which is closed and keeps both its key types; a leaky
variant, from which every closure reaches `D` from both key types; and the secure templates
policy of the paper, which is secure, but from which the original closure reaches `D` from
all three types.

## Main definitions

* `K1`, `K2`, `K3`: three key types.
* `hierarchy_policy`, `hierarchy_closure`, `leaky_policy`, `secure_templates`.

## Main statements

* `hierarchy_policy_is_closed`, `hierarchy_closure_keeps_its_keys`,
  `creation_role_inhabited`.
* `leaky_policy_reaches_D_from_K2`, `leaky_policy_reaches_D_from_K1`.
* `secure_templates_reaches_D_from_K1`, `…_K2`, `…_K3`.

## Implementation notes

* The concrete policies and closures keep their Rocq names (they are data, but renaming
  them would break the correspondence with the paper's examples).
* Rocq checks concrete closures with the tactic `closure_case` (case analysis on the
  memberships) and non-memberships with `intuition discriminate`; here both are `decide`,
  thanks to the `Decidable` instance of `IsClosure`, so `closure_case` is not ported.

## References

* R. Focardi, F. L. Luccio, *Secure Key Management Policies in Strand Spaces*, Fig. 3.
* Rocq: `Original/Examples/kmp/KMP_policy_examples.v`.
-/

namespace StrandsLean.Original.KMP

set_option linter.style.nameCheck false

/-- The first key type. -/
def K1 : KeyT := .text 1
/-- The second key type. -/
def K2 : KeyT := .text 2
/-- The third key type. -/
def K3 : KeyT := .text 3

/-! ### A two level hierarchy -/

/-- A two level hierarchy: `K1` keys wrap/unwrap `K2` keys, `K2` keys encrypt/decrypt
data. -/
def hierarchy_policy : Policy :=
  [(K1, Enc, KDn K2), (K1, Dec, KDn K2),
   (K2, Enc, D), (K2, Dec, D)]

/-- The closure of `hierarchy_policy`: `ℜ` is the diagonal on the three types in play. -/
def hierarchy_closure : Closure :=
  ([(KDn K1, Enc, KDn K2), (KDn K1, Dec, KDn K2),
    (KDn K2, Enc, D), (KDn K2, Dec, D),
    (D, Enc, D), (D, Dec, D)],
   [(D, D), (KDn K2, KDn K2), (KDn K1, KDn K1)])

/-- `hierarchy_closure` is a closure of `hierarchy_policy`. -/
theorem hierarchy_policy_is_closed : IsClosure hierarchy_policy hierarchy_closure := by
  decide

/-- Both key types are secure: `D` is reachable from neither. -/
theorem hierarchy_closure_keeps_its_keys :
    ¬ hierarchy_closure ⊢ D ∈ KDn K2 ∧ ¬ hierarchy_closure ⊢ D ∈ KDn K1 := by
  decide

/-- The protocol can run under `hierarchy_policy`: its create role is inhabited. -/
theorem creation_role_inhabited (k mk : K) (hd : IsDeviceKey k) (hm : IsMasterKey mk) :
    KMPStrand hierarchy_policy (fun a ↦ a = k) (0, [⊕ ⟪↑k ⋅ ↑K2⟫_mk]) :=
  by apply KMPStrand.kmpC; exact ⟨hd, hm, rfl, by decide⟩

/-! ### A leaky policy -/

/-- One entry more in the policy: a `K1` key may unwrap at type `K1`. -/
def leaky_policy : Policy :=
  (K1, Dec, KDn K1) :: hierarchy_policy

/-- The new policy leaks `K2` keys: every closure reaches `D` from `K2`. -/
theorem leaky_policy_reaches_D_from_K2 (Ψ : Closure) (hΨ : IsClosure leaky_policy Ψ) :
    Ψ ⊢ D ∈ KDn K2 := by
  have hw : Ψ ⊢ KDn K1 =[Enc]=> KDn K2 := hΨ.policy_sub _ _ _ (by decide)
  have hu : Ψ ⊢ KDn K1 =[Dec]=> KDn K1 := hΨ.policy_sub _ _ _ (by decide)
  have hd : Ψ ⊢ KDn K2 =[Dec]=> D := hΨ.policy_sub _ _ _ (by decide)
  -- wrap a key encryption key, import it as one: the two levels now overlap
  have hmix : Ψ ⊢ KDn K1 ∈ KDn K2 := hΨ.enc_dec _ _ _ hw hu
  -- so whatever wraps keys at the upper level wraps them at the lower one too
  have hw0 : Ψ ⊢ KDn K2 =[Enc]=> KDn K2 := hΨ.enc_head _ _ _ hw (.inl hmix)
  -- and a key that both wraps keys and decrypts data turns keys into data
  exact hΨ.enc_dec _ _ _ hw0 hd

/-- The leaky policy also leaks `K1` keys, which `K1_survives_the_leaky_policy` keeps
under the improved closure. -/
theorem leaky_policy_reaches_D_from_K1 (Ψ : Closure) (hΨ : IsClosure leaky_policy Ψ) :
    Ψ ⊢ D ∈ KDn K1 := by
  have hw : Ψ ⊢ KDn K1 =[Enc]=> KDn K2 := hΨ.policy_sub _ _ _ (by decide)
  have hu : Ψ ⊢ KDn K1 =[Dec]=> KDn K1 := hΨ.policy_sub _ _ _ (by decide)
  have hd : Ψ ⊢ KDn K2 =[Dec]=> D := hΨ.policy_sub _ _ _ (by decide)
  have hmix : Ψ ⊢ KDn K1 ∈ KDn K2 := hΨ.enc_dec _ _ _ hw hu
  have hw0 : Ψ ⊢ KDn K2 =[Enc]=> KDn K2 := hΨ.enc_head _ _ _ hw (.inl hmix)
  -- the step the `K2` proof does not need: clause 6 moves the target of that wrap up to
  -- the key encryption level
  have hw1 : Ψ ⊢ KDn K2 =[Enc]=> KDn K1 := hΨ.enc_tail _ _ _ hw0 (.inr hmix)
  exact hΨ.enc_dec _ _ _ hw1 hd

/-! ### The secure templates policy -/

/-- The secure templates policy, as Fig. 3 of the paper draws it, type names included: an
unwrap always stamps the key it imports with the single type `K2`. -/
def secure_templates : Policy :=
  [(K1, Enc, KDn K1), (K1, Enc, KDn K2), (K1, Enc, KDn K3),
   (K1, Dec, KDn K2),
   (K2, Dec, KDn K2), (K2, Enc, D),
   (K3, Enc, D), (K3, Dec, D)]

/-- The policy is secure, but the original closure reaches `D` from `K1`. The step that
does it is clause 6, read backwards. -/
theorem secure_templates_reaches_D_from_K1 (Ψ : Closure)
    (hΨ : IsClosure secure_templates Ψ) : Ψ ⊢ D ∈ KDn K1 := by
  have hw1 : Ψ ⊢ KDn K1 =[Enc]=> KDn K1 := hΨ.policy_sub _ _ _ (by decide)
  have hu : Ψ ⊢ KDn K1 =[Dec]=> KDn K2 := hΨ.policy_sub _ _ _ (by decide)
  have he2 : Ψ ⊢ KDn K2 =[Enc]=> D := hΨ.policy_sub _ _ _ (by decide)
  have hu2 : Ψ ⊢ KDn K2 =[Dec]=> KDn K2 := hΨ.policy_sub _ _ _ (by decide)
  -- an imported key is reachable from a wrap key, and from data
  have hm1 : Ψ ⊢ KDn K2 ∈ KDn K1 := hΨ.enc_dec _ _ _ hw1 hu
  have hmD : Ψ ⊢ KDn K2 ∈ D := hΨ.enc_dec _ _ _ he2 hu2
  -- so data acquires the right to encrypt imported keys, then wrap keys
  have hD2 : Ψ ⊢ D =[Enc]=> KDn K2 := hΨ.enc_tail _ _ _ hΨ.D_enc (.inr hmD)
  have hD1 : Ψ ⊢ D =[Enc]=> KDn K1 := hΨ.enc_tail _ _ _ hD2 (.inl hm1)
  exact hΨ.enc_dec _ _ _ hD1 hΨ.D_dec

/-- The original closure reaches `D` from `K2` under the secure templates policy. -/
theorem secure_templates_reaches_D_from_K2 (Ψ : Closure)
    (hΨ : IsClosure secure_templates Ψ) : Ψ ⊢ D ∈ KDn K2 := by
  have he2 : Ψ ⊢ KDn K2 =[Enc]=> D := hΨ.policy_sub _ _ _ (by decide)
  have hu2 : Ψ ⊢ KDn K2 =[Dec]=> KDn K2 := hΨ.policy_sub _ _ _ (by decide)
  have hmD : Ψ ⊢ KDn K2 ∈ D := hΨ.enc_dec _ _ _ he2 hu2
  have hD2 : Ψ ⊢ D =[Enc]=> KDn K2 := hΨ.enc_tail _ _ _ hΨ.D_enc (.inr hmD)
  exact hΨ.enc_dec _ _ _ hD2 hΨ.D_dec

/-- The original closure reaches `D` from `K3` under the secure templates policy. -/
theorem secure_templates_reaches_D_from_K3 (Ψ : Closure)
    (hΨ : IsClosure secure_templates Ψ) : Ψ ⊢ D ∈ KDn K3 := by
  have he2 : Ψ ⊢ KDn K2 =[Enc]=> D := hΨ.policy_sub _ _ _ (by decide)
  have hu2 : Ψ ⊢ KDn K2 =[Dec]=> KDn K2 := hΨ.policy_sub _ _ _ (by decide)
  have hw3 : Ψ ⊢ KDn K1 =[Enc]=> KDn K3 := hΨ.policy_sub _ _ _ (by decide)
  have hu1 : Ψ ⊢ KDn K1 =[Dec]=> KDn K2 := hΨ.policy_sub _ _ _ (by decide)
  have hmD : Ψ ⊢ KDn K2 ∈ D := hΨ.enc_dec _ _ _ he2 hu2
  have hm3 : Ψ ⊢ KDn K2 ∈ KDn K3 := hΨ.enc_dec _ _ _ hw3 hu1
  have hD2 : Ψ ⊢ D =[Enc]=> KDn K2 := hΨ.enc_tail _ _ _ hΨ.D_enc (.inr hmD)
  have hD3 : Ψ ⊢ D =[Enc]=> KDn K3 := hΨ.enc_tail _ _ _ hD2 (.inl hm3)
  exact hΨ.enc_dec _ _ _ hD3 hΨ.D_dec

end StrandsLean.Original.KMP
