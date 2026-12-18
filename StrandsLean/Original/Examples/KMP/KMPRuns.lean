/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_runs.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.KMP.KMPPolicyExamples

@[expose] public section

/-!
# Runs of the key management protocol

Three concrete bundles of the key management protocol, used as sanity checks of the
secrecy guarantees (`KMPSanity.lean`, `KMPSanityImproved.lean`): every strand is a
legitimate role, the bundles are bundles of the strand space, and the keys declared fresh
originate at most once.

* `KMPSanity.C`: an honest run under `hierarchy_policy`;
* `KMPTypeConfusion.C'`: the type confusion run allowed by `leaky_policy`, where a key
  is wrapped at one level and imported at the other, and ends up in the clear;
* `KMPKeyInjection.C''`: the key injection run allowed by `secure_templates`, where the
  penetrator gets a device handle for a key of its own choosing.

## Main definitions

* `k0`, `k1`, `k2`, `mk`, `katt`: the keys the runs use.
* `KMPSanity.C`, `KMPTypeConfusion.C'`, `KMPKeyInjection.C''`: the three bundles.

## Main statements

* `C_is_bundle`, `C_is_KMP`, `C_fresh_sound` (and the same for `C'`, `C''`): the
  hypotheses of the secrecy guarantees hold on the runs.
* `k0_appears_in_the_clear`: the type confusion attack reveals a device key.
* `attacker_key_has_a_device_handle`, `nothing_wraps_under_the_injected_key`: the key
  injection run, and why it leads nowhere under `secure_templates`.

## Implementation notes

* Rocq's global `Notation`s for the keys become `abbrev`s, and the `Section`s with local
  `Notation`s for the strands become the namespaces `KMPSanity`, `KMPTypeConfusion` and
  `KMPKeyInjection` with `abbrev`s (as in `NSLSanity.lean`).
* Rocq's tactic `kmp_role` (`apply KMP_C; kmp_role`) is `solve_role`, whose premises are
  closed by `decide`; the `sanity` hint database becomes `solve_bundle_in_SS using […]`.

## References

* R. Focardi, F. L. Luccio, *Secure Key Management Policies in Strand Spaces*.
* Rocq: `Original/Examples/kmp/KMP_runs.v`.
-/

namespace StrandsLean.Original.KMP

open Node Bundle

set_option linter.style.nameCheck false

/-! The keys the runs use. `katt` is one the penetrator knows: `KPmd` holds of it, so its
initial type is `D`, and that is how a datum is modelled here. -/

/-- A data key, of type `K2` (Rocq notation `k0`). -/
abbrev k0 : K := .symK' 0
/-- A key encryption key, of type `K1` (Rocq notation `k1`). -/
abbrev k1 : K := .symK' 1
/-- A device key at the imported type (Rocq notation `k2`). -/
abbrev k2 : K := .symK' 2
/-- The master key (Rocq notation `mk`). -/
abbrev mk : K := .symK 0
/-- A key the penetrator already knows (Rocq notation `katt`). -/
abbrev katt : K := .symKA 0

namespace KMPSanity

/-! ### The honest run

An honest run under the two level policy: two keys are created, a datum is encrypted and
decrypted with the data key, and the data key is wrapped and unwrapped with the key
encryption key. -/

/-- The keys declared fresh (Rocq notation `Fresh`). -/
abbrev Fresh : 𝔸 → Prop := fun a ↦ a = k0 ∨ a = k1

/-- Creation of `k0` (Rocq notation `s_c0`). -/
abbrev s_c0 : Strand := (0, [⊕ ⟪↑k0 ⋅ ↑K2⟫_mk])
/-- Creation of `k1` (Rocq notation `s_c1`). -/
abbrev s_c1 : Strand := (1, [⊕ ⟪↑k1 ⋅ ↑K1⟫_mk])
/-- Encryption of the datum with `k0` (Rocq notation `s_e`). -/
abbrev s_e : Strand := (2, [⊖ ↑katt, ⊖ ⟪↑k0 ⋅ ↑K2⟫_mk, ⊕ ⟪↑katt⟫_k0])
/-- Decryption of the datum with `k0` (Rocq notation `s_d`). -/
abbrev s_d : Strand := (3, [⊖ ⟪↑katt⟫_k0, ⊖ ⟪↑k0 ⋅ ↑K2⟫_mk, ⊕ ↑katt])
/-- Wrap of `k0` under `k1` (Rocq notation `s_w`). -/
abbrev s_w : Strand := (4, [⊖ ⟪↑k0 ⋅ ↑K2⟫_mk, ⊖ ⟪↑k1 ⋅ ↑K1⟫_mk, ⊕ ⟪↑k0⟫_k1])
/-- Unwrap of `k0` with `k1` (Rocq notation `s_u`). -/
abbrev s_u : Strand := (5, [⊖ ⟪↑k0⟫_k1, ⊖ ⟪↑k1 ⋅ ↑K1⟫_mk, ⊕ ⟪↑k0 ⋅ ↑K2⟫_mk])
/-- The datum comes from the environment (Rocq notation `s_p`). -/
abbrev s_p : Strand := (6, [⊕ ↑katt])

/-- The honest run (Rocq `C`). -/
def C : Bundle Strand where
  nodes := [
    ⟨s_c0, 0⟩, ⟨s_c1, 0⟩, ⟨s_p, 0⟩,
    ⟨s_e, 0⟩, ⟨s_e, 1⟩, ⟨s_e, 2⟩,
    ⟨s_d, 0⟩, ⟨s_d, 1⟩, ⟨s_d, 2⟩,
    ⟨s_w, 0⟩, ⟨s_w, 1⟩, ⟨s_w, 2⟩,
    ⟨s_u, 0⟩, ⟨s_u, 1⟩, ⟨s_u, 2⟩].reverse
  intra := [
    (⟨s_e, 0⟩, ⟨s_e, 1⟩), (⟨s_e, 1⟩, ⟨s_e, 2⟩),
    (⟨s_d, 0⟩, ⟨s_d, 1⟩), (⟨s_d, 1⟩, ⟨s_d, 2⟩),
    (⟨s_w, 0⟩, ⟨s_w, 1⟩), (⟨s_w, 1⟩, ⟨s_w, 2⟩),
    (⟨s_u, 0⟩, ⟨s_u, 1⟩), (⟨s_u, 1⟩, ⟨s_u, 2⟩)].reverse
  inter := [
    (⟨s_p, 0⟩, ⟨s_e, 0⟩),    -- the datum
    (⟨s_c0, 0⟩, ⟨s_e, 1⟩),   -- the data key, to encrypt
    (⟨s_e, 2⟩, ⟨s_d, 0⟩),    -- the ciphertext
    (⟨s_c0, 0⟩, ⟨s_d, 1⟩),   -- the data key, to decrypt
    (⟨s_c0, 0⟩, ⟨s_w, 0⟩),   -- the data key, to be wrapped
    (⟨s_c1, 0⟩, ⟨s_w, 1⟩),   -- the key encryption key
    (⟨s_w, 2⟩, ⟨s_u, 0⟩),    -- the wrapped key
    (⟨s_c1, 0⟩, ⟨s_u, 1⟩)    -- the key encryption key
    ].reverse

/-- `s_c0` is a create strand. Each strand is a legitimate role: the premises are the
typing side of the policy (which type may encrypt or decrypt what, and that a created key
has a type the policy describes) (Rocq `s_c0_KMP`). -/
theorem s_c0_KMP : KMPStrand hierarchy_policy Fresh s_c0 := by solve_role
/-- `s_c1` is a create strand (Rocq `s_c1_KMP`). -/
theorem s_c1_KMP : KMPStrand hierarchy_policy Fresh s_c1 := by solve_role
/-- `s_e` is an encrypt strand (Rocq `s_e_KMP`). -/
theorem s_e_KMP : KMPStrand hierarchy_policy Fresh s_e := by solve_role
/-- `s_d` is a decrypt strand (Rocq `s_d_KMP`). -/
theorem s_d_KMP : KMPStrand hierarchy_policy Fresh s_d := by solve_role
/-- `s_w` is a wrap strand (Rocq `s_w_KMP`). -/
theorem s_w_KMP : KMPStrand hierarchy_policy Fresh s_w := by solve_role
/-- `s_u` is an unwrap strand (Rocq `s_u_KMP`). -/
theorem s_u_KMP : KMPStrand hierarchy_policy Fresh s_u := by solve_role
/-- `s_p` is a penetrator strand (Rocq `s_p_pen`). -/
theorem s_p_pen : PenetratorStrand KPmd s_p := .ptK _ _ trivial

/-- `C` is a bundle (Rocq `C_is_bundle`). -/
theorem C_is_bundle : IsBundle C := by ind_bundle

/-- `C` is a bundle of the strand space of `hierarchy_policy` (Rocq `C_is_KMP`). -/
theorem C_is_KMP : BundleInSS C (KMPStrandSpace hierarchy_policy Fresh) := by
  solve_bundle_in_SS using [s_c0_KMP, s_c1_KMP, s_e_KMP, s_d_KMP, s_w_KMP, s_u_KMP, s_p_pen]

/-- Both keys the roles declare fresh really do originate at most once here, each at its
own creation event (Rocq `C_fresh_sound`). -/
theorem C_fresh_sound : FreshSoundFor Fresh C := by
  rintro t (rfl | rfl) <;> solve_at_most_once_in

end KMPSanity

namespace KMPTypeConfusion

/-! ### The type confusion run

The run the leaky policy allows. Granting `K1` keys the right to unwrap at type `K1` lets a
key be wrapped at one level and imported at the other, so the same key ends up holding two
handles with two different types. This allows for a classic wrap-then-decrypt attack using
such a key. -/

/-- The keys declared fresh (Rocq notation `Fresh`). -/
abbrev Fresh : 𝔸 → Prop := fun a ↦ a = k0 ∨ a = k1

/-- Creation of `k0` (Rocq notation `s_c0`). -/
abbrev s_c0 : Strand := (0, [⊕ ⟪↑k0 ⋅ ↑K2⟫_mk])
/-- Creation of `k1` (Rocq notation `s_c1`). -/
abbrev s_c1 : Strand := (1, [⊕ ⟪↑k1 ⋅ ↑K1⟫_mk])
/-- Wrap of `k0` under `k1` (Rocq notation `s_w`). -/
abbrev s_w : Strand := (2, [⊖ ⟪↑k0 ⋅ ↑K2⟫_mk, ⊖ ⟪↑k1 ⋅ ↑K1⟫_mk, ⊕ ⟪↑k0⟫_k1])
/-- Unwrap of `k0` with `k1`, at type `K1` (Rocq notation `s_u`). -/
abbrev s_u : Strand := (3, [⊖ ⟪↑k0⟫_k1, ⊖ ⟪↑k1 ⋅ ↑K1⟫_mk, ⊕ ⟪↑k0 ⋅ ↑K1⟫_mk])
/-- Wrap of `k0` under itself (Rocq notation `s_w2`). -/
abbrev s_w2 : Strand := (4, [⊖ ⟪↑k0 ⋅ ↑K2⟫_mk, ⊖ ⟪↑k0 ⋅ ↑K1⟫_mk, ⊕ ⟪↑k0⟫_k0])
/-- Decryption of the self wrap (Rocq notation `s_d2`). -/
abbrev s_d2 : Strand := (5, [⊖ ⟪↑k0⟫_k0, ⊖ ⟪↑k0 ⋅ ↑K2⟫_mk, ⊕ ↑k0])

/-- The type confusion run (Rocq `C'`). -/
def C' : Bundle Strand where
  nodes := [
    ⟨s_c0, 0⟩, ⟨s_c1, 0⟩,
    ⟨s_w, 0⟩, ⟨s_w, 1⟩, ⟨s_w, 2⟩,
    ⟨s_u, 0⟩, ⟨s_u, 1⟩, ⟨s_u, 2⟩,
    ⟨s_w2, 0⟩, ⟨s_w2, 1⟩, ⟨s_w2, 2⟩,
    ⟨s_d2, 0⟩, ⟨s_d2, 1⟩, ⟨s_d2, 2⟩].reverse
  intra := [
    (⟨s_w, 0⟩, ⟨s_w, 1⟩), (⟨s_w, 1⟩, ⟨s_w, 2⟩),
    (⟨s_u, 0⟩, ⟨s_u, 1⟩), (⟨s_u, 1⟩, ⟨s_u, 2⟩),
    (⟨s_w2, 0⟩, ⟨s_w2, 1⟩), (⟨s_w2, 1⟩, ⟨s_w2, 2⟩),
    (⟨s_d2, 0⟩, ⟨s_d2, 1⟩), (⟨s_d2, 1⟩, ⟨s_d2, 2⟩)].reverse
  inter := [
    (⟨s_c0, 0⟩, ⟨s_w, 0⟩),    -- the data key, to be wrapped
    (⟨s_c1, 0⟩, ⟨s_w, 1⟩),    -- the key encryption key, wrapping
    (⟨s_w, 2⟩, ⟨s_u, 0⟩),     -- the wrapped key, fed back in
    (⟨s_c1, 0⟩, ⟨s_u, 1⟩),    -- the key encryption key, unwrapping
    (⟨s_c0, 0⟩, ⟨s_w2, 0⟩),   -- `k0` again, now as the key to wrap
    (⟨s_u, 2⟩, ⟨s_w2, 1⟩),    -- and as the key that wraps it
    (⟨s_w2, 2⟩, ⟨s_d2, 0⟩),   -- the self wrap, decrypted as data
    (⟨s_c0, 0⟩, ⟨s_d2, 1⟩)    -- under `k0`'s own data key handle
    ].reverse

/-- `s_c0` is a create strand under the leaky policy (Rocq `s_c0_leaky`). -/
theorem s_c0_leaky : KMPStrand leaky_policy Fresh s_c0 := by solve_role
/-- `s_c1` is a create strand under the leaky policy (Rocq `s_c1_leaky`). -/
theorem s_c1_leaky : KMPStrand leaky_policy Fresh s_c1 := by solve_role
/-- `s_w` is a wrap strand under the leaky policy (Rocq `s_w_leaky`). -/
theorem s_w_leaky : KMPStrand leaky_policy Fresh s_w := by solve_role

/-- The only strand the original policy would refuse: it imports `k0` at `K1`, and it
typechecks exactly because of the entry we added (Rocq `s_u_leaky`). -/
theorem s_u_leaky : KMPStrand leaky_policy Fresh s_u := by solve_role

/-- The forbidden configuration, reached legitimately: `k0` holds both handles at once, so
the device can be asked to wrap `k0` under `k0` itself (Rocq `s_w2_leaky`). -/
theorem s_w2_leaky : KMPStrand leaky_policy Fresh s_w2 := by solve_role

/-- And the last step: `k0` still has its original data key handle, and the policy lets a
data key decrypt. The device hands the key back in the clear (Rocq `s_d2_leaky`). -/
theorem s_d2_leaky : KMPStrand leaky_policy Fresh s_d2 := by solve_role

/-- `C'` is a bundle (Rocq `C'_is_bundle`). -/
theorem C'_is_bundle : IsBundle C' := by ind_bundle

/-- `C'` is a bundle of the strand space of `leaky_policy` (Rocq `C'_is_KMP`). -/
theorem C'_is_KMP : BundleInSS C' (KMPStrandSpace leaky_policy Fresh) := by
  solve_bundle_in_SS using [s_c0_leaky, s_c1_leaky, s_w_leaky, s_u_leaky, s_w2_leaky,
    s_d2_leaky]

/-- The keys declared fresh originate at most once in `C'` (Rocq `C'_fresh_sound`). -/
theorem C'_fresh_sound : FreshSoundFor Fresh C' := by
  rintro t (rfl | rfl) <;> solve_at_most_once_in

/-- `k0` is imported as a key encryption key (Rocq `k0_also_imported_as_a_KEK`). -/
theorem k0_also_imported_as_a_KEK :
    (⟨s_u, 2⟩ : Node Strand) ∈ C' ∧ unsTerm (⟨s_u, 2⟩ : Node Strand) = ⟪↑k0 ⋅ ↑K1⟫_mk :=
  ⟨by indb_in, rfl⟩

/-- The forbidden configuration reached: the device is asked to wrap `k0` under `k0`
itself, which only the second handle makes possible (Rocq `k0_is_wrapped_under_itself`). -/
theorem k0_is_wrapped_under_itself :
    (⟨s_w2, 2⟩ : Node Strand) ∈ C' ∧ unsTerm (⟨s_w2, 2⟩ : Node Strand) = ⟪↑k0⟫_k0 :=
  ⟨by indb_in, rfl⟩

/-- The attack, completed: `k0` was created as a device key and never wrapped under
anything the penetrator knows, yet here it is on the network as itself
(Rocq `k0_appears_in_the_clear`). -/
theorem k0_appears_in_the_clear :
    (⟨s_d2, 2⟩ : Node Strand) ∈ C' ∧ unsTerm (⟨s_d2, 2⟩ : Node Strand) = (k0 : 𝔸) :=
  ⟨by indb_in, rfl⟩

end KMPTypeConfusion

namespace KMPKeyInjection

/-! ### The key injection run

Encrypt-then-unwrap: the penetrator has the device encrypt a key it already knows, then has
that ciphertext imported as a key, so it ends up holding a valid device handle for a key of
its own choosing.

Importing an attacker key becomes a secrecy flaw exactly when that key may then be used to
wrap other keys: the penetrator would collect the wraps and open them with a key it knows.
The secure templates policy prevents that step, since the type it stamps on an imported key
may encrypt data and nothing of key type. -/

/-- The key declared fresh (Rocq notation `Fresh`). -/
abbrev Fresh : 𝔸 → Prop := fun a ↦ a = k2

/-- The penetrator emits the key it chose (Rocq notation `s_p`). -/
abbrev s_p : Strand := (0, [⊕ ↑katt])
/-- Creation of `k2` (Rocq notation `s_c`). -/
abbrev s_c : Strand := (1, [⊕ ⟪↑k2 ⋅ ↑K2⟫_mk])
/-- Encryption of `katt` with `k2` (Rocq notation `s_e`). -/
abbrev s_e : Strand := (2, [⊖ ↑katt, ⊖ ⟪↑k2 ⋅ ↑K2⟫_mk, ⊕ ⟪↑katt⟫_k2])
/-- Unwrap of the ciphertext as a key (Rocq notation `s_u`). -/
abbrev s_u : Strand := (3, [⊖ ⟪↑katt⟫_k2, ⊖ ⟪↑k2 ⋅ ↑K2⟫_mk, ⊕ ⟪↑katt ⋅ ↑K2⟫_mk])

/-- The key injection run (Rocq `C''`). -/
def C'' : Bundle Strand where
  nodes := [
    ⟨s_p, 0⟩, ⟨s_c, 0⟩,
    ⟨s_e, 0⟩, ⟨s_e, 1⟩, ⟨s_e, 2⟩,
    ⟨s_u, 0⟩, ⟨s_u, 1⟩, ⟨s_u, 2⟩].reverse
  intra := [
    (⟨s_e, 0⟩, ⟨s_e, 1⟩), (⟨s_e, 1⟩, ⟨s_e, 2⟩),
    (⟨s_u, 0⟩, ⟨s_u, 1⟩), (⟨s_u, 1⟩, ⟨s_u, 2⟩)].reverse
  inter := [
    (⟨s_p, 0⟩, ⟨s_e, 0⟩),   -- the key the penetrator chose
    (⟨s_c, 0⟩, ⟨s_e, 1⟩),   -- a device handle, to encrypt with
    (⟨s_e, 2⟩, ⟨s_u, 0⟩),   -- the ciphertext, fed back as if a wrap
    (⟨s_c, 0⟩, ⟨s_u, 1⟩)    -- the same handle, now to unwrap with
    ].reverse

/-- Every step is a legitimate role under the policy the paper calls secure: the first is
a penetrator strand (Rocq `etu_penetrator`). -/
theorem etu_penetrator : PenetratorStrand KPmd s_p := .ptK _ _ trivial
/-- `s_c` is a create strand (Rocq `etu_create`). -/
theorem etu_create : KMPStrand secure_templates Fresh s_c := by solve_role
/-- `s_e` is an encrypt strand (Rocq `etu_encrypt`). -/
theorem etu_encrypt : KMPStrand secure_templates Fresh s_e := by solve_role
/-- `s_u` is an unwrap strand (Rocq `etu_unwrap`). -/
theorem etu_unwrap : KMPStrand secure_templates Fresh s_u := by solve_role

/-- `C''` is a bundle (Rocq `C''_is_bundle`). -/
theorem C''_is_bundle : IsBundle C'' := by ind_bundle

/-- `C''` is a bundle of the strand space of `secure_templates` (Rocq `C''_is_KMP`). -/
theorem C''_is_KMP : BundleInSS C'' (KMPStrandSpace secure_templates Fresh) := by
  solve_bundle_in_SS using [etu_penetrator, etu_create, etu_encrypt, etu_unwrap]

/-- The key declared fresh originates at most once in `C''` (Rocq `C''_fresh_sound`). -/
theorem C''_fresh_sound : FreshSoundFor Fresh C'' := by
  rintro t rfl; solve_at_most_once_in

/-- The run ends with the penetrator holding a device handle, stamped with the imported
type, for a key it picked itself (Rocq `attacker_key_has_a_device_handle`). -/
theorem attacker_key_has_a_device_handle :
    (⟨s_u, 2⟩ : Node Strand) ∈ C'' ∧ unsTerm (⟨s_u, 2⟩ : Node Strand) = ⟪↑katt ⋅ ↑K2⟫_mk :=
  ⟨by indb_in, rfl⟩

/-- The injected key is not a device key, so `secrecy` says nothing about it and is not
contradicted: it speaks only of keys the device generated
(Rocq `injected_key_is_not_a_device_key`). -/
theorem injected_key_is_not_a_device_key : ¬ IsDeviceKey katt := nofun

/-- And here the injection leads nowhere: no key can be wrapped under `katt`, because the
imported type may encrypt data and nothing of key type. This is the step a policy has to
forbid (Rocq `nothing_wraps_under_the_injected_key`). -/
theorem nothing_wraps_under_the_injected_key (KT : KeyT) :
    ¬ secure_templates ⊢ K2 -[Enc]-> KDn KT := by
  simp [secure_templates, K1, K2, K3]

end KMPKeyInjection

end StrandsLean.Original.KMP
