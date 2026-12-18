/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_protocol.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.KMP.KMPPolicies

@[expose] public section

/-!
# The key management protocol

The roles of a security device (an API) that manages keys according to a policy `π`.
Keys stored in the device are represented by *handles*: a handle is a device key `k`
together with its type `KT`, encrypted under a master key `mk`, i.e. `⟪k ⋅ KT⟫_mk`.
The five roles are:

* create (`C`): emit a handle `⟪k ⋅ KT⟫_mk` for a fresh device key `k`;
* encrypt (`E`): given `m` and a handle of type `KT`, emit `⟪m⟫_k`, if `π ⊢ KT -[Enc]-> D`;
* decrypt (`D`): given `⟪m⟫_k` and a handle of type `KT`, emit `m`, if `π ⊢ KT -[Dec]-> D`;
* wrap (`W`): given two handles, emit `⟪k₁⟫_k₂`, if `π ⊢ KT₂ -[Enc]-> KT₁`;
* unwrap (`U`): given `⟪k₁⟫_k₂` and a handle of `k₂`, emit a handle `⟪k₁ ⋅ KT₁⟫_mk`, if
  `π ⊢ KT₂ -[Dec]-> KT₁`.

Master keys are the `symK` keys and device keys the `symK'` keys of `UTerms`; the
penetrator knows every other key (`KPmd`), including the `symKA` keys.

## Main definitions

* `IsMasterKey`, `IsDeviceKey`: master and device keys (Rocq `K_m`, `K_d`).
* `KPmd`: the keys known to the penetrator, i.e. neither master nor device keys
  (Rocq `K__P_md`).
* `FreshSoundFor Fresh B`: every term declared fresh originates at most once in `B`
  (Rocq `fresh_sound_for`).
* `KMPStrand π Fresh`: the regular strands of the protocol under policy `π`
  (Rocq `KMP_strand`).
* `KMPStrandSpace π Fresh`: regular and penetrator strands (Rocq `KMP_StrandSpace`).

## Main statements

* `K_m_then_not_K_d`, `K__P_md_then_not_K_d`, …: the three classes of keys are disjoint.
* `disjoint_regular_penetrator_strands`: no regular strand is a penetrator strand.

## Implementation notes

* `K_m_dec`, `K_d_dec` (and the decidability of `KPmd`) are `DecidablePred` instances.
* Constructors: `K_master ↦ IsMasterKey.master`, `K_device ↦ IsDeviceKey.device`,
  `KMP_C`, …, `KMP_U ↦ KMPStrand.kmpC`, …, `KMPStrand.kmpU`,
  `KMPSS_Api ↦ KMPStrandSpace.api`, `KMPSS_Pen ↦ KMPStrandSpace.pen`. The premises of the
  roles are conjunctions, as in Rocq.
* Rocq's `#k`, `$KT` are coercions (`↑k`, `↑KT`), `⟨m⟩_k` is written `⟪m⟫_k`.

## References

* R. Focardi, F. L. Luccio, *Secure Key Management Policies in Strand Spaces*.
* Rocq: `Original/Examples/kmp/KMP_protocol.v`.
-/

namespace StrandsLean.Original.KMP

open Node Bundle

/-! ### Master and device keys -/

/-- Master keys, the `symK` keys (Rocq `K_m`). -/
inductive IsMasterKey : K → Prop
  /-- Rocq `K_master`. -/
  | master (u : ℕ) : IsMasterKey (.symK u)

/-- Device keys, the `symK'` keys (Rocq `K_d`). -/
inductive IsDeviceKey : K → Prop
  /-- Rocq `K_device`. -/
  | device (u : ℕ) : IsDeviceKey (.symK' u)

/-- A key is a master key iff it is a `symK` key. -/
theorem isMasterKey_iff {k : K} : IsMasterKey k ↔ ∃ u, k = .symK u :=
  ⟨fun ⟨u⟩ ↦ ⟨u, rfl⟩, fun ⟨u, h⟩ ↦ h ▸ ⟨u⟩⟩

/-- A key is a device key iff it is a `symK'` key. -/
theorem isDeviceKey_iff {k : K} : IsDeviceKey k ↔ ∃ u, k = .symK' u :=
  ⟨fun ⟨u⟩ ↦ ⟨u, rfl⟩, fun ⟨u, h⟩ ↦ h ▸ ⟨u⟩⟩

/-- Being a master key is decidable (Rocq `K_m_dec`). -/
instance K_m_dec : DecidablePred IsMasterKey
  | .symK u => isTrue ⟨u⟩
  | .symK' _ | .symKA _ | .symKP _ _ | .pubK _ | .privK _ => isFalse nofun

/-- Being a device key is decidable (Rocq `K_d_dec`). -/
instance K_d_dec : DecidablePred IsDeviceKey
  | .symK' u => isTrue ⟨u⟩
  | .symK _ | .symKA _ | .symKP _ _ | .pubK _ | .privK _ => isFalse nofun

/-- A master key is not a device key (Rocq `K_m_then_not_K_d`). -/
theorem K_m_then_not_K_d {k : K} (hm : IsMasterKey k) : ¬ IsDeviceKey k := by
  rintro ⟨⟩; cases hm

/-- A device key is not a master key (Rocq `K_d_then_not_K_m`). -/
theorem K_d_then_not_K_m {k : K} (hd : IsDeviceKey k) : ¬ IsMasterKey k := by
  rintro ⟨⟩; cases hd

/-- The penetrator does not know master and device keys, and knows all the other keys
(Rocq `K__P_md`). -/
def KPmd : K → Prop
  | .symK _ => False
  | .symK' _ => False
  | _ => True

/-- Knowledge of a key by the penetrator is decidable. -/
instance : DecidablePred KPmd
  | .symK _ | .symK' _ => isFalse id
  | .symKA _ | .symKP _ _ | .pubK _ | .privK _ => isTrue trivial

set_option linter.style.nameCheck false in
/-- A penetrator key is not a device key (Rocq `K__P_md_then_not_K_d`). -/
theorem K__P_md_then_not_K_d {k : K} (h : KPmd k) : ¬ IsDeviceKey k := by
  rintro ⟨⟩; exact h

set_option linter.style.nameCheck false in
/-- A penetrator key is not a master key (Rocq `K__P_md_then_not_K_m`). -/
theorem K__P_md_then_not_K_m {k : K} (h : KPmd k) : ¬ IsMasterKey k := by
  rintro ⟨⟩; exact h

set_option linter.style.nameCheck false in
/-- A device key is not a penetrator key (Rocq `K_d_then_not_K__P_md`). -/
theorem K_d_then_not_K__P_md {k : K} (h : IsDeviceKey k) : ¬ KPmd k := by
  cases h; exact id

set_option linter.style.nameCheck false in
/-- A master key is not a penetrator key (Rocq `K_m_then_not_K__P_md`). -/
theorem K_m_then_not_K__P_md {k : K} (h : IsMasterKey k) : ¬ KPmd k := by
  cases h; exact id

/-! ### The strand space -/

/-- `Fresh` in the following `KMPStrand` definition is a declaration, not a property: it
has no meaning in this file. A strand space is intended only when `Fresh` is sound for the
bundle under analysis, i.e. satisfies `FreshSoundFor`; `KMPSecrecy.lean` and
`KMPSecrecyClosureImproved.lean` assume it (Rocq `fresh_sound_for`). -/
def FreshSoundFor (Fresh : 𝔸 → Prop) (B : Bundle Strand) : Prop :=
  ∀ t, Fresh t → OriginatesAtMostOnceIn B t

/-- The regular strands of the key management protocol under the policy `π`, where
`Fresh` declares the device keys that the create role generates (Rocq `KMP_strand`). -/
inductive KMPStrand (π : Policy) (Fresh : 𝔸 → Prop) : Strand → Prop
  /-- Create: a fresh device key `k`, of a type `KT` the policy mentions, is stored under
  the master key `mk` (Rocq `KMP_C`). -/
  | kmpC (k mk : K) (KT : KeyT) :
      IsDeviceKey k ∧ IsMasterKey mk ∧ Fresh k ∧ KDn KT ∈ policyTypes π →
      ∀ i, KMPStrand π Fresh (i, [⊕ ⟪↑k ⋅ ↑KT⟫_mk])
  /-- Encrypt: `m` is encrypted with a key of type `KT`, which may encrypt data
  (Rocq `KMP_E`). -/
  | kmpE (k mk : K) (KT : KeyT) (m : K) : IsMasterKey mk ∧ π ⊢ KT -[Enc]-> D →
      ∀ i, KMPStrand π Fresh (i, [⊖ ↑m, ⊖ ⟪↑k ⋅ ↑KT⟫_mk, ⊕ ⟪↑m⟫_k])
  /-- Decrypt: `⟪m⟫_k` is decrypted with a key of type `KT`, which may decrypt data
  (Rocq `KMP_D`). -/
  | kmpD (k mk : K) (KT : KeyT) (m : K) : IsMasterKey mk ∧ π ⊢ KT -[Dec]-> D →
      ∀ i, KMPStrand π Fresh (i, [⊖ ⟪↑m⟫_k, ⊖ ⟪↑k ⋅ ↑KT⟫_mk, ⊕ ↑m])
  /-- Wrap: the key `k1` of type `KT1` is encrypted with the key `k2` of type `KT2`, which
  may encrypt keys of type `KT1` (Rocq `KMP_W`). -/
  | kmpW (k1 k2 mk : K) (KT1 KT2 : KeyT) : IsMasterKey mk ∧ π ⊢ KT2 -[Enc]-> KDn KT1 →
      ∀ i, KMPStrand π Fresh (i, [⊖ ⟪↑k1 ⋅ ↑KT1⟫_mk, ⊖ ⟪↑k2 ⋅ ↑KT2⟫_mk, ⊕ ⟪↑k1⟫_k2])
  /-- Unwrap: `⟪k1⟫_k2` is decrypted with the key `k2` of type `KT2`, which may decrypt
  keys of type `KT1`, and `k1` is stored with type `KT1` (Rocq `KMP_U`). -/
  | kmpU (k1 k2 mk : K) (KT1 KT2 : KeyT) : IsMasterKey mk ∧ π ⊢ KT2 -[Dec]-> KDn KT1 →
      ∀ i, KMPStrand π Fresh (i, [⊖ ⟪↑k1⟫_k2, ⊖ ⟪↑k2 ⋅ ↑KT2⟫_mk, ⊕ ⟪↑k1 ⋅ ↑KT1⟫_mk])

/-- The strand space of the protocol: its regular strands and the penetrator strands for
the penetrator keys `KPmd` (Rocq `KMP_StrandSpace`). -/
inductive KMPStrandSpace (π : Policy) (Fresh : 𝔸 → Prop) : Strand → Prop
  /-- Regular strands (Rocq `KMPSS_Api`). -/
  | api {s : Strand} : KMPStrand π Fresh s → KMPStrandSpace π Fresh s
  /-- Penetrator strands (Rocq `KMPSS_Pen`). -/
  | pen {s : Strand} : PenetratorStrand KPmd s → KMPStrandSpace π Fresh s

/-- No regular strand is a penetrator strand (Rocq `disjoint_regular_penetrator_strands`).

Encrypt and decrypt carry a key, so their traces do not clash with the penetrator's own
encrypt and decrypt at the outermost constructor: the clash shows up one substitution
deeper, which `cases` finds by unification. -/
theorem disjoint_regular_penetrator_strands (π : Policy) (Fresh : 𝔸 → Prop) (s : Strand) :
    ¬ (KMPStrand π Fresh s ∧ PenetratorStrand KPmd s) := by
  rintro ⟨hr, hp⟩
  cases hr <;> cases hp

end StrandsLean.Original.KMP
