/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_sanity_improved.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.KMP.KMPSecrecyClosureImproved
public import StrandsLean.Original.Examples.KMP.KMPPolicyExamplesImproved
public import StrandsLean.Original.Examples.KMP.KMPRuns

@[expose] public section

/-!
# Sanity checks for KMP with the improved closure

The runs of `KMPRuns.lean`, read through the improved closure: on the honest run both
device keys stay secret; on the type confusion run `k1` stays secret although `k0` leaks;
on the key injection run the device key stays secret although the penetrator got a handle
of its own.

## Main definitions

None: this file only states results about definitions of the files it imports.

## Main statements

* `KMPSanity.k0_never_in_the_clear_improved`, `KMPSanity.k1_never_in_the_clear_improved`.
* `KMPTypeConfusion.k1_never_in_the_clear_on_the_attack`.
* `KMPKeyInjection.k2_never_in_the_clear`.

## Implementation notes

* As in `KMPSanity.lean`, the theorems are stated in the namespace of their run, and the
  initial types are computed by `decide` where Rocq relies on conversion.

## References

* Rocq: `Original/Examples/kmp/KMP_sanity_improved.v`.
-/

namespace StrandsLean.Original.KMP

open Node Bundle

set_option linter.style.nameCheck false

namespace KMPSanity

/-! ### The honest run -/

/-- `k0` never appears in the clear in the honest run, by the improved secrecy theorem
(Rocq `k0_never_in_the_clear_improved`). -/
theorem k0_never_in_the_clear_improved (n : Node Strand) (hn : n ∈ C) :
    (k0 : 𝔸) ≠ unsTerm n :=
  Improved.secrecy C_is_bundle C_is_KMP C_fresh_sound hierarchy_policy_is_closed_improved k0 n
    hn ⟨0⟩ (by rw [show initialType C k0 = KDn K2 by decide]
               exact hierarchy_closure_keeps_its_keys.1)

/-- `k1` never appears in the clear in the honest run, by the improved secrecy theorem
(Rocq `k1_never_in_the_clear_improved`). -/
theorem k1_never_in_the_clear_improved (n : Node Strand) (hn : n ∈ C) :
    (k1 : 𝔸) ≠ unsTerm n :=
  Improved.secrecy C_is_bundle C_is_KMP C_fresh_sound hierarchy_policy_is_closed_improved k1 n
    hn ⟨1⟩ (by rw [show initialType C k1 = KDn K1 by decide]
               exact hierarchy_closure_keeps_its_keys.2)

end KMPSanity

namespace KMPTypeConfusion

/-! ### The type confusion run -/

/-- `k1` never appears in the clear on the bundle where `k0` leaks. Compare
`secrecy_unavailable_for_k1` (Rocq `k1_never_in_the_clear_on_the_attack`). -/
theorem k1_never_in_the_clear_on_the_attack (n : Node Strand) (hn : n ∈ C') :
    (k1 : 𝔸) ≠ unsTerm n :=
  Improved.secrecy C'_is_bundle C'_is_KMP C'_fresh_sound leaky_policy_is_closed_improved k1 n
    hn ⟨1⟩ (by rw [show initialType C' k1 = KDn K1 by decide]
               exact K1_survives_the_leaky_policy)

end KMPTypeConfusion

namespace KMPKeyInjection

/-! ### The key injection run -/

/-- The device key stays secret although the penetrator got a handle of its own
(Rocq `k2_never_in_the_clear`). -/
theorem k2_never_in_the_clear (n : Node Strand) (hn : n ∈ C'') : (k2 : 𝔸) ≠ unsTerm n :=
  Improved.secrecy C''_is_bundle C''_is_KMP C''_fresh_sound secure_templates_is_closed k2 n
    hn ⟨2⟩ (by rw [show initialType C'' k2 = KDn K2 by decide]
               exact secure_templates_keeps_its_keys.2.1)

end KMPKeyInjection

end StrandsLean.Original.KMP
