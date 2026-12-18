/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_sanity.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.KMP.KMPSecrecy
public import StrandsLean.Original.Examples.KMP.KMPRuns

@[expose] public section

/-!
# Sanity checks for KMP with the original closure

What the original closure proves about the runs of `KMPRuns.lean`: on the honest run both
device keys stay secret; on the type confusion run the guarantee is unavailable for both
keys; on the key injection run it is unavailable for every key, since the original closure
reaches `D` from all the types of the secure templates policy.

## Main definitions

None: this file only states results about definitions of the files it imports.

## Main statements

* `KMPSanity.initial_types_compute`, `KMPSanity.k0_never_in_the_clear`,
  `KMPSanity.k1_never_in_the_clear`.
* `KMPTypeConfusion.k0_created_as_a_data_key`,
  `KMPTypeConfusion.secrecy_unavailable_for_k0`,
  `KMPTypeConfusion.secrecy_unavailable_for_k1`.

## Implementation notes

* The theorems are stated in the namespace of the run they are about (`KMPSanity`,
  `KMPTypeConfusion`), where Rocq states them at top level.
* Initial types on the concrete runs are computed by `decide`, where Rocq uses
  `reflexivity` (which is why `K_m_dec` and `K_d_dec` are transparent in Rocq: here they
  are instances defined by pattern matching).

## References

* Rocq: `Original/Examples/kmp/KMP_sanity.v`.
-/

namespace StrandsLean.Original.KMP

open Node Bundle

set_option linter.style.nameCheck false

namespace KMPSanity

/-! ### The honest run -/

/-- The initial types of the two device keys of the honest run, by computation
(Rocq `initial_types_compute`). -/
theorem initial_types_compute : initialType C k0 = KDn K2 ∧ initialType C k1 = KDn K1 := by
  decide

/-- `k0` never appears in the clear in the honest run: a consequence of `secrecy`
(Rocq `k0_never_in_the_clear`). -/
theorem k0_never_in_the_clear (n : Node Strand) (hn : n ∈ C) : (k0 : 𝔸) ≠ unsTerm n :=
  secrecy C_is_bundle C_is_KMP C_fresh_sound hierarchy_policy_is_closed k0 n hn ⟨0⟩
    (by rw [initial_types_compute.1]; exact hierarchy_closure_keeps_its_keys.1)

/-- `k1` never appears in the clear in the honest run (Rocq `k1_never_in_the_clear`). -/
theorem k1_never_in_the_clear (n : Node Strand) (hn : n ∈ C) : (k1 : 𝔸) ≠ unsTerm n :=
  secrecy C_is_bundle C_is_KMP C_fresh_sound hierarchy_policy_is_closed k1 n hn ⟨1⟩
    (by rw [initial_types_compute.2]; exact hierarchy_closure_keeps_its_keys.2)

end KMPSanity

namespace KMPTypeConfusion

/-! ### The type confusion run -/

/-- `k0` is created as a data key in `C'` (Rocq `k0_created_as_a_data_key`). -/
theorem k0_created_as_a_data_key : initialType C' k0 = KDn K2 := by decide

/-- The guarantee is not merely inapplicable to `k0`: `k0` does appear in the clear, at
the node `k0_appears_in_the_clear` names (Rocq `secrecy_unavailable_for_k0`). -/
theorem secrecy_unavailable_for_k0 (Ψ : Closure) (hΨ : IsClosure leaky_policy Ψ) :
    Ψ ⊢ D ∈ initialType C' k0 := by
  rw [k0_created_as_a_data_key]
  exact leaky_policy_reaches_D_from_K2 Ψ hΨ

/-- The guarantee is unavailable for `k1` too, which `k1_never_in_the_clear_on_the_attack`
keeps on this bundle with the improved closure (Rocq `secrecy_unavailable_for_k1`). -/
theorem secrecy_unavailable_for_k1 (Ψ : Closure) (hΨ : IsClosure leaky_policy Ψ) :
    Ψ ⊢ D ∈ initialType C' k1 := by
  rw [show initialType C' k1 = KDn K1 by decide]
  exact leaky_policy_reaches_D_from_K1 Ψ hΨ

end KMPTypeConfusion

/-! ### The key injection run

Nothing here: by `secure_templates_reaches_D_from_K1` (and `…_K2`, `…_K3`) the original
closure reaches `D` from all the types, so it cannot prove the security of any key. -/

end StrandsLean.Original.KMP
