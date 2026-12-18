/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_policy_examples_improved.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.KMP.KMPPolicyExamples
public import StrandsLean.Original.Examples.KMP.KMPClosureImproved

@[expose] public section

/-!
# Example policies and the improved closure

The policies of `KMPPolicyExamples.lean` against the improved closure, whose clauses 5 and 6
are tighter than the original ones. The leaky policy still leaks `K2` keys, but `K1` keys
survive; the secure templates policy has an improved closure from which `D` is reachable
from none of its key types.

## Main definitions

* `leaky_closure`, `secure_templates_closure`: improved closures of `leaky_policy` and
  `secure_templates`.

## Main statements

* `hierarchy_policy_is_closed_improved`, `leaky_policy_reaches_D_from_K2_improved`,
  `leaky_policy_is_closed_improved`, `K1_survives_the_leaky_policy`,
  `secure_templates_is_closed`, `secure_templates_keeps_its_keys`.

## Implementation notes

* As in `KMPPolicyExamples.lean`, concrete closures and non-memberships are checked by
  `decide` instead of Rocq's `closure_case` and `intuition discriminate`.

## References

* R. Focardi, F. L. Luccio, *Secure Key Management Policies in Strand Spaces*.
* Rocq: `Original/Examples/kmp/KMP_policy_examples_improved.v`.
-/

namespace StrandsLean.Original.KMP

set_option linter.style.nameCheck false

/-- `hierarchy_closure` is also an improved closure of `hierarchy_policy`. -/
theorem hierarchy_policy_is_closed_improved :
    Improved.IsClosure hierarchy_policy hierarchy_closure := by
  decide

/-- Tightening clauses 5 and 6 does not rule the collapse of `K2` out. It costs one more
ingredient, the reflexivity of clause 2 on `KDn K2`. -/
theorem leaky_policy_reaches_D_from_K2_improved (Ψ : Closure)
    (hΨ : Improved.IsClosure leaky_policy Ψ) : Ψ ⊢ D ∈ KDn K2 := by
  have hw : Ψ ⊢ KDn K1 =[Enc]=> KDn K2 := hΨ.policy_sub _ _ _ (by decide)
  have hu : Ψ ⊢ KDn K1 =[Dec]=> KDn K1 := hΨ.policy_sub _ _ _ (by decide)
  have hd : Ψ ⊢ KDn K2 =[Dec]=> D := hΨ.policy_sub _ _ _ (by decide)
  have hr0 : Ψ ⊢ KDn K2 ∈ KDn K2 := hΨ.refl _ (by decide)
  -- wrap a key encryption key, import it as one: the two levels now overlap
  have hmix : Ψ ⊢ KDn K1 ∈ KDn K2 := hΨ.enc_dec _ _ _ hw hu
  -- so whatever wraps keys at the upper level wraps them at the lower one too
  have hw0 : Ψ ⊢ KDn K2 =[Enc]=> KDn K2 := hΨ.enc _ _ _ _ hw hmix hr0
  -- and a key that both wraps keys and decrypts data turns keys into data
  exact hΨ.enc_dec _ _ _ hw0 hd

/-- An improved closure of `leaky_policy` from which `K1` survives, where the original
closure loses it. This closure and the next were found by saturating outside the proof
assistant: `Improved.IsClosure` checks them, and nothing claims or needs them to be the
least ones. -/
def leaky_closure : Closure :=
  ([(KDn K1, Enc, KDn K2), (KDn K1, Enc, D),
    (KDn K1, Dec, KDn K2), (KDn K1, Dec, KDn K1),
    (KDn K2, Enc, KDn K2), (KDn K2, Enc, D),
    (KDn K2, Dec, KDn K2), (KDn K2, Dec, KDn K1), (KDn K2, Dec, D),
    (D, Enc, KDn K2), (D, Enc, D),
    (D, Dec, KDn K2), (D, Dec, KDn K1), (D, Dec, D)],
   [(D, D), (D, KDn K2), (KDn K2, D), (KDn K2, KDn K2),
    (KDn K1, D), (KDn K1, KDn K2), (KDn K1, KDn K1)])

/-- `leaky_closure` is an improved closure of `leaky_policy`. -/
theorem leaky_policy_is_closed_improved : Improved.IsClosure leaky_policy leaky_closure := by
  decide

/-- `D` is not reachable from `K1` in `leaky_closure`. -/
theorem K1_survives_the_leaky_policy : ¬ leaky_closure ⊢ D ∈ KDn K1 := by
  decide

/-- An improved closure of `secure_templates`: its reachable sets are the four the paper
reports. -/
def secure_templates_closure : Closure :=
  ([(KDn K1, Enc, KDn K1), (KDn K1, Enc, KDn K2), (KDn K1, Enc, KDn K3),
    (KDn K1, Enc, D), (KDn K1, Dec, KDn K2),
    (KDn K2, Enc, D), (KDn K2, Dec, KDn K2),
    (KDn K3, Enc, D), (KDn K3, Dec, D), (KDn K3, Dec, KDn K2),
    (D, Enc, D), (D, Dec, D), (D, Dec, KDn K2)],
   [(D, D), (KDn K1, KDn K1), (KDn K3, KDn K3),
    (KDn K2, KDn K2), (KDn K2, KDn K1), (KDn K2, KDn K3), (KDn K2, D)])

/-- `secure_templates_closure` is an improved closure of `secure_templates`. -/
theorem secure_templates_is_closed :
    Improved.IsClosure secure_templates secure_templates_closure := by
  decide

/-- `D` is reachable from none of the key types in `secure_templates_closure`. -/
theorem secure_templates_keeps_its_keys :
    ¬ secure_templates_closure ⊢ D ∈ KDn K1 ∧
    ¬ secure_templates_closure ⊢ D ∈ KDn K2 ∧
    ¬ secure_templates_closure ⊢ D ∈ KDn K3 := by
  decide

end StrandsLean.Original.KMP
