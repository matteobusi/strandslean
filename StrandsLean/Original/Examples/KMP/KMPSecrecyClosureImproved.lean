/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Examples/kmp/KMP_secrecy_closure_improved.v` from StrandsRocq
(tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Examples.KMP.KMPSecrecy
public import StrandsLean.Original.Examples.KMP.KMPClosureImproved

@[expose] public section

/-!
# Secrecy of key management policies, with the improved closure

The secrecy guarantees of Focardi and Luccio, *Secure Key Management Policies in Strand
Spaces* (Theorems 1 and 2), proved using the improved closure of
`KMPClosureImproved.lean` instead of the original one.

## Main definitions

None: this file only states results about definitions of the files it imports.

## Main statements

* `Improved.IsClosure.secrecyClosure`: an improved closure has the properties the
  secrecy proof uses (`SecrecyClosure`).
* `Improved.no_minimal_is_regular`, `Improved.no_minimal_is_penetrator`,
  `Improved.N_KMP_no_minimal`: the set of nodes carrying an unprotected term has no
  minimal element.
* `Improved.device_key_secrecy` (Theorem 1): every term on the network is protected.
* `Improved.secrecy` (Theorem 2): a device key from whose initial type `D` is not
  reachable never appears in the clear.

## Implementation notes

Rocq's `KMP_secrecy_closure_improved.v` is a copy of `KMP_secrecy.v` in which only the
closure rules applied in the decrypt and unwrap cases of `no_minimal_is_regular` and in
the decryption case of `no_minimal_is_penetrator` differ. In Lean the shared definitions
(`initialType`, `Protected`, …) and the whole proof are those of `KMPSecrecy.lean`, which
proves the guarantees for any closure satisfying `SecrecyClosure`; this file only proves
that the improved closure does (`Improved.IsClosure.secrecyClosure`, which holds the rule
chain that differs: rule 5, then 6, then 4) and restates the theorems, under their Rocq
names, in the namespace `Improved`.

## References

* R. Focardi, F. L. Luccio, *Secure Key Management Policies in Strand Spaces*,
  Theorems 1 and 2.
* Rocq: `Original/Examples/kmp/KMP_secrecy_closure_improved.v`.
-/

namespace StrandsLean.Original.KMP.Improved

open Node Bundle

/-- An improved closure has the properties used by the secrecy proof. The rule chain that
replaces the original one: rule 5 (enc enable) moves both ends of the encryption entry,
rule 6 (dec enable) moves the decryption entry, and rule 4 (enc/dec) concludes. -/
theorem IsClosure.secrecyClosure {π : Policy} {Ψ : Closure} (hcl : IsClosure π Ψ) :
    SecrecyClosure π Ψ where
  policy_sub := hcl.policy_sub
  refl := hcl.refl
  D_enc := hcl.D_enc
  D_dec := hcl.D_dec
  reach_of_wrap _ _ _ _ _ _ henc hA hB hK hdec :=
    hcl.enc_dec _ _ _ (hcl.enc _ _ _ _ henc hB hA) (hcl.dec _ _ _ hdec hK)

variable {π : Policy} {Fresh : 𝔸 → Prop} {B : Bundle Strand} {ϕ : ClPolicy} {ℜ : Reachable}
  (hB : IsBundle B) (hKMP : BundleInSS B (KMPStrandSpace π Fresh))
  (hfresh : FreshSoundFor Fresh B)

include hB hKMP hfresh in
/-- No minimal node carrying an unprotected term is regular (Rocq `no_minimal_is_regular`
of `KMP_secrecy_closure_improved.v`). -/
theorem no_minimal_is_regular (hcl : IsClosure π (ϕ, ℜ)) {m : Node Strand}
    (hin : m ∈ nKMP B ϕ ℜ) (hmin : IsMinimal (BundleLe B.edges) m (nKMP B ϕ ℜ)) :
    ¬ KMPStrand π Fresh m.strand :=
  hcl.secrecyClosure.no_minimal_is_regular hB hKMP hfresh hin hmin

include hB hKMP in
/-- No minimal node carrying an unprotected term is a penetrator node (Rocq
`no_minimal_is_penetrator` of `KMP_secrecy_closure_improved.v`). -/
theorem no_minimal_is_penetrator (hcl : IsClosure π (ϕ, ℜ)) {m : Node Strand}
    (hin : m ∈ nKMP B ϕ ℜ) (hmin : IsMinimal (BundleLe B.edges) m (nKMP B ϕ ℜ)) :
    ¬ PenetratorNode KPmd m :=
  hcl.secrecyClosure.no_minimal_is_penetrator hB hKMP hin hmin

include hB hKMP hfresh in
/-- The set `nKMP` of nodes carrying an unprotected term has no minimal element (Rocq
`N_KMP_no_minimal` of `KMP_secrecy_closure_improved.v`). -/
theorem N_KMP_no_minimal (hcl : IsClosure π (ϕ, ℜ)) {m : Node Strand}
    (hin : m ∈ nKMP B ϕ ℜ) : ¬ IsMinimal (BundleLe B.edges) m (nKMP B ϕ ℜ) :=
  hcl.secrecyClosure.N_KMP_no_minimal hB hKMP hfresh hin

include hB hKMP hfresh in
/-- Theorem 1 of the paper, with the improved closure: every term on the network is
protected (Rocq `device_key_secrecy` of `KMP_secrecy_closure_improved.v`). -/
theorem device_key_secrecy (hcl : IsClosure π (ϕ, ℜ)) (m : Node Strand) (hm : m ∈ B) :
    Protected B ϕ ℜ (unsTerm m) :=
  hcl.secrecyClosure.device_key_secrecy hB hKMP hfresh m hm

include hB hKMP hfresh in
/-- Theorem 2 (Security) of the paper, with the improved closure: a device key `k` never
appears as plaintext if `D` is not reachable from its initial type (Rocq `secrecy` of
`KMP_secrecy_closure_improved.v`). -/
theorem secrecy (hcl : IsClosure π (ϕ, ℜ)) (k : K) (m : Node Strand) (hm : m ∈ B)
    (hdev : IsDeviceKey k) (hreach : ¬ (ϕ, ℜ) ⊢ D ∈ initialType B k) :
    (k : 𝔸) ≠ unsTerm m :=
  hcl.secrecyClosure.secrecy hB hKMP hfresh k m hm hdev hreach

end StrandsLean.Original.KMP.Improved
