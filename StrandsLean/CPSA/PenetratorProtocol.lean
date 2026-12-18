/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `CPSA/PenetratorProtocol.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.CPSA.ChoiceRoles

@[expose] public section

/-!
# CPSA penetrator protocol

This file gives a CPSA-role presentation of the usual penetrator traces. The older
`PenetratorStrand` predicate in `CPSA/Instances/Penetrator.lean` carries a side condition
`KP m` for initially known atoms. Plain `Protocol` has no role-side premises, so the atom
roles below model the unconstrained schema where every basic atom may be generated.

Message variables are used only for values that have already been received before they
are sent. Consequently the protocol satisfies `WfProtocolNoMesgOrigination`.

## Main definitions

* `PenetratorProtocol.penNameRole`, …, `penHashRole`: the penetrator roles
  (Rocq `pen_name_role`, …, `pen_hash_role`).
* `PenetratorProtocol.penetratorRoles`, `PenetratorProtocol.penetratorProtocol`
  (Rocq `penetrator_roles`, `penetrator_protocol`).

## Main statements

* `PenetratorProtocol.penetrator_protocol_wf_no_mesg_origination`: the penetrator
  protocol is well-formed.

## Implementation notes

* Everything lives in the namespace `StrandsLean.CPSA.PenetratorProtocol`, as in the Rocq
  module `PenetratorProtocol`, so that the variable names `pn`, `pg`, … do not pollute
  `StrandsLean.CPSA`.
* Well-formedness is decidable (`RoleSyntax.lean`), so it is proved by `decide` instead
  of Rocq's case analysis.

## References

* M. Busi, R. Focardi, J. Guttman, F. Luccio, *Partial Order Semantics and Operational
  Semantics for Strand Spaces, via Rocq* (JLAMP), Section 4.3.
* Rocq: `CPSA/PenetratorProtocol.v`.
-/

namespace StrandsLean.CPSA.PenetratorProtocol

open DirectSyntax

/-- The name variable of the penetrator (Rocq `pn`). -/
def pn : TVar .name := ⟨"pn"⟩
/-- The text variable of the penetrator (Rocq `pt`). -/
def pt : TVar .text := ⟨"pt"⟩
/-- The data variable of the penetrator (Rocq `pd`). -/
def pd : TVar .data := ⟨"pd"⟩
/-- The tag variable of the penetrator (Rocq `ptag`). -/
def ptag : TVar .tag := ⟨"ptag"⟩
/-- The symmetric key variable of the penetrator (Rocq `pskey`). -/
def pskey : TVar .skey := ⟨"pskey"⟩
/-- The asymmetric key variable of the penetrator (Rocq `pakey`). -/
def pakey : TVar .akey := ⟨"pakey"⟩

/-- A message variable of the penetrator (Rocq `pg`). -/
def pg : TVar .mesg := ⟨"pg"⟩
/-- A message variable of the penetrator (Rocq `ph`). -/
def ph : TVar .mesg := ⟨"ph"⟩
/-- A key (message) variable of the penetrator (Rocq `pk`). -/
def pk : TVar .mesg := ⟨"pk"⟩

/-- Emit a name (Rocq `pen_name_role`). -/
def penNameRole : Role :=
  DEFROLE "pen-name"
  VARS [[pn] IS .name]
  TRACE [send (asMsg pn)]
  NONORIG []
  UNIQORIG []

/-- Emit a text (Rocq `pen_text_role`). -/
def penTextRole : Role :=
  DEFROLE "pen-text"
  VARS [[pt] IS .text]
  TRACE [send (asMsg pt)]
  NONORIG []
  UNIQORIG []

/-- Emit a datum (Rocq `pen_data_role`). -/
def penDataRole : Role :=
  DEFROLE "pen-data"
  VARS [[pd] IS .data]
  TRACE [send (asMsg pd)]
  NONORIG []
  UNIQORIG []

/-- Emit a tag (Rocq `pen_tag_role`). -/
def penTagRole : Role :=
  DEFROLE "pen-tag"
  VARS [[ptag] IS .tag]
  TRACE [send (asMsg ptag)]
  NONORIG []
  UNIQORIG []

/-- Emit a symmetric key (Rocq `pen_skey_role`). -/
def penSkeyRole : Role :=
  DEFROLE "pen-skey"
  VARS [[pskey] IS .skey]
  TRACE [send (asMsg pskey)]
  NONORIG []
  UNIQORIG []

/-- Emit an asymmetric key (Rocq `pen_akey_role`). -/
def penAkeyRole : Role :=
  DEFROLE "pen-akey"
  VARS [[pakey] IS .akey]
  TRACE [send (asMsg pakey)]
  NONORIG []
  UNIQORIG []

/-- Concatenate two messages (Rocq `pen_pair_role`). -/
def penPairRole : Role :=
  DEFROLE "pen-pair"
  VARS [[pg, ph] IS .mesg]
  TRACE [
    recv pg,
    recv ph,
    send cat{pg, ph}]
  NONORIG []
  UNIQORIG []

/-- Separate a concatenation (Rocq `pen_separate_role`). -/
def penSeparateRole : Role :=
  DEFROLE "pen-separate"
  VARS [[pg, ph] IS .mesg]
  TRACE [
    recv cat{pg, ph},
    send pg,
    send ph]
  NONORIG []
  UNIQORIG []

/-- Encrypt a message with a key (Rocq `pen_encrypt_role`). -/
def penEncryptRole : Role :=
  DEFROLE "pen-encrypt"
  VARS [[pk, ph] IS .mesg]
  TRACE [
    recv pk,
    recv ph,
    send enc{ph}_pk]
  NONORIG []
  UNIQORIG []

/-- Decrypt a ciphertext with the inverse key (Rocq `pen_decrypt_role`). -/
def penDecryptRole : Role :=
  DEFROLE "pen-decrypt"
  VARS [[pk, ph] IS .mesg]
  TRACE [
    recv (invk pk),
    recv enc{ph}_pk,
    send ph]
  NONORIG []
  UNIQORIG []

/-- Hash a message (Rocq `pen_hash_role`). -/
def penHashRole : Role :=
  DEFROLE "pen-hash"
  VARS [[pg] IS .mesg]
  TRACE [
    recv pg,
    send (hash pg)]
  NONORIG []
  UNIQORIG []

/-- The penetrator roles (Rocq `penetrator_roles`). -/
def penetratorRoles : List Role :=
  [penNameRole, penTextRole, penDataRole, penTagRole, penSkeyRole, penAkeyRole,
    penPairRole, penSeparateRole, penEncryptRole, penDecryptRole, penHashRole]

/-- The penetrator as a CPSA protocol (Rocq `penetrator_protocol`; JLAMP Section 4.3). -/
def penetratorProtocol : Protocol := ⟨penetratorRoles⟩

/-- The penetrator protocol never originates message variables
(Rocq `penetrator_protocol_wf_no_mesg_origination`). -/
theorem penetrator_protocol_wf_no_mesg_origination :
    WfProtocolNoMesgOrigination penetratorProtocol := by
  decide

/-- Sanity check: the decryption role receives `k⁻¹` and `⟪h⟫_k` and sends `h`, as the
`D` penetrator strand. -/
example (η : Valuation) :
    instantiateTrace η penDecryptRole.trace =
      [⊖ (η _ pk)⁻¹, ⊖ ⟪η _ ph⟫_(η _ pk), ⊕ η _ ph] := rfl

end StrandsLean.CPSA.PenetratorProtocol
