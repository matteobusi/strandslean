/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/MinimalMPT.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.Bundles

@[expose] public section

/-!
# Minimal positive elements in traces (MPT)

The strand space papers repeatedly argue: "take a `⪯`-minimal node of the set of bundle
nodes whose term has property `p`; it is positive, and no earlier node of its strand has
property `p`". This file packages that argument once, for an arbitrary predicate `p` on
terms, so that protocol proofs only have to inspect the (concrete) traces of their roles.

The key point is that "`n` is the first positive node of trace `α` satisfying `p`" is
expressed by `Mpti`/`Mpt`, which are defined by structural recursion: on a concrete trace,
`simp [Mpt, Mpti, SignedTerm.IsPositive] at h` turns the hypothesis into an explicit
disjunction over the positions of the trace, one case per possible index of `n`.

Acronyms (from Rocq):
* mpti: minimal positive in trace, with index;
* mpt: minimal positive in trace.

## Main definitions

* `IsMpti n i j α p`: the declarative characterization: position `j - i` of `α` is
  positive and satisfies `p`, no earlier position satisfies `p`, and `n.index = j`.
* `IsMpt n i α p`: some index `j < i` satisfies `IsMpti n 0 j α p`.
* `Mpti`, `Mpt`: computable (by `simp`) equivalents of `IsMpti`, `IsMpt`.
* `nodesWith p B`: the nodes of `B` whose term satisfies `p` (Rocq `N`).
* `nodesWithBefore p B np`: those that moreover strictly precede `np` (Rocq `NW`).
* `nsubt B t`: the nodes of `B` whose term contains `t` (Rocq `Nsubt`).

## Main statements

* `is_mpti_iff_mpti`, `is_mpt_then_mpt`: the recursive versions agree with the
  declarative ones.
* `originates_then_mpt`, `mpti_then_originates`: origination of `t` is the MPT property
  for `p = (t ⊏ ·)`.
* `minimal_N_then_mpt`, `minimal_NW_then_mpt` (and their `is_mpti`/`mpti`/`is_mpt`
  variants): a `⪯`-minimal node of `nodesWith p B` (resp. `nodesWithBefore p B np`) is
  the minimal positive node of its trace satisfying `p`.
* `minimal_then_originates`: Lemma 2.8 of the S&P paper: a minimal node of `nsubt B t`
  is where `t` originates.

## Implementation notes

* The Rocq module functor `MPT (T St SSp B)` becomes plain generic declarations over
  `[TermSig A] [StrandSig S A]`; the section hypothesis `p_dec` becomes
  `[DecidablePred p]`.
* Rocq's `nth w α (⊖ τ)` is `α.getD w (⊖ τ)`, matching `Node.term`.
* The single-letter Rocq definitions `N`, `NW`, `Nsubt` are renamed `nodesWith`,
  `nodesWithBefore`, `nsubt` (lowerCamelCase data), and are `List.filter`s of `B.nodes`.
* Rocq's `NW` needs `B_is_bundle` because it filters with `bundle_ltb`. In Lean `≺` is
  decidable on any edge set (`bundleLtDec`), so `nodesWithBefore`, `NW_iff_inC_p` take
  no bundle hypothesis.
* Rocq's `p t x := t ⊏ x` and its `p_dec` are dropped: we write `(t ⊏ ·)`, and
  decidability is an instance.
* Arguments determined by hypotheses (`p`, `B`, `n`, `α`, `t`, `np`) are implicit; the
  bundle hypothesis `hB : IsBundle B` is explicit. So Rocq's partial applications such
  as `minimal_N_then_mpt p B_is_bundle p_dec` become `minimal_N_then_mpt hB`.
* Rocq's `Definition` aliases `Nsubtiff_inC_p`, `minimal_Nsubt_then_mpt`,
  `minimal_Nsubt_then_is_mpti` are theorems with the same names.
* `minimal_N_then_is_mpti` and `minimal_NW_then_is_mpti` share their proof through the
  private lemma `minimal_then_is_mpti_aux` (in Rocq the proof is duplicated).

## References

* F. J. Thayer, J. C. Herzog, J. D. Guttman, *Strand spaces: why is a security protocol
  correct?*, IEEE S&P 1998 (the "S&P paper"), Lemmas 2.7 and 2.8.
* The CSF 2025 / JLAMP papers on StrandsRocq, which introduce the MPT technique.
* Rocq source: `Common/MinimalMPT.v`.
-/

namespace StrandsLean

set_option linter.unusedSectionVars false

open Node Bundle

variable {A : Type} [TermSig A] {S : Type}

/-! ### Minimal positive in trace -/

section MPT

/-- `IsMpti n i j α p`: reading `α` from offset `i`, position `j - i` is positive and
satisfies `p`, no earlier position satisfies `p`, `i ≤ j`, and `j` is the index of `n`
(Rocq `is_mpti`). -/
def IsMpti (n : Node S) (i j : ℕ) (α : List (SignedTerm A)) (p : A → Prop) : Prop :=
  (∀ w, w < j - i → ¬ p (α.getD w (⊖ τ)).uns) ∧
  i ≤ j ∧
  p (α.getD (j - i) (⊖ τ)).uns ∧
  (α.getD (j - i) (⊖ τ)).IsPositive ∧
  n.index = j

/-- `IsMpt n i α p`: some index `j < i` is the index of `n` and the minimal positive
position of `α` satisfying `p` (Rocq `is_mpt`). -/
def IsMpt (n : Node S) (i : ℕ) (α : List (SignedTerm A)) (p : A → Prop) : Prop :=
  ∃ j, j < i ∧ IsMpti n 0 j α p ∧ n.index = j

/-- Position `w + 1` of `a :: α` is position `w` of `α` (Rocq `nth_S_cons_element`;
it is `List.getD_cons_succ`). -/
theorem nth_S_cons_element (a : SignedTerm A) (α : List (SignedTerm A)) (d : SignedTerm A)
    (w : ℕ) : (a :: α).getD (w + 1) d = α.getD w d :=
  List.getD_cons_succ

/-- `IsMpti n i j α p` fails when `j < i` (Rocq `is_mpti_overflow1`). -/
theorem is_mpti_overflow1 {α : List (SignedTerm A)} {n : Node S} {i j : ℕ} {p : A → Prop}
    (h : j < i) : ¬ IsMpti n i j α p :=
  fun ⟨_, hle, _⟩ ↦ absurd hle (by omega)

/-- `IsMpti n i j α p` fails when position `j - i` is past the end of `α`
(Rocq `is_mpti_overflow2`). -/
theorem is_mpti_overflow2 {n : Node S} {i j : ℕ} {α : List (SignedTerm A)} {p : A → Prop}
    (hlen : α.length ≤ j - i) : ¬ IsMpti n i j α p :=
  fun ⟨_, _, _, hpos, _⟩ ↦ by
    -- out of range, the term is the default `⊖ τ`, which is not positive
    simp [List.getElem?_eq_none hlen, SignedTerm.IsPositive] at hpos

/-- When `j = i`, `IsMpti` only inspects the head of the trace (Rocq `is_mpti_head`). -/
theorem is_mpti_head (t : SignedTerm A) (α : List (SignedTerm A)) (n : Node S) {i j : ℕ}
    (p : A → Prop) (h : j = i) :
    IsMpti n i j (t :: α) p ↔ p t.uns ∧ t.IsPositive ∧ n.index = i := by
  subst h
  simp [IsMpti]

/-- When `i < j`, `IsMpti` on `t :: α` is `IsMpti` on `α` from offset `i + 1`, plus
`¬ p t` (Rocq `is_mpti_cons`). -/
theorem is_mpti_cons (t : SignedTerm A) (α : List (SignedTerm A)) (n : Node S) {i j : ℕ}
    (p : A → Prop) (h : i < j) :
    IsMpti n i j (t :: α) p ↔ IsMpti n (i + 1) j α p ∧ ¬ p t.uns := by
  -- shift every position of `t :: α` by one to read it in `α`
  have hji : j - i = (j - (i + 1)) + 1 := by omega
  simp only [IsMpti, hji, List.getD_cons_succ]
  constructor
  · rintro ⟨hall, -, hp, hpos, hidx⟩
    refine ⟨⟨fun w hw ↦ ?_, by omega, hp, hpos, hidx⟩, ?_⟩
    · simpa using hall (w + 1) (by omega)
    · simpa using hall 0 (by omega)
  · rintro ⟨⟨hall, -, hp, hpos, hidx⟩, ht⟩
    refine ⟨fun w hw ↦ ?_, by omega, hp, hpos, hidx⟩
    -- position `0` is `t`; position `w + 1` is position `w` of `α`
    cases w with
    | zero => simpa using ht
    | succ w => simpa using hall w (by omega)

/-- A `Prop` equivalent to `IsMpti n i j tr p` (see `is_mpti_iff_mpti`), computed by
recursion on the trace so that `simp` unfolds it on concrete traces (Rocq `mpti`). -/
def Mpti (n : Node S) (i j : ℕ) : List (SignedTerm A) → (A → Prop) → Prop
  | [], _ => False
  | t :: tr', p =>
    if i < j then ¬ p t.uns ∧ Mpti n (i + 1) j tr' p
    else if i = j then p t.uns ∧ t.IsPositive ∧ n.index = i
    else False

/-- `Mpti n i j α p` fails when `j < i` (Rocq `mpti_overflow1`). -/
theorem mpti_overflow1 (α : List (SignedTerm A)) (n : Node S) {i j : ℕ} (p : A → Prop)
    (h : j < i) : ¬ Mpti n i j α p := by
  cases α with
  | nil => simp [Mpti]
  | cons t α => simp [Mpti, show ¬ i < j by omega, show i ≠ j by omega]

/-- `Mpti n i j α p` fails when position `j - i` is past the end of `α`
(Rocq `mpti_overflow2`). -/
theorem mpti_overflow2 (α : List (SignedTerm A)) (n : Node S) {i j : ℕ} (p : A → Prop)
    (hlen : α.length ≤ j - i) : ¬ Mpti n i j α p := by
  induction α generalizing i with
  | nil => simp [Mpti]
  | cons t α ih =>
    simp only [List.length_cons] at hlen
    -- the trace is nonempty and `j - i` is past it, so `i < j` and we recurse
    simp only [Mpti, show i < j by omega, ite_true, not_and]
    exact fun _ ↦ ih (by omega)

/-- When `j = i`, `Mpti` only inspects the head of the trace (Rocq `mpti_head`). -/
theorem mpti_head (t : SignedTerm A) (α : List (SignedTerm A)) (n : Node S) {i j : ℕ}
    (p : A → Prop) (h : j = i) :
    Mpti n i j (t :: α) p ↔ p t.uns ∧ t.IsPositive ∧ n.index = i := by
  subst h
  simp [Mpti]

/-- When `i < j`, `Mpti` on `t :: α` is `Mpti` on `α` from offset `i + 1`, plus `¬ p t`
(Rocq `mpti_cons`). -/
theorem mpti_cons (t : SignedTerm A) (α : List (SignedTerm A)) (n : Node S) {i j : ℕ}
    (p : A → Prop) (h : i < j) :
    Mpti n i j (t :: α) p ↔ Mpti n (i + 1) j α p ∧ ¬ p t.uns := by
  simp [Mpti, h, and_comm]

/-- The declarative `IsMpti` and the recursive `Mpti` agree (Rocq `is_mpti_iff_mpti`). -/
theorem is_mpti_iff_mpti (α : List (SignedTerm A)) (n : Node S) (i j : ℕ) (p : A → Prop) :
    IsMpti n i j α p ↔ Mpti n i j α p := by
  induction α generalizing i with
  | nil =>
    simp [IsMpti, Mpti, SignedTerm.IsPositive]
  | cons t α ih =>
    -- compare offset and target index; each case is one of the lemmas above
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [is_mpti_cons t α n p hlt, mpti_cons t α n p hlt, ih]
    · rw [is_mpti_head t α n p rfl, mpti_head t α n p rfl]
    · exact iff_of_false (is_mpti_overflow1 hgt) (mpti_overflow1 _ n p hgt)

/-- A `Prop` implied by `IsMpt n i tr p` (see `is_mpt_then_mpt`): the disjunction of
`Mpti n 0 j tr p` over `j < i`, computed by recursion on `i` (Rocq `mpt`). -/
def Mpt (n : Node S) : ℕ → List (SignedTerm A) → (A → Prop) → Prop
  | 0, _, _ => False
  | j + 1, tr, p => Mpt n j tr p ∨ Mpti n 0 j tr p

/-- The declarative `IsMpt` implies the recursive `Mpt` (Rocq `is_mpt_then_mpt`). -/
theorem is_mpt_then_mpt {n : Node S} {p : A → Prop} {α : List (SignedTerm A)} :
    ∀ {i : ℕ}, IsMpt n i α p → Mpt n i α p
  | 0, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | i + 1, ⟨j, hj, hm, hidx⟩ => by
    rw [Mpt]
    -- either the witness is below `i` (recurse) or it is `i` itself
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact .inl (is_mpt_then_mpt ⟨j, hlt, hm, hidx⟩)
    · exact .inr ((is_mpti_iff_mpti ..).mp hm)

/-- If the index of `n` is the minimal positive position of `α` satisfying `p`, then
`IsMpt n α.length α p` (Rocq `is_mpti_then_is_mpt`). -/
theorem is_mpti_then_is_mpt {n : Node S} {α : List (SignedTerm A)} {p : A → Prop}
    (h : IsMpti n 0 n.index α p) : IsMpt n α.length α p := by
  refine ⟨n.index, ?_, h, rfl⟩
  -- the index is in range, otherwise `IsMpti` would overflow
  by_contra hge
  exact is_mpti_overflow2 (by omega) h

/-- The minimal positive position satisfying `p` is unique: no index other than that of
`n` satisfies `IsMpti` (Rocq `is_mpti_unique`). -/
theorem is_mpti_unique {n : Node S} {α : List (SignedTerm A)} {p : A → Prop}
    (h : IsMpti n 0 n.index α p) {j : ℕ} (hne : j ≠ n.index) : ¬ IsMpti n 0 j α p := by
  rintro ⟨hnotp, -, hp, -⟩
  obtain ⟨hnotp', -, hp', -⟩ := h
  simp only [Nat.sub_zero] at *
  -- whichever of the two indices is smaller contradicts minimality of the other
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hnotp' j hlt hp
  · exact hnotp _ hlt hp'

end MPT

/-! ### Origination as a minimal positive in trace -/

section Originates

variable [StrandSig S A]

/-- A node is positive iff its signed term is. New helper (no Rocq counterpart, where
the two notions coincide by `simpl`). -/
theorem isPositive_iff_term_isPositive {n : Node S} :
    IsPositive n ↔ (term n).IsPositive := by
  unfold IsPositive SignedTerm.IsPositive; split <;> simp_all

/-- If `t` originates at `n`, then `n` is the minimal positive node of its trace containing
`t` (Rocq `originates_then_is_mpt`). -/
theorem originates_then_is_mpt {t : A} {n : Node S} (h : Originates t n) :
    IsMpt n (tr n.strand).length (tr n.strand) (t ⊏ ·) := by
  obtain ⟨hpos, hocc, hmin⟩ := h
  refine ⟨n.index, originates_lt ⟨hpos, hocc, hmin⟩, ?_, rfl⟩
  simp only [IsMpti, Nat.sub_zero]
  refine ⟨fun w hw ↦ ?_, Nat.zero_le _, hocc, isPositive_iff_term_isPositive.mp hpos, trivial⟩
  -- an earlier position of the strand is an intrastrand predecessor of `n`
  exact hmin ⟨n.strand, w⟩ (lt_intrastrand_index hw rfl)

/-- `simp`-friendly form of `originates_then_is_mpt`: for any `α` equal to the trace of
`n` (typically a concrete role trace), origination gives `Mpt n α.length α (t ⊏ ·)`
(Rocq `originates_then_mpt`). -/
theorem originates_then_mpt {α : List (SignedTerm A)} {n : Node S} {t : A}
    (htr : α = tr n.strand) (h : Originates t n) : Mpt n α.length α (t ⊏ ·) := by
  subst htr
  exact is_mpt_then_mpt (originates_then_is_mpt h)

/-- Conversely, if `n` is the minimal positive node of its trace containing `t`, then `t`
originates at `n` (Rocq `is_mpti_then_originates`). -/
theorem is_mpti_then_originates {t : A} {n : Node S}
    (h : IsMpti n 0 n.index (tr n.strand) (t ⊏ ·)) : Originates t n := by
  obtain ⟨hmin, -, hp, hpos, -⟩ := h
  simp only [Nat.sub_zero] at hmin hp hpos
  refine ⟨isPositive_iff_term_isPositive.mpr hpos, hp, fun n' hn' ↦ ?_⟩
  -- an intrastrand predecessor lies on the same strand at a smaller index
  have hs := intrastrand_same hn'
  have := hmin n'.index (intrastrand_index_lt hn')
  rwa [← hs] at this

/-- `Mpti` version of `is_mpti_then_originates` (Rocq `mpti_then_originates`). -/
theorem mpti_then_originates {t : A} {n : Node S}
    (h : Mpti n 0 n.index (tr n.strand) (t ⊏ ·)) : Originates t n :=
  is_mpti_then_originates ((is_mpti_iff_mpti ..).mpr h)

end Originates

/-! ### Minimal elements of sets of nodes satisfying `p` -/

section MinimalMPT

variable [StrandSig S A] {p : A → Prop} [DecidablePred p] {B : Bundle S}

/-- The nodes of `B` whose unsigned term satisfies `p` (Rocq `N`). -/
def nodesWith (p : A → Prop) [DecidablePred p] (B : Bundle S) : List (Node S) :=
  B.nodes.filter fun n ↦ decide (p (unsTerm n))

/-- Membership in `nodesWith p B` (Rocq `N_iff_inC_p`). -/
@[simp] theorem N_iff_inC_p {n : Node S} :
    n ∈ nodesWith p B ↔ n ∈ B ∧ p (unsTerm n) := by
  simp [nodesWith, Bundle.mem_def]

/-- `nodesWith p B` is sign-closed: membership depends only on the unsigned term
(second part of Lemma 2.6 of the S&P paper; Rocq `N_is_sign_closed`). -/
theorem N_is_sign_closed : SignClosed B (nodesWith p B) := by
  intro _ m m' hm hm' huns
  simp [hm, hm', huns]

/-- The nodes of `B` whose unsigned term satisfies `p` and that strictly precede `np`
(Rocq `NW`). Unlike Rocq (which filters with `bundle_ltb`), no bundle hypothesis is
needed, since `≺` is decidable on any edge set. -/
def nodesWithBefore (p : A → Prop) [DecidablePred p] (B : Bundle S) (np : Node S) :
    List (Node S) :=
  B.nodes.filter fun n ↦ decide (p (unsTerm n)) && decide (B.edges ⊢ n ≺ np)

/-- Membership in `nodesWithBefore p B np` (Rocq `NW_iff_inC_p`; no bundle hypothesis
needed, see `nodesWithBefore`). -/
@[simp] theorem NW_iff_inC_p {np n : Node S} :
    n ∈ nodesWithBefore p B np ↔ n ∈ B ∧ p (unsTerm n) ∧ B.edges ⊢ n ≺ np := by
  simp [nodesWithBefore, Bundle.mem_def]

/-- Common core of `minimal_N_then_is_mpti` and `minimal_NW_then_is_mpti`: a positive
`⪯`-minimal node `n` of `N` satisfying `p`, such that every earlier node of its strand
satisfying `p` is in `N`, is the minimal positive in its trace. -/
private theorem minimal_then_is_mpti_aux (hB : IsBundle B) {N : List (Node S)} {n : Node S}
    (hnB : n ∈ B) (hp : p (unsTerm n)) (hpos : IsPositive n) (hin : n ∈ N)
    (hmin : IsMinimal (BundleLe B.edges) n N)
    (hclosed : ∀ m : Node S, m ∈ B → p (unsTerm m) → m.strand = n.strand →
      m.index < n.index → m ∈ N) :
    IsMpti n 0 n.index (tr n.strand) p := by
  simp only [IsMpti, Nat.sub_zero]
  refine ⟨fun w hw hpw ↦ ?_, Nat.zero_le _, hp,
    isPositive_iff_term_isPositive.mp hpos, trivial⟩
  -- the earlier node `⟨n.strand, w⟩` is in `B` (prefix-closure), hence in `N`, and it
  -- precedes `n`: this contradicts minimality
  have hmB : (⟨n.strand, w⟩ : Node S) ∈ B := index_lt_strand_implies_is_node_of hB hw rfl hnB
  have hne : (⟨n.strand, w⟩ : Node S) ≠ n := fun h ↦ by
    rw [← h] at hw; exact lt_irrefl _ hw
  exact hmin hin _ (hclosed _ hmB hpw rfl hw) hne
    (index_le_strand_implies_bundle_le hB hw.le rfl hnB)

variable (hB : IsBundle B)
include hB

/-- `nodesWithBefore p B np` is weakly sign-closed: each negative member is preceded by a
positive member, namely its sender (Rocq `NW_is_weak_sign_closed`). -/
theorem NW_is_weak_sign_closed (np : Node S) :
    SignClosedWeak B (nodesWithBefore p B np) := by
  intro hsub m hm hneg
  -- the sender `m'` has the same term and precedes `m`, hence also `np`
  obtain ⟨m', hm'B, hpos, hlt, huns⟩ :=
    interstrand_exists_prec_positive_lt_uns hB (hsub m hm) hneg
  obtain ⟨-, hp, hmnp⟩ := NW_iff_inC_p.mp hm
  exact ⟨m', NW_iff_inC_p.mpr ⟨hm'B, huns ▸ hp, hlt.trans hmnp⟩, hpos, hlt⟩

/-- A `⪯`-minimal node `n` of `nodesWith p B` is the minimal positive node of its trace
`α` satisfying `p` (Lemma 2.7 of the S&P paper, generalized; Rocq
`minimal_N_then_is_mpti`). -/
theorem minimal_N_then_is_mpti {α : List (SignedTerm A)} {n : Node S}
    (htr : α = tr n.strand) (hin : n ∈ nodesWith p B)
    (hmin : IsMinimal (BundleLe B.edges) n (nodesWith p B)) : IsMpti n 0 n.index α p := by
  subst htr
  obtain ⟨hnB, hp⟩ := N_iff_inC_p.mp hin
  -- Lemma 2.7: the minimal element of a sign-closed set is positive
  have hpos :=
    minimal_is_positive hB (fun m hm ↦ (N_iff_inC_p.mp hm).1) N_is_sign_closed hin hmin
  exact minimal_then_is_mpti_aux hB hnB hp hpos hin hmin
    fun m hmB hpm _ _ ↦ N_iff_inC_p.mpr ⟨hmB, hpm⟩

/-- `Mpti` version of `minimal_N_then_is_mpti` (Rocq `minimal_N_then_mpti`). -/
theorem minimal_N_then_mpti {α : List (SignedTerm A)} {n : Node S}
    (htr : α = tr n.strand) (hin : n ∈ nodesWith p B)
    (hmin : IsMinimal (BundleLe B.edges) n (nodesWith p B)) : Mpti n 0 n.index α p :=
  (is_mpti_iff_mpti ..).mp (minimal_N_then_is_mpti hB htr hin hmin)

/-- `IsMpt` version of `minimal_N_then_is_mpti` (Rocq `minimal_N_then_is_mpt`). -/
theorem minimal_N_then_is_mpt {α : List (SignedTerm A)} {n : Node S}
    (htr : α = tr n.strand) (hin : n ∈ nodesWith p B)
    (hmin : IsMinimal (BundleLe B.edges) n (nodesWith p B)) : IsMpt n α.length α p :=
  is_mpti_then_is_mpt (minimal_N_then_is_mpti hB htr hin hmin)

/-- `Mpt` version of `minimal_N_then_is_mpti`, the form used by protocol proofs: with `α`
a concrete trace, `simp [Mpt, Mpti]` enumerates the possible minimal nodes
(Rocq `minimal_N_then_mpt`). -/
theorem minimal_N_then_mpt {α : List (SignedTerm A)} {n : Node S}
    (htr : α = tr n.strand) (hin : n ∈ nodesWith p B)
    (hmin : IsMinimal (BundleLe B.edges) n (nodesWith p B)) : Mpt n α.length α p :=
  is_mpt_then_mpt (minimal_N_then_is_mpt hB htr hin hmin)

/-- A `⪯`-minimal node `n` of `nodesWithBefore p B np` is the minimal positive node of
its trace `α` satisfying `p` (weak version of Lemma 2.7 of the S&P paper; Rocq
`minimal_NW_then_is_mpti`). -/
theorem minimal_NW_then_is_mpti {np : Node S} {α : List (SignedTerm A)} {n : Node S}
    (htr : α = tr n.strand) (hin : n ∈ nodesWithBefore p B np)
    (hmin : IsMinimal (BundleLe B.edges) n (nodesWithBefore p B np)) :
    IsMpti n 0 n.index α p := by
  subst htr
  obtain ⟨hnB, hp, hnnp⟩ := NW_iff_inC_p.mp hin
  -- Lemma 2.7 (weak): the minimal element of a weakly sign-closed set is positive
  have hpos := minimal_is_positive_weak hB (fun m hm ↦ (NW_iff_inC_p.mp hm).1)
    (NW_is_weak_sign_closed hB np) hin hmin
  -- an earlier node of the strand precedes `n`, hence also `np`
  exact minimal_then_is_mpti_aux hB hnB hp hpos hin hmin fun m hmB hpm hs hlt ↦
    NW_iff_inC_p.mpr ⟨hmB, hpm, (index_lt_strand_implies_bundle_lt hB hlt hs hnB).trans hnnp⟩

/-- `Mpti` version of `minimal_NW_then_is_mpti` (Rocq `minimal_NW_then_mpti`). -/
theorem minimal_NW_then_mpti {np : Node S} {α : List (SignedTerm A)} {n : Node S}
    (htr : α = tr n.strand) (hin : n ∈ nodesWithBefore p B np)
    (hmin : IsMinimal (BundleLe B.edges) n (nodesWithBefore p B np)) :
    Mpti n 0 n.index α p :=
  (is_mpti_iff_mpti ..).mp (minimal_NW_then_is_mpti hB htr hin hmin)

/-- `IsMpt` version of `minimal_NW_then_is_mpti` (Rocq `minimal_NW_then_is_mpt`). -/
theorem minimal_NW_then_is_mpt {np : Node S} {α : List (SignedTerm A)} {n : Node S}
    (htr : α = tr n.strand) (hin : n ∈ nodesWithBefore p B np)
    (hmin : IsMinimal (BundleLe B.edges) n (nodesWithBefore p B np)) :
    IsMpt n α.length α p :=
  is_mpti_then_is_mpt (minimal_NW_then_is_mpti hB htr hin hmin)

/-- `Mpt` version of `minimal_NW_then_is_mpti` (Rocq `minimal_NW_then_mpt`). -/
theorem minimal_NW_then_mpt {np : Node S} {α : List (SignedTerm A)} {n : Node S}
    (htr : α = tr n.strand) (hin : n ∈ nodesWithBefore p B np)
    (hmin : IsMinimal (BundleLe B.edges) n (nodesWithBefore p B np)) :
    Mpt n α.length α p :=
  is_mpt_then_mpt (minimal_NW_then_is_mpt hB htr hin hmin)

end MinimalMPT

/-! ### Minimal elements of the set of nodes containing a subterm `t` -/

section MinimalOriginatesMPT

variable [StrandSig S A] {B : Bundle S}

/-- The nodes of `B` whose term contains `t` as a subterm (Rocq `Nsubt`, i.e.
`N (p t) B (p_dec t)` with Rocq `p t x := t ⊏ x`; here `p t` is just `(t ⊏ ·)`). -/
abbrev nsubt (B : Bundle S) (t : A) : List (Node S) := nodesWith (t ⊏ ·) B

/-- Membership in `nsubt B t` (Rocq `Nsubtiff_inC_p`, a `Definition` alias there). -/
theorem Nsubtiff_inC_p {t : A} {n : Node S} : n ∈ nsubt B t ↔ n ∈ B ∧ t ⊏ unsTerm n :=
  N_iff_inC_p

variable (hB : IsBundle B)
include hB

/-- `minimal_N_then_mpt` for `nsubt` (Rocq `minimal_Nsubt_then_mpt`, a `Definition`
alias there). -/
theorem minimal_Nsubt_then_mpt {t : A} {α : List (SignedTerm A)} {n : Node S}
    (htr : α = tr n.strand) (hin : n ∈ nsubt B t)
    (hmin : IsMinimal (BundleLe B.edges) n (nsubt B t)) : Mpt n α.length α (t ⊏ ·) :=
  minimal_N_then_mpt hB htr hin hmin

/-- `minimal_N_then_is_mpti` for `nsubt` (Rocq `minimal_Nsubt_then_is_mpti`, a
`Definition` alias there). -/
theorem minimal_Nsubt_then_is_mpti {t : A} {α : List (SignedTerm A)} {n : Node S}
    (htr : α = tr n.strand) (hin : n ∈ nsubt B t)
    (hmin : IsMinimal (BundleLe B.edges) n (nsubt B t)) : IsMpti n 0 n.index α (t ⊏ ·) :=
  minimal_N_then_is_mpti hB htr hin hmin

/-- Lemma 2.8 of the S&P paper: a `⪯`-minimal node of `nsubt B t` is where `t` originates
(Rocq `minimal_then_originates`). -/
theorem minimal_then_originates {n : Node S} {t : A} (hin : n ∈ nsubt B t)
    (hmin : IsMinimal (BundleLe B.edges) n (nsubt B t)) : Originates t n :=
  mpti_then_originates (minimal_N_then_mpti hB rfl hin hmin)

end MinimalOriginatesMPT

end StrandsLean
