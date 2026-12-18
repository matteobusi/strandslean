/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Original/Instances/Penetrator.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Original.Instances.DefaultInstances
public import StrandsLean.Common.MinimalMPT

@[expose] public section

/-!
# Penetrator strands

The penetrator (attacker) of the original strand spaces paper, and the penetrator bound:
keys that are not known to the penetrator and never originate on regular strands never
occur on penetrator strands.

## Main definitions

* `PenetratorStrand KP s`: `s` is a penetrator strand for the set of penetrator keys `KP`
  (Rocq `penetrator_strand`), with constructors `ptM`, `ptF`, `ptT`, `ptC`, `ptS`, `ptK`,
  `ptE`, `ptD` (Rocq `PT_M`, …, `PT_D`).
* `PenetratorNode`, `PenetratorKey`, `NeverOriginatesRegular`, `OriginatesRegular`.
* `PPair g h t`: `g ⋅ h ⊏ t` (Rocq `p_pair`), and the sets `np1AndP2`, `nwpPair`.

## Main statements

* `penetrator_bound_set`, `penetrator_bound`: the penetrator bound (Prop. 3.3 of
  [S&P'98]).
* `penetrator_never_learn_secure_decryption_key`,
  `penetrator_never_learn_secure_encryption_key`: corollaries for D and E strands.
* `penetrator_pair_not_minimal_g`, `penetrator_pair_not_minimal_h`: a component of a pair
  separated by an S strand is not minimal in a set of nodes whose property is
  not satisfied by the other component, if pairs are never built on regular strands.

## Implementation notes

* Rocq's section variable `K__P` is an explicit argument `KP` of the definitions.
* `Np1_and_p2`, `NWp_pair` take the bundle explicitly; the Rocq decidability
  hypotheses become instance arguments (`[DecidablePred (P1AndP2 p1 p2)]`);
  `p_pair_dec` and `NWp_pair_dec` (a duplicate of `NWp_pair`) are subsumed by the
  `Decidable` instance of `PPair`.
* The case analyses on penetrator strands use `simplify_prop` on the `Mpt`
  characterization of `MinimalMPT.lean`, as in Rocq.

## References

* F. J. Thayer Fábrega, J. C. Herzog, J. D. Guttman, *Strand Spaces: Why is a Security
  Protocol Correct?*, IEEE S&P 1998, Def. 2.7 and Prop. 3.3.
* Rocq: `Original/Instances/Penetrator.v`.
-/

namespace StrandsLean.Original

open Node Bundle

/-! ### Penetrator strands -/

section PenetratorStrands

variable (KP : K → Prop)

/-- Penetrator traces, parameterized by the set `KP` of keys known to the penetrator
(Rocq `penetrator_strand`). -/
inductive PenetratorStrand : Strand → Prop
  /-- Text message: emit an atomic text (Rocq `PT_M`). -/
  | ptM (t : T) (i : ℕ) : PenetratorStrand (i, [⊕ t])
  /-- Flushing: receive and discard (Rocq `PT_F`). -/
  | ptF (g : 𝔸) (i : ℕ) : PenetratorStrand (i, [⊖ g])
  /-- Tee: receive and send twice (Rocq `PT_T`). -/
  | ptT (g : 𝔸) (i : ℕ) : PenetratorStrand (i, [⊖ g, ⊕ g, ⊕ g])
  /-- Concatenation (Rocq `PT_C`). -/
  | ptC (g h : 𝔸) (i : ℕ) : PenetratorStrand (i, [⊖ g, ⊖ h, ⊕ g ⋅ h])
  /-- Separation (Rocq `PT_S`). -/
  | ptS (g h : 𝔸) (i : ℕ) : PenetratorStrand (i, [⊖ g ⋅ h, ⊕ g, ⊕ h])
  /-- Key: emit a key known to the penetrator (Rocq `PT_K`). -/
  | ptK (k : K) (i : ℕ) : KP k → PenetratorStrand (i, [⊕ k])
  /-- Encryption (Rocq `PT_E`). -/
  | ptE (k : K) (h : 𝔸) (i : ℕ) : PenetratorStrand (i, [⊖ k, ⊖ h, ⊕ ⟪h⟫_k])
  /-- Decryption (Rocq `PT_D`). -/
  | ptD (k : K) (h : 𝔸) (i : ℕ) : PenetratorStrand (i, [⊖ ↑k⁻¹, ⊖ ⟪h⟫_k, ⊕ h])

/-- An embedded-trace strand `(i, α)` has trace `α` (Rocq `strand_trace`). -/
theorem strand_trace {i : ℕ} {α : List (SignedTerm 𝔸)} {s : Strand} (h : (i, α) = s) :
    α = tr s := by
  subst h; rfl

/-- A node of a penetrator strand (Rocq `penetrator_node`). -/
def PenetratorNode (n : Node Strand) : Prop := PenetratorStrand KP n.strand

/-- A key known to the penetrator (Rocq `penetrator_key`). -/
def PenetratorKey (k : K) : Prop := KP k

/-- Key `k` only originates on penetrator nodes of `B` (Rocq `never_originates_regular`). -/
def NeverOriginatesRegular (k : K) (B : Bundle Strand) : Prop :=
  ∀ n, n ∈ B → Originates (k : 𝔸) n → PenetratorNode KP n

/-- Key `k` originates on a regular node of `B` (Rocq `originates_regular`). -/
def OriginatesRegular (k : K) (B : Bundle Strand) : Prop :=
  ∃ n, n ∈ B ∧ Originates (k : 𝔸) n ∧ ¬ PenetratorNode KP n

end PenetratorStrands

/-! ### The penetrator bound -/

section PenetratorBound

variable {B : Bundle Strand} (hB : IsBundle B)
include hB

/-- If `k_R` is not a penetrator key and never originates on regular strands, no node of
the bundle contains it (Prop. 3.3 of [S&P'98], Rocq `penetrator_bound_set`). -/
theorem penetrator_bound_set (KP : K → Prop) (k_R : K) (hnpen : ¬ PenetratorKey KP k_R)
    (hknreg : NeverOriginatesRegular KP k_R B) : nsubt B (k_R : 𝔸) = [] := by
  by_contra hne
  -- by Lemma 2.6 the set of nodes containing `k_R` has a minimal element `m` ...
  obtain ⟨m, hin, hmin⟩ := exists_minimal_bundle hB hne
  -- ... where `k_R` originates (Lemma 2.8) ...
  have horig := minimal_then_originates hB hin hmin
  -- ... so `m` is a penetrator node by assumption
  have hpen := hknreg m (Nsubtiff_inC_p.mp hin).1 horig
  obtain ⟨s, j⟩ := m
  -- on each penetrator trace, `k_R` can only originate on a `K` strand
  unfold PenetratorNode at hpen
  cases hpen <;>
  · have hmpt := originates_then_mpt rfl horig
    simp only [Mpt, Mpti, strands_simp] at hmpt
    simplify_prop in hmpt

/-- Penetrator nodes never contain a key that is not a penetrator key and never originates
on regular strands (Prop. 3.3 of [S&P'98], Rocq `penetrator_bound`). -/
theorem penetrator_bound (KP : K → Prop) (k_R : K) (hnpen : ¬ PenetratorKey KP k_R)
    (hknreg : NeverOriginatesRegular KP k_R B) (p : Node Strand) (hp : p ∈ B)
    (_ : PenetratorNode KP p) : ¬ (k_R : 𝔸) ⊏ unsTerm p := fun hsub ↦ by
  have hin : p ∈ nsubt B (k_R : 𝔸) := Nsubtiff_inC_p.mpr ⟨hp, hsub⟩
  rw [penetrator_bound_set hB KP k_R hnpen hknreg] at hin
  simp at hin

/-- The penetrator never learns a decryption key that is not a penetrator key and never
originates on regular strands: a `D` strand cannot use it
(Rocq `penetrator_never_learn_secure_decryption_key`). -/
theorem penetrator_never_learn_secure_decryption_key (KP : K → Prop) (s : Strand) (h : 𝔸)
    (k k' : K) (hnever : NeverOriginatesRegular KP k'⁻¹ B) (hpen : PenetratorStrand KP s)
    (htr : [⊖ ↑k⁻¹, ⊖ ⟪h⟫_k, ⊕ h] = tr s) (hin : ⟨s, 0⟩ ∈ B)
    (hnpen : ¬ PenetratorKey KP k'⁻¹) : k ≠ k' := by
  have hbound := penetrator_bound hB KP _ hnpen hnever _ hin hpen
  rintro rfl
  simplify_term_in hbound

/-- The penetrator never learns an encryption key that is not a penetrator key and never
originates on regular strands: an `E` strand cannot use it
(Rocq `penetrator_never_learn_secure_encryption_key`). -/
theorem penetrator_never_learn_secure_encryption_key (KP : K → Prop) (s : Strand) (h : 𝔸)
    (k k' : K) (hnever : NeverOriginatesRegular KP k' B) (hpen : PenetratorStrand KP s)
    (htr : [⊖ ↑k, ⊖ h, ⊕ ⟪h⟫_k] = tr s) (hin : ⟨s, 0⟩ ∈ B)
    (hnpen : ¬ PenetratorKey KP k') : k ≠ k' := by
  have hbound := penetrator_bound hB KP _ hnpen hnever _ hin hpen
  rintro rfl
  simplify_term_in hbound

end PenetratorBound

/-! ### Penetrator bounds on pairs -/

section PenBoundPairs

variable (KP : K → Prop) (p1 p2 : 𝔸 → Prop)

/-- Both `p1` and `p2` hold (Rocq `p1_and_p2`). -/
def P1AndP2 (t : 𝔸) : Prop := p1 t ∧ p2 t

variable [DecidablePred (P1AndP2 p1 p2)]

/-- The nodes of `B` whose term satisfies `p1` and `p2` (Rocq `Np1_and_p2`). -/
abbrev np1AndP2 (B : Bundle Strand) : List (Node Strand) := nodesWith (P1AndP2 p1 p2) B

/-- Membership in `np1AndP2` (Rocq `Np1_and_p2_iff_inC_p1_and_p2`). -/
theorem Np1_and_p2_iff_inC_p1_and_p2 {B : Bundle Strand} {n : Node Strand} :
    n ∈ np1AndP2 p1 p2 B ↔ n ∈ B ∧ P1AndP2 p1 p2 (unsTerm n) :=
  N_iff_inC_p

/-- The pair `g ⋅ h` is a subterm of `t` (Rocq `p_pair`). -/
def PPair (g h t : 𝔸) : Prop := g ⋅ h ⊏ t

/-- `PPair g h` is decidable (Rocq `p_pair_dec`). -/
instance (g h : 𝔸) : DecidablePred (PPair g h) := fun t ↦
  inferInstanceAs (Decidable (g ⋅ h ⊏ t))

/-- The nodes of `B` containing the pair `g ⋅ h` that strictly precede `np`
(Rocq `NWp_pair`, and its duplicate `NWp_pair_dec`). -/
abbrev nwpPair (B : Bundle Strand) (g h : 𝔸) (np : Node Strand) : List (Node Strand) :=
  nodesWithBefore (PPair g h) B np

/-- Membership in `nwpPair` (Rocq `NWp_pair_iff_inC_NWp_pair`). -/
theorem NWp_pair_iff_inC_NWp_pair {B : Bundle Strand} {g h : 𝔸} {np n : Node Strand} :
    n ∈ nwpPair B g h np ↔ n ∈ B ∧ PPair g h (unsTerm n) ∧ B.edges ⊢ n ≺ np :=
  NW_iff_inC_p

/-- `nwpPair` is weakly sign-closed (Rocq `NWp_pair_is_weak_sign_closed`). -/
theorem NWp_pair_is_weak_sign_closed {B : Bundle Strand} (hB : IsBundle B) (g h : 𝔸)
    (n : Node Strand) : SignClosedWeak B (nwpPair B g h n) :=
  NW_is_weak_sign_closed hB n

/-- The minimal node of `nwpPair` is the minimal positive node of its trace containing
`g ⋅ h` (Rocq `minimal_NWp_pair_then_mpt`). -/
theorem minimal_NWp_pair_then_mpt {B : Bundle Strand} (hB : IsBundle B) (g h : 𝔸)
    (np : Node Strand) {α : List (SignedTerm 𝔸)} {n : Node Strand} (htr : α = tr n.strand)
    (hin : n ∈ nwpPair B g h np) (hmin : IsMinimal (BundleLe B.edges) n (nwpPair B g h np)) :
    Mpt n α.length α (PPair g h) :=
  minimal_NW_then_mpt hB htr hin hmin

/-- Pairs `g ⋅ h` whose left component does not satisfy `p` are never built on regular
strands: the minimal node of `nwpPair` is a penetrator node (Rocq `pair_not_regular_g`). -/
def PairNotRegularG (B : Bundle Strand) (p : 𝔸 → Prop) : Prop :=
  ∀ g h n n', ¬ p g → n ∈ nwpPair B g h n' →
    IsMinimal (BundleLe B.edges) n (nwpPair B g h n') → PenetratorNode KP n

/-- Pairs `g ⋅ h` whose right component does not satisfy `p` are never built on regular
strands: the minimal node of `nwpPair` is a penetrator node (Rocq `pair_not_regular_h`). -/
def PairNotRegularH (B : Bundle Strand) (p : 𝔸 → Prop) : Prop :=
  ∀ g h n n', ¬ p h → n ∈ nwpPair B g h n' →
    IsMinimal (BundleLe B.edges) n (nwpPair B g h n') → PenetratorNode KP n

variable {KP p1 p2}

/-- On a separation strand `[⊖ g ⋅ h, ⊕ g, ⊕ h]`, the node emitting `g` is not minimal in
`np1AndP2` when `g` satisfies `p1` and `p2`, `h` does not satisfy `p2`, and such pairs are
only built by the penetrator: `g` was received before, by the concatenation strand that
built the pair (Rocq `penetrator_pair_not_minimal_g`). -/
theorem penetrator_pair_not_minimal_g {B : Bundle Strand} (hB : IsBundle B) (g h : 𝔸)
    (s : Strand) (_hpen : PenetratorStrand KP s) (htr : [⊖ g ⋅ h, ⊕ g, ⊕ h] = tr s)
    (hin : ⟨s, 1⟩ ∈ B) (hc : p1 g ∧ p2 g ∧ ¬ p2 h) (hnreg : PairNotRegularH KP B p2) :
    ¬ IsMinimal (BundleLe B.edges) ⟨s, 1⟩ (np1AndP2 p1 p2 B) := by
  have hs1 : ⟨s, 1⟩ ∈ np1AndP2 p1 p2 B := by
    rw [Np1_and_p2_iff_inC_p1_and_p2]
    unfold P1AndP2
    simplify_term
    exact ⟨hin, hc.1, hc.2.1⟩
  have hs0 : ⟨s, 0⟩ ∈ nwpPair B g h ⟨s, 1⟩ := by
    rw [NWp_pair_iff_inC_NWp_pair]
    refine ⟨index_lt_strand_implies_is_node_of hB (n' := ⟨s, 1⟩) (by simp) rfl hin, ?_,
      index_lt_strand_implies_bundle_lt hB (by simp) rfl hin⟩
    unfold PPair
    simplify_term
  obtain ⟨m0, hin0, hmin0⟩ := exists_minimal_bundle hB (List.ne_nil_of_mem hs0)
  have hpen0 := hnreg g h m0 ⟨s, 1⟩ hc.2.2 hin0 hmin0
  obtain ⟨s0, j⟩ := m0
  unfold PenetratorNode at hpen0
  intro hmin
  -- by the MPT characterization, only a concatenation strand can build the pair
  cases hpen0 <;>
    (have hmpt := minimal_NWp_pair_then_mpt hB g h _ rfl hin0 hmin0
     simp only [Mpt, Mpti, PPair, strands_simp] at hmpt
     simplify_prop in hmpt)
  -- its first node receives `g`, which satisfies `p1` and `p2`, and precedes `⟨s, 1⟩`
  obtain ⟨hm0B, -, hlt⟩ := NWp_pair_iff_inC_NWp_pair.mp hin0
  rename_i i0
  have hlt0 : B.edges ⊢ ⟨(i0, [⊖ g, ⊖ h, ⊕ g ⋅ h]), 0⟩ ≺ ⟨s, 1⟩ :=
    .trans (index_lt_strand_implies_bundle_lt hB (by simp) (by rfl) hm0B) hlt
  have hin00 : ⟨(i0, [⊖ g, ⊖ h, ⊕ g ⋅ h]), 0⟩ ∈ np1AndP2 p1 p2 B :=
    (Np1_and_p2_iff_inC_p1_and_p2 p1 p2).mpr
      ⟨index_lt_strand_implies_is_node_of hB (by simp) (by rfl) hm0B,
      by unfold P1AndP2; simplify_term; exact ⟨hc.1, hc.2.1⟩⟩
  exact hmin hs1 _ hin00 (by simp) (bundle_lt_then_le hlt0)

/-- On a separation strand `[⊖ g ⋅ h, ⊕ g, ⊕ h]`, the node emitting `h` is not minimal in
`np1AndP2` when `h` satisfies `p1` and `p2`, `g` does not satisfy `p2`, and such pairs are
only built by the penetrator: `h` was received before, by the concatenation strand that
built the pair (Rocq `penetrator_pair_not_minimal_h`). -/
theorem penetrator_pair_not_minimal_h {B : Bundle Strand} (hB : IsBundle B) (g h : 𝔸)
    (s : Strand) (_hpen : PenetratorStrand KP s) (htr : [⊖ g ⋅ h, ⊕ g, ⊕ h] = tr s)
    (hin : ⟨s, 2⟩ ∈ B) (hc : p1 h ∧ p2 h ∧ ¬ p2 g) (hnreg : PairNotRegularG KP B p2) :
    ¬ IsMinimal (BundleLe B.edges) ⟨s, 2⟩ (np1AndP2 p1 p2 B) := by
  have hs2 : ⟨s, 2⟩ ∈ np1AndP2 p1 p2 B := by
    rw [Np1_and_p2_iff_inC_p1_and_p2]
    unfold P1AndP2
    simplify_term
    exact ⟨hin, hc.1, hc.2.1⟩
  have hs0 : ⟨s, 0⟩ ∈ nwpPair B g h ⟨s, 2⟩ := by
    rw [NWp_pair_iff_inC_NWp_pair]
    refine ⟨index_lt_strand_implies_is_node_of hB (n' := ⟨s, 2⟩) (by simp) rfl hin, ?_,
      index_lt_strand_implies_bundle_lt hB (by simp) rfl hin⟩
    unfold PPair
    simplify_term
  obtain ⟨m0, hin0, hmin0⟩ := exists_minimal_bundle hB (List.ne_nil_of_mem hs0)
  have hpen0 := hnreg g h m0 ⟨s, 2⟩ hc.2.2 hin0 hmin0
  obtain ⟨s0, j⟩ := m0
  unfold PenetratorNode at hpen0
  intro hmin
  -- by the MPT characterization, only a concatenation strand can build the pair
  cases hpen0 <;>
    (have hmpt := minimal_NWp_pair_then_mpt hB g h _ rfl hin0 hmin0
     simp only [Mpt, Mpti, PPair, strands_simp] at hmpt
     simplify_prop in hmpt)
  -- its second node receives `h`, which satisfies `p1` and `p2`, and precedes `⟨s, 2⟩`
  obtain ⟨hm0B, -, hlt⟩ := NWp_pair_iff_inC_NWp_pair.mp hin0
  rename_i i0
  have hlt1 : B.edges ⊢ ⟨(i0, [⊖ g, ⊖ h, ⊕ g ⋅ h]), 1⟩ ≺ ⟨s, 2⟩ :=
    .trans (index_lt_strand_implies_bundle_lt hB (by simp) (by rfl) hm0B) hlt
  have hin01 : ⟨(i0, [⊖ g, ⊖ h, ⊕ g ⋅ h]), 1⟩ ∈ np1AndP2 p1 p2 B :=
    (Np1_and_p2_iff_inC_p1_and_p2 p1 p2).mpr
      ⟨index_lt_strand_implies_is_node_of hB (by simp) (by rfl) hm0B,
      by unfold P1AndP2; simplify_term; exact ⟨hc.1, hc.2.1⟩⟩
  exact hmin hs2 _ hin01 (by simp) (bundle_lt_then_le hlt1)

end PenBoundPairs

end StrandsLean.Original
