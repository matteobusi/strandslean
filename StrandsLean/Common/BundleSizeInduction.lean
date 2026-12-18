/-
Copyright (c) 2026 StrandsLean contributors. All rights reserved.
Released under the license found in the LICENSE file.

Port of `Common/BundleSizeInduction.v` from StrandsRocq (tag `sep-2026-release`).
-/
module

public import StrandsLean.Common.BundleInductive

@[expose] public section

/-!
# Induction on the size of bundles

Induction principles for properties of bundles: strong induction on the number of
nodes, and induction by removal of a sink (a `⪯`-maximal node, see `Sink`).

## Main definitions

* `bundleSize B`: the number of nodes of `B` (Rocq `bundle_size`).
* `removeNode m B`: `B` without the node `m` and the edges entering it
  (Rocq `remove_node`).

## Main statements

* `bundle_size_induction`, `bundle_size_induction_cor`: strong induction on `bundleSize`.
* `remove_sink_bundle`, `remove_sink_smaller`: removing a sink yields a smaller bundle.
* `bundle_sink_induction_alt`, `bundle_sink_induction`: to prove `P B` for a bundle with
  duplicate-free nodes, it suffices to prove it assuming `P (removeNode m B)` for every
  sink `m`.

## Implementation notes

The Rocq functor `BundleSizeInduction T St SSp B BI` becomes plain declarations in the
`StrandsLean` namespace, generic over `[TermSig A] [StrandSig S A]`; downstream Rocq code
naming the instance `BundleSinkInduction.remove_node` refers to `StrandsLean.removeNode`.
Rocq's `set_remove eq_node__t_dec` is `List.erase`. Statement shapes are unchanged.

## References

* Rocq: `Common/BundleSizeInduction.v`.
-/

namespace StrandsLean

open Bundle

variable {A : Type} [TermSig A] {S : Type} [StrandSig S A]

/-! ### Induction on the number of nodes -/

/-- The size of a bundle is its number of nodes (Rocq `bundle_size`). -/
def bundleSize (B : Bundle S) : ℕ := B.nodes.length

/-- Strong induction on the size of bundles, with an explicit size bound `n`. -/
theorem bundle_size_induction (P : Bundle S → Prop)
    (hstep : ∀ b n, IsBundle b → (∀ c, IsBundle c → bundleSize c < n → P c) →
      bundleSize b ≤ n → P b) :
    ∀ n b, IsBundle b → bundleSize b ≤ n → P b := by
  intro n
  induction n with
  | zero => exact fun b hb hsize ↦ hstep b 0 hb (fun _ _ hlt ↦ absurd hlt (by omega)) hsize
  | succ n ih =>
    exact fun b hb hsize ↦ hstep b (n + 1) hb (fun c hc hlt ↦ ih c hc (by omega)) hsize

/-- Strong induction on the size of bundles. -/
theorem bundle_size_induction_cor (P : Bundle S → Prop)
    (hstep : ∀ b, IsBundle b → (∀ c, IsBundle c → bundleSize c < bundleSize b → P c) → P b) :
    ∀ b, IsBundle b → P b := fun b hb ↦
  bundle_size_induction P
    (fun b₀ _ hb₀ ih hsize ↦ hstep b₀ hb₀ fun c hc hlt ↦ ih c hc (by omega))
    (bundleSize b) b hb le_rfl

/-! ### Removing a sink -/

/-- Removes the node `m` and the edges leading to it from `B` (Rocq `remove_node`). -/
def removeNode (m : Node S) (B : Bundle S) : Bundle S :=
  ⟨B.nodes.erase m, removeEdgesTo m B.intra, removeEdgesTo m B.inter⟩

/-- Removing a sink from a bundle with duplicate-free nodes yields a bundle. -/
theorem remove_sink_bundle {b : Bundle S} {m : Node S} (hb : IsBundle b)
    (hnodup : b.nodes.Nodup) (hsink : Sink m b) : IsBundle (removeNode m b) :=
  is_bundle_remove_sink hb hnodup hsink

/-- Removing a sink strictly decreases the size of a bundle. The duplicate-freeness
hypothesis is unused but kept from Rocq. -/
theorem remove_sink_smaller {b : Bundle S} {m : Node S} (_hnodup : b.nodes.Nodup)
    (hsink : Sink m b) : bundleSize (removeNode m b) < bundleSize b :=
  set_remove_length_lt hsink.1

/-! ### Sink-removal induction -/

/-- Induction by sink removal: if `P b` follows from `P (removeNode m b)` for all sinks
`m` (whenever `b` is a duplicate-free bundle), then `P` holds for all such bundles. -/
theorem bundle_sink_induction_alt (P : Bundle S → Prop)
    (hstep : ∀ b, (∀ m, b.nodes.Nodup → IsBundle b → Sink m b → P (removeNode m b)) → P b) :
    ∀ b, b.nodes.Nodup → IsBundle b → P b := fun b _ hb ↦
  bundle_size_induction_cor P
    (fun _ hb₀ ih ↦ hstep _ fun _ hnodup₀ _ hsink ↦
      ih _ (remove_sink_bundle hb₀ hnodup₀ hsink) (remove_sink_smaller hnodup₀ hsink))
    b hb

/-- Induction by sink removal, with the bundle hypotheses available in the step. -/
theorem bundle_sink_induction (P : Bundle S → Prop)
    (hstep : ∀ b, b.nodes.Nodup → IsBundle b → (∀ m, Sink m b → P (removeNode m b)) → P b) :
    ∀ b, b.nodes.Nodup → IsBundle b → P b := fun b hnodup hb ↦
  bundle_sink_induction_alt (fun c ↦ c.nodes.Nodup → IsBundle c → P c)
    (fun c ih hnodupc hbc ↦ hstep c hnodupc hbc fun m hsink ↦
      -- the reduced bundle is still duplicate-free and a bundle
      ih m hnodupc hbc hsink (hnodupc.erase m) (remove_sink_bundle hbc hnodupc hsink))
    b hnodup hb hnodup hb

end StrandsLean
