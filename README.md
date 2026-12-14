# StrandsLean

StrandsLean is a Lean 4 + Mathlib port of [StrandsRocq](https://github.com/strandsrocq/strandsrocq),
the mechanization of strand spaces that accompanies

> ["Strands Rocq: Why is a Security Protocol Correct, Mechanically?"](https://ieeexplore.ieee.org/document/11097857)
> by Matteo Busi, Riccardo Focardi, and Flaminia Luccio (CSF 2025,
> [arXiv](https://arxiv.org/abs/2502.12848))

and

> "Partial Order Semantics and Operational Semantics for Strand Spaces, via Rocq" by Matteo Busi,
> Riccardo Focardi, Joshua Guttman, and Flaminia Luccio (to appear in JLAMP).

It ports the **September 2026 release** of StrandsRocq (tag
[`sep-2026-release`](https://github.com/strandsrocq/strandsrocq/tree/sep-2026-release),
DOI [10.5281/zenodo.22939512](https://doi.org/10.5281/zenodo.22939512)) file by file. The aim is a
framework that feels like home to StrandsRocq users (same structure, same theorem names, same
notation wherever Lean allows it) while being idiomatic Lean 4: type classes instead of module
functors, structures with named fields instead of long conjunctions, Mathlib's relation and list
libraries, `decide` for concrete witnesses, and Mathlib coding and documentation style.

# Building

```
lake exe cache get   # fetch the Mathlib build cache
lake build
```

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain, Lean `v4.36.0`, is pinned
in `lean-toolchain`) and Mathlib `v4.36.0` (pinned in `lakefile.toml`). The development has no
`sorry`, no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`) and
no `native_decide`.

# A first taste

The SimpleAuth protocol of Section IV of the CSF 2025 paper, as written in
`StrandsLean/Original/Examples/SimpleAuth/SimpleAuth.lean`:

```lean
open StrandsLean Original

inductive SAInitiatorStrand (A B Na : T) : Strand → Prop
  | sasInit (i : ℕ) : SAInitiatorStrand A B Na (i, [⊕ A ⋅ B ⋅ Na, ⊖ ⟪Na ⋅ A⟫_(SK A B)])
```

which is the Rocq

```coq
Inductive SA_initiator_strand (A B Na : T) : Σ -> Prop :=
  | SAS_Init (i : nat) :
      SA_initiator_strand A B Na (i, [ ⊕ $A ⋅ $B ⋅ $Na; ⊖ ⟨ $Na ⋅ $A ⟩_(SK A B) ]).
```

That file is the walkthrough: every proof step is commented, as in the Rocq original.

# Structure

The layout mirrors StrandsRocq; Rocq `dir/file_name.v` is Lean
`StrandsLean/Dir/FileName.lean`.

* `StrandsLean/Common/`: the abstract theory of strand spaces.
    + `Strands.lean`: terms (`TermSig`), signed terms, strands (`StrandSig`), nodes, `⟶`, `⟹`,
      origination;
    + `BundleRelations.lean`, `Bundles.lean`: the causal orders `E ⊢ n ≺ n'`, `E ⊢ n ⪯ n'`
      (Mathlib's `Relation.TransGen`/`ReflTransGen`), bundles, origination relative to a bundle,
      minimal elements (Lemmas 2.6, 2.7);
    + `BundleInductive.lean`: the inductive characterization `IndBundle`, `IndBundle_sound`,
      `IndBundle_complete`;
    + `Enumerate.lean`, `BundleSizeInduction.lean`: enumerations compatible with a causal order,
      bundle-size and sink-removal induction;
    + `MinimalMPT.lean`, `RelMinimal.lean`: the minimal-element proof technique;
    + `StrandsTactics.lean`, `SanityTactics.lean`, `LogicalFacts.lean`, `SimpAttrs.lean`: the
      tactics (`simplify_prop`, `simplify_term`, `origin_to_mpt`, `ind_bundle`, `solve_role`,
      `solve_strandspace_bundle`, `solve_at_most_once_in`, …) under their Rocq names;
    + `EmbeddedTraceStrands.lean`: strands as `ℕ × List (SignedTerm A)`.
* `StrandsLean/Original/`: the development of the CSF 2025 paper.
    + `Instances/`: the term algebra `𝔸`, the penetrator, and `DefaultInstances.lean`, the
      environment the examples import;
    + `Examples/SimpleAuth/`, `Examples/NSL/`, `Examples/NSOriginal/`, `Examples/KMP/`: the case
      studies, with their witness bundles.
* `StrandsLean/CPSA/`: the CPSA-style protocol syntax and operational semantics of the JLAMP paper:
  `RoleSyntax`, `ChoiceRoles`, `PenetratorProtocol`, `Semantics`, `ComputableSemantics`,
  `LabelledSemantics`, `EnumerationSemantics`, `ProtocolExamples`, `PaperExamples`, and
  `Instances/` with the CPSA message algebra.

# Coming from Rocq

[`CONVENTIONS.md`](CONVENTIONS.md) is the full dictionary. In short:

| Rocq | Lean |
|---|---|
| `Module Type TermSig`, `StrandSig`, functors | `class TermSig A`, `class StrandSig S A`, `variable [TermSig A] [StrandSig S A]` |
| `UniverseSig`, `UniverseNat` | `[LinearOrder U]`, `ℕ` |
| `node__t`, `(s, i)`, `strand n`, `index n` | `structure Node S`, `⟨s, i⟩`, `n.strand`, `n.index` |
| `term n`, `uns_term n`, `is_positive n` | `term n`, `unsTerm n`, `IsPositive n` (with `open Node`) |
| `bundle_type`, `is_node_of n B`, `edges B` | `Bundle S`, `n ∈ B`, `B.edges` |
| `is_bundle B` (conjunction) | `IsBundle B`, a structure with fields `inter_unique`, `intra_closed`, `acyclic`, … |
| `E ⊢ n ≺ n'`, `E ⊢ n ⪯ n'` | unchanged |
| `⊕ m`, `⊖ m`, `n ⟶ n'`, `n ⟹ n'`, `n ⟹+ n'` | unchanged |
| `$A`, `#k` | `A`, `k` (coercions) |
| `⟨ m ⟩_ K` | `⟪m⟫_K` (`⟨` is Lean's anonymous constructor) |
| `[x; y]` | `[x, y]` |
| `X_dec` lemmas | `Decidable` instances |
| theorem names | unchanged |
| definition names | Lean style (`penetrator_strand` ↦ `PenetratorStrand`), each docstring names the Rocq original |

Notation is scoped: `open StrandsLean` for the core, `open StrandsLean Original` or
`open StrandsLean CPSA` for the term algebras.

# The Rosetta stone: paper ↔ Lean code

Theorem names are those of StrandsRocq, so the
[StrandsRocq Rosetta tables](https://github.com/strandsrocq/strandsrocq#the-rosetta-stone-paper--rocq-code)
apply verbatim after mapping file paths; the main entries follow.

## Strands Rocq (CSF 2025)

| Paper | Lean code |
|---|---|
| Strand spaces and bundles | `Common/Strands.lean` and `Common/Bundles.lean` |
| Terms, subterm relation | `𝔸`, `Subterm` in `Original/Instances/UTerms.lean` |
| Penetrator, bound on penetrator power | `PenetratorStrand`, `penetrator_bound` in `Original/Instances/Penetrator.lean` |
| Originates, uniquely originates | `Originates` in `Common/Strands.lean`; `OriginatesAtMostOnceIn`, `UniquelyOriginatesIn` in `Common/Bundles.lean` |
| Proof technique facts (Lemmas 2.6, 2.7) | `bundle_le_po`, `minimal_is_positive`, `minimal_is_positive_weak` in `Common/Bundles.lean`; `Common/MinimalMPT.lean` |
| Section IV.B–C | `Original/Examples/SimpleAuth/SimpleAuth.lean` |
| Section IV.D | `SimpleAuthWithB.lean`, `SimpleAuthFlawed.lean`, `SimpleAuthUntyped.lean` |
| Section IV.E | `SimpleAuthDual.lean`, `SimpleAuthDualBProtected.lean` |
| Section IV.F | `SimpleAuthMaximalEnc*.lean` |
| Section V.A (NSL, NS) | `Original/Examples/NSL/`, `Original/Examples/NSOriginal/` |
| Section V.B (KMP) | `Original/Examples/KMP/` |

## Partial Order Semantics (JLAMP)

| Paper | Lean code |
|---|---|
| Definition 2 - Bundle | `IsBundle` in `Common/Bundles.lean` |
| Figure 2, Theorems 1 and 3 | `IndBundle`, `IndBundle_sound`, `IndBundle_complete` in `Common/BundleInductive.lean` |
| Theorem 2, Lemma 1, Corollary 1 | `bundle_size_induction(_cor)`, `remove_sink_bundle`, `remove_sink_smaller`, `bundle_sink_induction(_alt)` in `Common/BundleSizeInduction.lean` |
| Section 4.1–4.2 - Roles, valuations, `defrole` | `CPSA/RoleSyntax.lean` |
| Figure 4 - Choice | `CPSA/ChoiceRoles.lean`, `paper_yes_no_choice_desugars` in `CPSA/PaperExamples.lean` |
| Section 4.3 - Penetrator roles | `CPSA/PenetratorProtocol.lean` |
| Figure 5 - Reachable pools | `PoolReachableFrom`, `ReachablePool` (`P ⊨ T`) in `CPSA/Semantics.lean` |
| Section 5.3 - Origination assumptions | `WfProtocolNoMesgOrigination` in `CPSA/RoleSyntax.lean` and `CPSA/Semantics.lean` |
| Section 6.1 - Representation, extension | `RepresentsPool`, `ExtendsPoolTrace` in `CPSA/Semantics.lean` |
| Theorems 4 and 5 | `bundle_of_reachable`, `reachable_of_wf_bundle` in `CPSA/Semantics.lean` |
| Section 7.1 | `CPSA/ComputableSemantics.lean` |
| Section 7.2, Figure 7 | `CPSA/LabelledSemantics.lean` (`reachable_poolT_has_labelsT`, `bundle_has_labelled_executionT`) |
| Section 7.3 | `Enumerates`, `IsCompatible`, `CompatEnum`, `omitAt` in `Common/Enumerate.lean`; `CPSA/EnumerationSemantics.lean` |
| Theorem 6 | `compatible_enumeration_has_labelled_execution` in `CPSA/EnumerationSemantics.lean` |
| Examples 1–2, 6–9, Section 8 | `CPSA/PaperExamples.lean` |

# Differences from StrandsRocq

Statements are the Rocq ones up to the Lean idioms listed above. Each file's module docstring
has an *Implementation notes* section listing its local deviations; the notable ones:

* `≺` is decidable on any finite edge set (Rocq derives it from acyclicity), so some lemmas lose a
  bundle hypothesis.
* Rocq's aborted `noninjective_agreement` in `SimpleAuthFlawed.v` becomes two proved theorems
  (`noninjective_agreement_weak`, `noninjective_agreement_of_eq`): Lean has no `Abort`.
* KMP: the secrecy argument shared by `KMP_secrecy.v` and `KMP_secrecy_closure_improved.v` is
  proved once (`SecrecyClosure`) and both files restate the Rocq theorems; closures are checked
  by `decide`.
* Witness tactics (`ind_bundle`, `solve_at_most_once_in`, …) compute with `decide` where Rocq
  performs case analysis.

# License

MIT, as StrandsRocq. See [LICENSE](LICENSE).
