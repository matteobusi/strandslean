# StrandsLean porting conventions

StrandsLean is a 1:1 Lean 4 port of StrandsRocq (tag `sep-2026-release`,
source in `../strandsrocq-public`). Goal: a Rocq user feels at home, but the code is
idiomatic Lean 4 + Mathlib. These rules keep the port uniform.

## Toolchain and build

- Lean `v4.36.0`, Mathlib `v4.36.0`. `autoImplicit` is off.
- **Never `import Mathlib`** (whole library): CategoryTheory's `⟶` clashes with our
  interstrand notation. Import targeted modules (`Mathlib.Logic.Relation`,
  `Mathlib.Data.List.*`, `Mathlib.Tactic.Common`, `Mathlib.Tactic.Linarith`, …).
- Check one file: `lake env lean StrandsLean/Path/File.lean` (its imports must be built).
  Build a module so others can import it: `lake build StrandsLean.Path.File`.
- No `sorry`, no `axiom`, no `admit`, no `native_decide` in the final code.
  `decide` is fine.
- `push_neg` is deprecated in this Mathlib: use `push Not` or explicit lemmas.

## Layout and file names

Rocq `Dir/Sub/file_name.v` ↦ Lean `StrandsLean/Dir/Sub/FileName.lean`
(UpperCamelCase). Directories: `Common`, `CPSA`, `CPSA/Instances`,
`Original/Instances`, `Original/Examples/{SimpleAuth,NSL,NSOriginal,KMP}`.
Every file starts with the copyright header and `Port of \`<rocq path>\``.

## Module system

Every file is a Lean module: after the copyright header it starts with `module`, then
`public import …` lines, then `@[expose] public section`, so all declarations and their
bodies are visible downstream (the witness proofs compute with `decide +kernel`).
Tactic files also `public meta import Lean` and mark their metaprograms `meta def`.
Avoid `split` in `Decidable` instances that kernel `decide` must unfold: it goes through
a private match splitter that other modules cannot see.

## From module functors to type classes

| Rocq | Lean |
|---|---|
| `Module Type TermSig` (`A`, `subterm`, `τ`) | `class TermSig (A : Type)` with `subterm`, `τ`, `decEq`, `decSubterm` |
| `Module Type StrandSig` (`Σ`, `tr`) | `class StrandSig (S : Type) (A : outParam Type)` with `tr`, `decEq` |
| `Module Type UniverseSig` (`U`, `U_leb`, …) | `[LinearOrder U]` |
| `UniverseNat` | `ℕ` |
| functor applications / `Include` | `variable {A : Type} [TermSig A] {S : Type} [StrandSig S A]` |
| `Module Export X := F T St …` | a namespace + `import`; concrete instances are `instance` declarations |
| `Section` + `Variable`/`Hypothesis` | `section` + `variable` (+ `include h` for hypotheses) |

Everything lives in `namespace StrandsLean` (sub-namespaces allowed, e.g.
`StrandsLean.Original`, `StrandsLean.CPSA`, `StrandsLean.SimpleAuth`).
Notation is `scoped`: users write `open StrandsLean`.

## Core vocabulary (already ported, `StrandsLean/Common/{Strands,BundleRelations,Bundles,RelMinimal}.lean`)

| Rocq | Lean |
|---|---|
| `sT`, `Plus m`, `Minus m`, `⊕ m`, `⊖ m` | `SignedTerm A`, `.plus m`, `.minus m`, `⊕ m`, `⊖ m` (notation level 60) |
| `uns` | `SignedTerm.uns` |
| `node__t := Σ * nat`, `(s, i)` | `structure Node S` with fields `strand`, `index`; write `⟨s, i⟩` |
| `strand n`, `index n` | `n.strand`, `n.index` |
| `term n`, `uns_term n` | `Node.term n`, `Node.unsTerm n` (`open Node`) |
| `is_positive n`, `is_negative n` | `Node.IsPositive n`, `Node.IsNegative n` (decidable) |
| `n ⟶ n'`, `⟶+`, `⟹`, `⟹+` | `Interstrand`/`InterstrandTrans`/`Intrastrand`/`IntrastrandTrans`, same notation; `⟹+` is `Relation.TransGen` |
| `occurs`, `originates` | `Occurs`, `Originates` |
| `edge__t`, `edge_set__t` | `Edge S`, `EdgeSet S := List (Edge S)` |
| `is_edge_of n n' C`, `incident_to n E` | `IsEdgeOf n n' C` (`(n,n') ∈ C`), `IncidentTo n E` |
| `set_union eq_edge__t_dec L E` | `L ∪ E` (`List.mem_union_iff`) |
| `set_In x L` / `In x L` | `x ∈ L` |
| `bundle_lt E n n'` / `E ⊢ n ≺ n'` | `BundleLt E n n'` = `Relation.TransGen (EdgeRel E)`; same notation |
| `bundle_le E n n'` / `E ⊢ n ⪯ n'` | `BundleLe E n n'` = `Relation.ReflTransGen (EdgeRel E)`; same notation |
| constructors `bundle_lt_one` … `bundle_le_multi` | theorems with the same names |
| `bundle_type`, `nodes`/`intra`/`inter` | `structure Bundle S`, `B.nodes`/`B.intra`/`B.inter` |
| `is_node_of n B` | `n ∈ B` (`Bundle.mem_def`) |
| `edges B` | `B.edges` |
| `is_sub B`, `is_bundle B` (conjunctions) | `structure IsSub B`, `structure IsBundle B extends IsSub B` with named fields `intra_sub`, `inter_sub`, `intra_nodes`, `inter_nodes`, `inter_unique`, `intra_closed`, `acyclic` |
| `Variable B. Hypothesis B_is_bundle : is_bundle B.` | `variable {B : Bundle S} (hB : IsBundle B)`; `include hB` |
| `originates_at_most_once_in`, `uniquely_originates_in` | `OriginatesAtMostOnceIn`, `UniquelyOriginatesIn` |
| `is_strand_of`, `node_subset_of`, `bundle_in_SS`, `strandspace_bundle` | `IsStrandOf`, `NodeSubsetOf`, `BundleInSS`, `StrandspaceBundle` |
| `sign_closed`, `sign_closed_weak` | `SignClosed B N`, `SignClosedWeak B N` |
| `minimal`, `is_minimal`, `exists_minimal` | `minimal R`, `IsMinimal R m N`, `exists_minimal` |
| `*_dec` lemmas returning `{P}+{~P}` | `Decidable`/`DecidableRel` **instances** |
| `Permutation` | `List.Perm` (`~`) |
| `relations`: `reflexive`/`antisymmetric`/`transitive` | spelled out as `∀` statements |

## Naming

- Theorems/lemmas: **keep the Rocq name verbatim** (they are `snake_case` already),
  so `grep`ping a Rocq name finds the Lean one.
- Definitions: data in `lowerCamelCase`, `Prop`-valued predicates and types in
  `UpperCamelCase`, e.g. `penetrator_strand ↦ PenetratorStrand`, `reachable_pool ↦
  ReachablePool`, `bundle_of_reachable` stays (it's a theorem).
  Every renamed definition gets a docstring ending with `(Rocq \`old_name\`)`.
- Inductive constructors: `lowerCamelCase` (`IndBundle_Send0 ↦ IndBundle.send0`),
  docstring mentions the Rocq constructor.
- Hypothesis names: `h…` style (`hB`, `hpos`), not `H…`.
- Notation: reuse Rocq's Unicode notation where it does not clash with Lean/Mathlib.
  Known clashes: `$` and `#` prefixes (use coercions `↑`/`Coe` instead), `⟨ m ⟩_ K`
  (use `⦃m⦄_K` or another non-bracket token — check it parses), `[x; y]` (Lean
  lists use `,`).

## Mathlib style and documentation (required)

Follow the [Mathlib style guide](https://leanprover-community.github.io/contribute/style.html)
and [documentation conventions](https://leanprover-community.github.io/contribute/doc.html):

- Lines ≤ 100 chars; 2-space indent; `by` at the end of the statement line; tactic
  blocks use `·` for goals; no `$`, use `<|`; `fun x ↦ …` (`↦`, not `=>`) in terms.
- Every file: copyright header, imports, then a module docstring `/-! # Title … -/`
  with sections `## Main definitions`, `## Main statements`, `## Implementation notes`
  (explain the design choices vs. Rocq here: why a structure instead of a conjunction,
  why a typeclass instead of a functor, why a statement shape changed, …) and
  `## References` (CSF 2025 paper / JLAMP paper section, Rocq file).
- **Every** `def`/`structure`/`inductive`/`class`/`instance` of interest and **every**
  theorem gets a docstring: what it states in words, the paper reference (e.g.
  "Lemma 2.7"), and the Rocq name if renamed. Use `/-! ### Subsection -/` headers to
  group results like Rocq `Section`s.
- Comment non-obvious proof steps briefly (`-- the sender is positive, so …`).
- Use Mathlib idioms: `@[simp]` on clean rewrite lemmas, `Iff` lemmas named `_iff`,
  implicit arguments when determined by hypotheses, `theorem` (not `lemma` mixed
  arbitrarily — either is fine, be consistent within a file: prefer `theorem`).
- Naming: Rocq theorem names are kept for grep-ability (see Naming); new helper lemmas
  follow Mathlib naming (`isPositive_iff`, `mem_edges_iff`, …).

## Proof style

- Short structured proofs: `obtain`/`rcases`/`rintro`, `simp`, `omega`, `decide`,
  `aesop`, `tauto` instead of long `specialize`/`destruct` chains.
- `inversion` ↦ `cases h` / `obtain` / `simp at h` / `injection`.
- `lia` ↦ `omega`. `easy`/`now` ↦ `simp_all`, `trivial`, `exact`, `tauto`.
- Rocq `Ltac` automation ↦ Lean `macro`/`syntax`+`macro_rules` or `elab` tactics, with
  the same name in `snake_case` (`simplify_prop`, `simplify_term`, …), extensible
  with `macro_rules` where Rocq used module-type tactic parameters (`TermTacticsSig`).
- Keep doc comments from Rocq (as `/-- … -/` or `/-! … -/`); drop dead commented code.
- Keep each theorem's statement faithful; if you must weaken/strengthen or reshape
  one, say so in its docstring and in your report.
