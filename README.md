# Brill–Noether theory of graphs

This repository formalizes results about combinatorial Brill–Noether theory and
gonality of finite multigraphs in Lean 4. The code herein has been created
primarily with generative AI. It is meant for experimental purposes, as well as
preparation to be added to the [Palomar
registry](https://palomar-registry.org/). This work is ongoing, and new
contributions are welcome!

## Dependencies

These formalizations build upon [Mathlib](https://github.com/leanprover-community/mathlib4) and the following two repositories.

* [Chip-firing with Lean4](https://github.com/DhyeyMavani2003/chip-firing-with-lean), developed by Dhyey Mavani and Nathan Pflueger. This provides the basic notions of divisor theory on graphs, including the Riemann--Roch theorem.
* [Demazure products](https://github.com/npflueger/demazure), developed by Nathan Pflueger. This provides the theory of Demazure products on integer permutations, needed for vertex gluing arguments.

The build uses Lean and Mathlib v4.35.0. Both dependencies use Lean's
`module` system upstream, and each is pinned to the commit that updates it to
Lean and Mathlib v4.35.0. Exact Git commits are pinned in
`lakefile.toml` and recorded in `lake-manifest.json`; no vendored copies are needed. All project Lean sources
also use the module system.

## Source papers

- [A tropical proof of the Brill--Noether Theorem](https://doi.org/10.1016/j.aim.2012.02.019),
  by F. Cools, J. Draisma, S. Payne, and E. Robeva (2012). The finite-graph case
  of Theorem 1.1 has been formalized.
- [A note on Brill--Noether existence for graphs of low genus](https://doi.org/10.1307/mmj/1519095622),
  by S. Atanasov and D. Ranganathan (2018). The main low-genus existence
  theorem, for all graphs of genus at most five, has been formalized.
- [Treewidth is a lower bound on graph gonality](https://doi.org/10.5802/alco.124),
  by J. van Dobben de Bruyn and D. Gijswijt (2020). The theorem that treewidth
  is a lower bound for the divisorial gonality of a finite connected graph has
  been formalized.
- [Discrete and metric divisorial gonality can be different](https://doi.org/10.1016/j.jcta.2022.105619),
  by J. van Dobben de Bruyn, H. Smit, and M. van der Wegen (2022). The
  tricycle counterexample has been formalized in its discrete,
  regular-subdivision form; the paper's identification with metric gonality
  has not been formalized.
- [Catalan-many tropical morphisms to trees; Part I: Constructions](https://arxiv.org/abs/1909.12924),
  by J. Draisma and A. Vargas (2019). The main theorem, that a graph of genus `g`
  has gonality at most `⌈g/2⌉ + 1`, has been formalized in its discrete,
  regular-subdivision form; its identification with metric gonality has not
  been formalized. In even genus the construction follows the route of Part II
  below.
- [Catalan-many tropical morphisms to trees; Part II: A space and a count](https://arxiv.org/abs/2609.09109),
  by A. Vargas (2026). Its walk through the space of metric graphs by Whitehead
  moves is used in the proof of Part I here, and its count of tropical
  morphisms to trees has been adapted to a finite combinatorial model modulo 2
  in every even genus at least six. The submission uses the genus-six count
  for existence and the genus-eight count for the Brill–Noether rank bound.
- [Twice-marked banana graphs & Brill--Noether generality](https://doi.org/10.5802/alco.443),
  by N. Pflueger and N. Solomon (2025). The paper's principal results are
  formalized; formulation and scope differences are documented alongside the
  statements.

## Palomar entries

`Palomar/BNChains/` and `Palomar/GenusSix/` are complete entries, each with a
Mathlib-only challenge, its solution in `Palomar/Solutions/`, a comparator
configuration and formalization metadata. `Palomar/GenusSix/` covers
Brill–Noether existence and rank through genus six, and once-marked existence
through genus five.
`Palomar/SubdivisionGonality/` (the Draisma–Vargas bound on gonality up to
subdivision) is a draft: it states the theorems over a Mathlib-only vocabulary,
and its solution is still to be written.

## Contents

- `Utilities/` develops reusable graph-divisor infrastructure: rank and
  gonality, graph isomorphisms and contractions, gluing, transmission
  permutations, subdivisions, harmonic maps, and topological types of graphs.
  It also defines the discrete Brill–Noether rank `w^r_d` of Lim–Payne–Potashnik
  and Len (`Utilities/Foundations/BrillNoetherRank.lean`) and proves that it
  descends along odd regular subdivisions when two residual chips are involved
  (`Utilities/Subdivision/OddSubdivisionDescent.lean`): for every finite
  loopless multigraph `G`, if some odd regular subdivision of `G` has
  `w^1_4 ≥ 1`, then so does `G`. The long-handle lemma
  (`Utilities/Gluing/LongHandle.lean`) attaches a long path between two
  vertices `x` and `y` of a connected graph: a divisor of degree `d` and rank
  at least one on the new graph gives one on the old graph with a chip at `x`
  and a chip at `y`. See the [proof note](Research/long-handle-lemma.md).
- `Bananas/` formalizes the theory of twice-marked banana and theta graphs,
  including Jacobians and torsion, transmission permutations, wedge and chain
  constructions, and applications to chains of loops and theta graphs.
- `LowGenus/` formalizes the Atanasov–Ranganathan theorem proving
  Brill–Noether existence for connected graphs through genus five.
- `TreewidthGonality/` formalizes Seymour–Thomas bramble/treewidth duality and
  the theorem that treewidth is at most divisorial gonality.
- `Tricycle/` formalizes the tricycle counterexample showing that divisorial
  gonality can drop under regular subdivision.
- `GenusSixOddDescent/` proves that if any positive odd regular subdivision of a connected graph
  carries a degree-four divisor of rank at least one, then so does the graph itself
  (`GenusSixOddDescent.quartic_descent_odd`). It derives a conditional theorem: every connected genus-six graph
  satisfies Brill–Noether existence, provided each has such a divisor on some
  odd regular subdivision, a hypothesis supplied by the Draisma–Vargas count
  of `DraismaVargasCount`.
- `DraismaVargas/` formalizes the Draisma–Vargas bound in divisorial form: every
  connected finite graph of genus `g` has a regular subdivision carrying a
  divisor of degree `⌈g/2⌉ + 1` and rank at least one, and the same holds for
  graphs with positive integer edge lengths.
- `DraismaVargasCount/` proves that every connected graph of genus six has a
  regular subdivision of odd order carrying a divisor of degree four and rank
  at least one, by a mod-2 form of the Draisma–Vargas count of tropical
  morphisms to trees. Together with `GenusSixOddDescent` this gives
  Brill–Noether existence in genus six. It also proves the mod-2 count in every
  even genus `2k + 2` with `k ≥ 2`: over every connected cubic core, the number
  of open classes of odd multiplicity in degree `k + 2` has the parity of the
  Catalan number `catalan (k + 1)` (`DraismaVargasCount/EvenGenusParity.lean`).
  Its `IntegerCount` modules prove the integer form of the same count: over every
  connected cubic core of genus `2k + 2` with `k ≥ 2` and every positive general
  request, the open classes in degree `k + 2`, counted with the absolute value of
  their multiplicity, number exactly `catalan (k + 1)`
  (`DraismaVargas.Count.IntegerCount.openMultCount_eq_catalan`).
- `GenusSixExistence/` proves Brill–Noether existence for every connected graph
  of genus six, and hence through genus six, extending the Atanasov–Ranganathan
  theorem of `LowGenus`. Its through-six proof obtains the genus-five pencil by attaching
  a digon and applying genus six. For genera seven and eight,
  [ThroughEight.lean](GenusSixExistence/ThroughEight.lean) proves existence for all admissible
  pairs on graphs with a one-vertex cut whose two factors have genus at most six. It also
  reduces full existence through eight to a degree-five pencil on every genus-eight graph.
  The library also deduces once-marked Brill–Noether existence at
  every vertex of every connected graph of genus at most five. Its
  `BrillNoetherRank` modules prove that every connected graph of genus at most
  six has the expected Brill–Noether rank, `w^r_d ≥ min(ρ, d − r)`, with a prose
  proof in `Research/genus-six-brill-noether-rank.md`.
- `DraismaVargasMarkedCount/` proves the Draisma–Vargas count with ramification
  prescribed at marked points of the source. Over a connected cubic core of genus
  `g` with `k` marks, each of ramification one, and `g + k = 2K + 2` with `K ≥ 2`,
  the marked count in degree `K + 2` is `catalan (K + 1)`
  (`DraismaVargas.Count.MarkedCount.markedCount_eq_catalan`).
  With ramification `a` and `b` at two marks, in degree `d ≤ g` with
  `g + a + b + 2 = 2d`, it is `C(g, g + 1 − d + a) − C(g, g − d)`, for every
  genus `g ≥ 5`, and in genus four when `a` and `b` are odd
  (`DraismaVargas.Count.MarkedCountGeneral.typedCount_twiceMarked`).
- `DiagonalSecant/` proves the diagonal secant theorem: on every connected graph
  of genus `g ≥ 5` with `g ≡ 1, 2 (mod 4)` and every vertex `u`, some effective
  divisor `F` of degree two makes `(g − 3)u + F` a divisor of rank at least one,
  so the graph carries a pencil of degree `g − 1` with `g − 3` of its chips at `u`
  (`DiagonalSecant.diagonalSecant`, `DiagonalSecant.bnExists_one_genus_sub_one`).
  The parity input is the ramified count with ramification `g − 4` at `u` in
  degree `g − 1`, which is `g(g − 3)/2`, odd exactly in these residues.
  Attaching a cycle gives `DiagonalSecant.cycleSecant`: for `g ≥ 4` with
  `g ≡ 0, 1 (mod 4)` and vertices `u, v`, a pencil of degree `g` with a
  `(g − 2)`-fold point at `u` and a double point at `v`.
- `Highlights.lean` and `HighlightsStatements.lean` collect ten headline
  results in proved and Mathlib-only statement forms. `TwiceMarkedBananas.lean`
  and `TwiceMarkedBananasStatements.lean` provide a paper-order proved index
  and standalone statement audit for the paper of Pflueger and Solomon.

Genus-five rows 01, 02, 03, 04, 07, and 13 share the canonical two-pole construction in
[`LowGenus/GenusFiveTwoPole.lean`](LowGenus/GenusFiveTwoPole.lean).
It glues two genus-two canonical pencils by clamping firing scripts and
bending one connector potential when needed. Integer rounding then extends
the fixed core divisor over all permitted zero-length contraction faces in
[`GenusFiveTwoPoleClosed`](LowGenus/GenusFiveTwoPoleClosed.lean). See the
[proof and implementation note](Research/unmarked-genus-five-two-pole-proof.md).
The [proof comparison](Research/genus-five-proof-comparison.md) records the
source-size and compile-time measurements supporting replacement of the six
old proofs.

## Building

Install [Lean via `elan`](https://lean-lang.org/lean4/doc/setup.html), then run:

```bash
lake update
lake exe cache get
lake build
```

The default build checks the principal libraries and proved indexes. Individual
libraries can also be checked with, for example, `lake build LowGenus` or
`lake build TreewidthGonality`.

For work on the shared two-pole proof and its contraction closure, check their target with four
Lean threads:

```bash
LEAN_NUM_THREADS=4 lake build LowGenus.GenusFiveTwoPoleClosed
```

After changing its integration or the library roots, check both affected
libraries:

```bash
LEAN_NUM_THREADS=4 lake build Utilities LowGenus
```

## Statement verification

On Linux, with Git, Go, Rust/Cargo, and Python 3 installed, run:

```bash
./scripts/verify-comparator.sh
```

This checks all statement/solution pairs with pinned versions of Comparator,
`lean4export`, Landrun, and NanoDa. GitHub Actions runs the same check on pushes
and pull requests to `main`. Pass config paths to check only those pairs, for
example `./scripts/verify-comparator.sh Palomar/GenusSix/comparator.json`.

Shared statement/solution definitions use explicit proof terms where tactics
would generate private helpers with different module names. Comparator checks
these definition bodies, including their proofs, for exact agreement.

On macOS, where Landrun cannot run, set `PALOMAR_FAKE_LANDRUN=1` to replace it
with Comparator's development shim, which runs the build and export steps
without a sandbox; Go is then not needed:

```bash
PALOMAR_FAKE_LANDRUN=1 ./scripts/verify-comparator.sh Palomar/GenusSix/comparator.json
```

The statement, axiom and kernel checks are the same, so this is a useful check
before submission, but it is weaker evidence than the sandboxed run in CI.

## License

The repository is licensed under the [Apache License 2.0](LICENSE). Quoted and
adapted source material is identified in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md);
dependencies and cited mathematical sources retain their own licenses.
