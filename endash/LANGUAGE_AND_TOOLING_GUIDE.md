# `endash` — `.en` Language, Tactic, CLI, MCP, & SDK Reference Guide

This guide documents the complete public interface of `endash` for mathematicians, developers, and AI/LLM agents.

---

## 1. `.en` Surface Language Syntax

`.en` files combine Lean 4-style inductive/dependent syntax with native directed categorical types and tactics.

### 1.1 Module Headers, Imports, Universes, & Namespaces

```lean
import Init.Prelude
import Init.Nat
import Cat.Adjunction
import HigherAlgebra.Triangulated

universe u v

namespace MyProject
  -- declarations here receive qualified name `MyProject.<name>`
end MyProject
```

### 1.2 Top-Level Declarations & Attributes

- **Definitions & Abbreviations**:
  ```lean
  @[simp]
  def double (n : Nat) : Nat := n + n

  @[simpl_nomatch]
  def guardedStep (n : Nat) : Nat :=
    match n with
    | 0 => 1
    | k + 1 => k

  abbrev EndNat := Nat -> Nat
  ```
- **Theorems & Lemmas** (proof-relevant separation enforced: `def` cannot project runtime data out of a `theorem`):
  ```lean
  @[tag "MP01", ha "1.1.2.14"]
  theorem double_zero : double 0 = 0 := by
    rfl
  ```
- **Inductive Types, Structures, & Typeclasses**:
  ```lean
  structure PointedType (α : Type) where
    pt : α

  class HasBase (α : Type) where
    base : α

  @[instance]
  def natHasBase : HasBase Nat := { base := 0 }
  ```
- **Supported Unfolding & Indexing Attributes**:
  - Unfolding control: `@[simp]`, `@[reducible]`, `@[semireducible]`, `@[simpl_nomatch]` (alias `@[nosimpl]`: unfolds under `simp`/`cbn` only when scrutinees are constructors), `@[irreducible]`, `@[instance]`.
  - Literature cross-reference tags: `@[tag "CODE"]`, `@[book "..."]`, `@[ha "..."]`, `@[kerodon "..."]`, `@[stacks "04VB"]`, `@[ega "..."]`, `@[sga "..."]`, `@[weil "..."]`, `@[rh "..."]`, `@[cisinski "..."]`, `@[mathlib "..."]`, `@[symmetry "..."]`, `@[hct "..."]`, `@[eff "..."]`, `@[vol0 "..."]`, `@[vol1 "..."]`, `@[vol2 "..."]`, `@[vol3 "..."]`.

### 1.3 Interactive Query Commands inside `.en` Files

```lean
#check @WalkingEnd.homEquivNat
#eval 2 + 3
#probe double 4
#probe -[Nat.add] double 4      -- block unfolding of listed constants
#probe only [double] double 4   -- unfold only listed constants
#print axioms double_zero
#tags "04VB"
```

### 1.4 Directed contexts and local families

Use `Sigma+ K E` for a covariant family E into CatCart and `Sigma- K E`
for a family on Op K. The binder syntax accepts one annotated variable
per total. Nest totals to give each new family access to the entire prefix.

```lean
import HigherCategory.DirectedContexts

def twiceExtended (K : StrictCat 0) (E : Functor K (CatCart 0))
    (D : Functor (Sigma+ K E) (CatCart 0)) : StrictCat 0 :=
  Sigma+ (u : Sigma+ K E), D.map0 u

theorem lastProjection (K : StrictCat 0) (E : Functor K (CatCart 0))
    (D : Functor (Sigma+ K E) (CatCart 0))
    (X Y : Obj (twiceExtended K E D)) (h : Obj (Hom (twiceExtended K E D) X Y)) :
    (sigmaFst (Sigma+ K E) D).map1 X Y h = h.fst := rfl
```

Use `sigmaFst` to project, `sigmaIntro` for the inclusion of a fibre,
`sigmaTransport` for the canonical positive lift and `sigmaMap` to
act by a displayed map. `sigmaReindex K L f E` takes the total of the
pullback along f to the original total over L. The negative forms of
projection, inclusion, mapping and reindexing have a `Contra` suffix.
`homAction F x` packages the strict action of F on represented Homs.
`forgetStrictLax` and `forgetStrictOplax` expose the corresponding
directions of a Cartesian transformation.

The modules `HigherCategory.ContextualSimplexAction` and
`HigherCategory.WeakActionCorrespondence` contain the flag action and
the comparison between triangle and compositor data. For monoidal laws
and split spine actions see `HigherAlgebra.MonoidalComposition` and
`HigherAlgebra.AssociativeSpines`.

---

## 2. Tactic Reference (`by ...`)

### 2.1 Core Logical, Equational, & Structural Tactics
- `intro x y ...` / `intros` — Introduce binders/hypotheses into context.
- `exact <term>` / `refine <term>` — Solve or refine the current goal with a term (with `_` holes in `refine`).
- `apply <lemma>` — Backward reasoning against the current target.
- `assumption` — Close goal from a matching local hypothesis.
- `rfl` / `refl` — Close definitional equality `a = a` (via Glued NbE conversion) or reflexive relations.
- `symm` / `trans <mid>` — Symmetry and transitivity of `=` or equivalences.
- `rw [h1, <- h2]` — Left-to-right or right-to-left equational rewriting.
- `simp [lem1, lem2]` / `simp only [...]` — Conditional/equational simplification respecting `@[simp]` and `@[simpl_nomatch]`.
- `cbn` / `dsimp` / `unfold f g` — Controlled call-by-name / definitional simplification / targeted constant unfolding.
- `have h : T := <proof>` / `let x : T := <val>` — Local forward lemmas and let-bindings.
- `obtain ⟨a, ha⟩ := h` / `cases h` / `induction n with | zero => ... | succ k ih => ...` — Destructuring and induction.
- `constructor` / `left` / `right` / `split` — Introduce `Sigma`/structure/`Prod` pairs or `Sum` injections.
- `ext x` / `congr` — Function/subtype extensionality and congruence closure.
- `calc a = b := p1 _ = c := p2` — Chained equational/relational `calc` blocks.
- `decide` — Kernel computation of `Decidable` propositions.
- `by_contra h` / `exfalso` — Constructive negation (`P -> Empty`) elimination.

### 2.2 Categorical & LCF-Certified CAS Tactics (`0` Axioms)
- `dosen_cut` — Discharges Došen unit–counit / Hom-equivalence adjunction triangle goals (`Cat.Adjunction`).
- `cas_matrix_eq` / `cas_snf` / `cas_homology` — Certifies exact `BigInt` matrix identities, unimodular Smith Normal Form $U M V = D$, and chain-complex homology (`Algebra.CAS`).
- `cas_cech_p1` — Certifies twisting-sheaf Čech cohomology $H^i(\mathbb{P}^1_k, \mathcal{O}(n))$ over $\mathbb{Q}$ or $\mathbb{F}_2$ (`Algebra.Geometry`).
- `cas_ext` / `cas_ext_mul` / `cas_spectral_seq` — Certifies projective/Koszul syzygy resolutions, $\mathrm{Ext}$/$\mathrm{Tor}$, multiplicative Yoneda $\mathrm{Ext}$ algebras, and multi-page UCSS/AHSS spectral sequences (`Cat.SpectralSeq`).
- `cas_bar_tor` / `cas_hochschild` / `cas_cotangent` — Certifies two-sided Bar $\mathrm{Tor}^A_*$, Hochschild $HH_*(A)$, and Jacobian naive cotangent cohomology $H_{0,1}(\mathbb{L}_{B/R})$.
- `cas_group` — Certifies Schreier–Sims strong generating sets (`SchreierCert`, `MemberCert`, `DerivedOrderCert`) and Todd–Coxeter coset enumerations (`CosetCert`).
- `cas_hilbert` — Certifies homogeneous Gröbner bases and Hilbert–Serre polynomials (`GradedAlg.HilbertCert`).
- `cas_derham` / `cas_cyclic` — Certifies algebraic de Rham cohomology (`DeRhamAlg.DeRhamCert`) and Connes cyclic/periodic cyclic homology (`CyclicAlg.CyclicCert`).
- `cas_lefschetz` / `cas_theta` / `cas_stepanov` — Certifies smooth elliptic-curve Frobenius traces & 4-square Hasse–Weil bounds (`WeilAlg.WeilTraceCert`), Heisenberg–Weil Poisson/seesaw (`ThetaAlg.ThetaSeesawCert`), and Stepanov auxiliary polynomials (`ThetaAlg.StepanovCert`).
- `cas_smith` / `cas_resultant` / `cas_gauss` — Certifies $p$-adic DVR cokernel Smith colengths (`SmithAlg.SmithDvrCert`), Sylvester Bézout resultants (`SmithAlg.ResultantLteCert`), and cyclotomic finite Fourier–Gauss duality (`SmithAlg.GaussGrowthCert`).
- `cas_pca` / `cas_trace` / `cas_realizer` — Synthesizes optimal `K, S, I, B, C` combinator reductions, step-bounded machine & Kleene trace certificates, and Blum–Swan / higher-assembly realizer witnesses.

---

## 3. Standard & Mathematical Library Index

### 3.1 Built-In Native Modules (`22` Modules, plain `.ts` source in `stdlib/ts/`)
- **Foundations & Lists**: `Init.Prelude`, `Init.Nat`, `Init.Data.List`, `Cat.ListBridge`
- **HoTT, Univalence, & Spectra**: `HoTT.Circle`, `Cat.UnivalentSIP`, `HoTT.Groupoidify`, `Cat.JoinSpectra`, `HoTT.Spectra`
- **Directed Category Theory**: `Cat.Yoneda`, `Cat.Equiv`, `Cat.NatSet`, `Cat.WalkingEnd`, `Cat.EckmannHiltonGray`, `Cat.Adjunction`, `Cat.MonadLCCC`, `Cat.Simplicial`, `Cat.Cubical`, `Cat.WeightedLimits`, `Cat.DirectedSpectra`
- **Homology, Geometry, & CAS Bridges**: `Cat.Additive`, `Cat.AbelianAdj`, `Cat.Homology`, `Algebra.CAS`, `Topos.Sheaf`, `Algebra.Geometry`, `Cat.StableExt`, `Cat.SpectralSeq`

### 3.2 Mathematical library in `stdlib/en/`

The 116 library modules are grouped below. The 12 showcases live at the root.

#### Showcases (12)

`AdjunctionShowcase`, `CircleShowcase`, `ComputabilityShowcase`, `FunctorialShowcase`, `GroupoidifyJoinShowcase`, `HigherAlgebraShowcase`, `HomologyShowcase`, `ListShowcase`, `NonStrictHigherCategoryShowcase`, `SheafSchemeShowcase`, `SimplicialCubicalShowcase`, `UnivalentSipShowcase`

#### `AlgebraicGeometry` (23)

`AlgebraicDeRhamHKR`, `AlpogeNovelRHSpine`, `ConstructiveZetaSpine`, `DeligneSignOnlyWeilBound`, `EulerCanonicalSerre`, `FlatnessFppfDescent`, `GenuineLteValMultGaussGrowth`, `GrothendieckK0Chern`, `InfinitesimalJetsHasseValuations`, `LambdaRingsGRR`, `LefschetzWeilTrace`, `LineBundlesPicard`, `PositiveLandauVWin`, `ProjHilbertZeta`, `QCohDescent`, `QCohPseudofunctorAndFiberedDescent`, `ResultantsVandermondeMultiplicity`, `SernauRootLemma`, `SharpGenus1HasseCurveRH`, `StepanovMultiplicitySeesawRH`, `SyntheticTangentEtale`, `UniversalHasseStepanov`, `WittDeltaEtale`

#### `CategoryTheory` (9)

`AdjointMatePseudofunctors`, `ClovenFibrationsPseudoStraightening`, `CoendsKan`, `GrothendieckFibrationsDescent`, `IdempotentsWeightedEnds`, `Localization`, `MonoidalDay`, `NativeStrictAdjointMatesAndQCoh`, `YonedaFundamental`

#### `Combinatorics` (2)

`FiniteSetsCard`, `PermutationsSign`

#### `Computability` (11)

`CoherentSearch`, `Dominance`, `FiniteReturnTrace`, `HigherHalting`, `HigherPCA`, `HigherSmnNormalForm`, `LaxClockTransducers`, `MealyTransducers`, `ReadControlTape`, `SecondRecursion`, `UniversalMachine`

#### `GroupTheory` (2)

`CertifiedCGT`, `UnivalentGroupsActions`

#### `HigherAlgebra` (34)

`AlgebrasModules`, `AssociativeHigherAlgebraComparison`, `AssociativeSpines`, `BarHochschild`, `BarrBeck`, `BehrendSparsityAndColengthDvd`, `CauchyRealComplexEta`, `CenteredPrimeRemainderOneSided`, `CertifiedCotangent`, `ConnectedDeloopingActions`, `ConstructiveHeightsTwistedLattice`, `CotangentDeformation`, `DoldKanDerived`, `DualizabilityTrace`, `EquivariantCohomology`, `EtaleInvariance`, `ExactFunctors`, `FiniteFourierGaussAndGrowthWindows`, `GroupoidActions`, `HarderNarasimhanSlopes`, `LoopSpaceCyclicHomology`, `MonoidalActions`, `MonoidalComposition`, `MoritaAzumaya`, `PathGroupoidActions`, `PointedFinSetOperadCore`, `PrimeSumsDispersionWolsey`, `SixFunctorsRecollement`, `SmashProduct`, `SmithNormalFormQuotientSlopes`, `SymmetricMonoidalSpectra`, `TStructureHeart`, `Triangulated`, `WeilRepresentationSeesaw`

#### `HigherCategory` (27)

`AllNSegalAndComplicial`, `Bicategory`, `BicategoryCoherenceCore`, `BiclosedGrayAndComplicialBicat`, `CaTTGlobularWeakOmega`, `CaTTSemanticModelsAndPiOmega`, `ContextualSimplexAction`, `CransGrayTensorCubes`, `DirectedContexts`, `GrayCommaAndSlices`, `GrayDiagonalAndDiamondUnification`, `HomdSliceLiftAndTetrahedralAction`, `HomdSlicesAndSkewSharpness`, `LaxFunctor`, `MonadLaxBridge`, `NativeCommaAndChevalleyAdjunctions`, `NativeConcreteCategoriesAndAlgebraicSIP`, `NativeInfinityOneCategoriesAndSIP`, `NativeWeakPathAndSpanPseudoCat`, `SegalSpaces`, `SimplicialLaxNerve`, `SkewCategory`, `SpanBicategory`, `SyntheticDisplayedAndChevalleyFibrations`, `UnivalentAndDisplayedBicategories`, `WeakActionCorrespondence`, `WeakTransformationsAndCaTTComparison`

#### `Realizability` (8)

`BooleanUnivalence`, `ChurchThesisExtraction`, `ClassifierObstruction`, `DirectedTuringCats`, `EffectiveAnalysisAlgebra`, `EffectiveTopos`, `HigherAssemblies`, `InternalDominances`

---

## 4. CLI (`endash`) & MCP Server (`endash-mcp`)

### 4.1 CLI Subcommands
```text
endash check <file.en | Module.Id> [--include <dir>] [--strict-axioms] [--json]
endash goals <file.en> <line>:<col> [--include <dir>] [--json]
endash axioms <file.en | Module.Id> [declName] [--include <dir>] [--json]
endash eval <file.en | Module.Id> "<expr>" [--include <dir>] [--json]
endash cas p1 <twist> [--field Q|F2] [--json]
endash cas snf "<json-2d-array>" [--ring Z|Q|F2] [--json]
endash tags [filter] [--module <file.en|Module.Id>] [--namespace <ns>] [--json]
endash pkg build [srcDir] [--out <ensnapDir>] [--include <dir>] [--strict-axioms] [--json]
endash book check [booksDir] [--include <dir>] [--json]
endash book build [booksDir] [--out <outDir>] [--include <dir>] [--json]
endash book query "<search>" [booksDir] [--json]
endash compare-challenge <challenge.en> <solution.en> [--include <dir>] [--json]
endash stdlib [--json]
```

#### Deep module checks

From the repository root, use `npm run book:check` to check the four
volumes and `npm run book:build` to rebuild them. These commands and
`npm run check:module -- MODULE --strict-axioms` use a 4 MiB V8 stack.
They require native stack headroom. On a shell with an 8 MiB or larger
process stack, these equivalent commands also work with the original
v0.1.6 files.

```bash
node --stack-size=4096 prebuilt/endash-cli.cjs check HigherCategory.CaTTGlobularWeakOmega --strict-axioms
node --stack-size=4096 prebuilt/endash-cli.cjs book check books
```

For a project with the two npm packages installed, run
`node --stack-size=4096 node_modules/@hotdocx/endash-kernel/bin/endash-cli.cjs check HigherCategory.CaTTGlobularWeakOmega --strict-axioms`.
If the book diagnostic says a module is missing, check it directly to
distinguish an unresolved import from a stack or elaboration failure.
The stack option changes runtime capacity only. All evidence and axiom
checks still apply.

### 4.2 STDIO MCP Server Tools (`endash-mcp --workspace <dir>`)
Configure in Claude Desktop / Cursor / Codex / Antigravity MCP settings:
```json
{
  "mcpServers": {
    "endash": {
      "command": "npx",
      "args": ["-y", "--package=@hotdocx/endash-kernel", "endash-mcp", "--workspace", "."]
    }
  }
}
```
Exposed MCP tools:
1. `endash_check_module` (`{ source?, filePath?, moduleName?, requireAxiomFree? }`)
2. `endash_goals_at` (`{ source?, filePath?, line, column }`)
3. `endash_run_tactic_probe` (`{ imports?, preamble?, theoremSignature, tactics }`)
4. `endash_cas_certify` (`{ mode: "p1_cohomology" | "snf", twist?, matrix?, ring? }`)
5. `endash_list_stdlib` (`{}`)
6. `endash_query_tags` (`{ filter?, namespace?, filePath? }`)
7. `endash_verify_challenge` (`{ challengeSource?, challengePath?, solutionSource?, solutionPath? }`)
8. `endash_query_book` (`{ query, volumeSlug?, limit? }`)

---

## 5. Programmatic JS / TS SDK (`@hotdocx/endash-kernel` & `@hotdocx/endash-stdlib`)

- **Browser / Web-Worker / Node Pure-Memory Entry (`@hotdocx/endash-kernel`)**:
  - `createVerifier(stdlibSnapshotJson, options?)` — Zero-trust challenge/proof verifier (`{ enEnsnapBundle?: string }` enables importing all 76 `.en` library modules).
  - `inspectModuleSource(source, moduleName?, loader?)`, `inspectGoalsAt(source, line, col, options?)`, `runTacticProbe(options)`.
  - `ModuleLoader`, `MemoryModuleProvider`, `VerifiedStdlibBundleCache`, `VerifiedEnEnsnapBundleCache`, `parseEnModule`.
- **Node Filesystem & Build Entry (`@hotdocx/endash-kernel/node`)**:
  - `NodeFsModuleProvider`, `buildEnPackage`, `buildEnLibraryEnsnapBundle`, `checkBookSeries`, `buildBookSeriesSite`, `queryBookSeries`, `runEndashCli`, `EndashMcpServer`, `startStdioMcpServer`.
- **TypeScript Native Library Types (`@hotdocx/endash-kernel/sdk-types`)**:
  - Full AST, `Duality`, `GlobalEnv`, `ElabEnv`, builder, and CAS type definitions backing `stdlib/ts/*.ts`.
