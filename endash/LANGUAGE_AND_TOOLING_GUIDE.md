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

### 1.5 Working over a changing prefix

The examples in this section use the intrinsic Hom revision. Import
`HigherCategory.DirectedAction` for the named operations and their
computations. In a directed context the relevant index is the movement
of the entire prefix.

```en
import HigherCategory.DirectedAction
namespace PrefixExample

def extended (K : StrictCat 0) (D : Functor K (CatCart 0)) :=
  Sigma (x : K; u : D.map0 x)

def keep (K : StrictCat 0) (D : Functor K (CatCart 0))
    (E : Functor (extended K D) (CatCart 0)) :=
  fun^f (x : K; u : D.map0 x; v : E.map0 (x,u)) :
    extended K D => (x,u)

def partial (K : StrictCat 0) (D : Functor K (CatCart 0))
    (x : Obj K) (u : Obj (D.map0 x)) (y : Obj K) :=
  fun^f (v : D.map0 y) : FunCatCart (Op (Hom K x y)) (CatCart 0) =>
    Hom D x u y v

end PrefixExample
#movement PrefixExample.keep
```

In `partial` the result still maps v, then the base arrow. A 2-cell
p′ ⇒ p acts from the value at p to the value at p′. A new target
movement q ∶ y → z acts forward, with both indices transported.
Use `Hom D p u v` when p already has a declared Hom type. The explicit
form `Hom D x u y v p` also works when the movement is a pair.
In a binder the result denotes its objects. At an identity it computes
to ordinary fibre Hom. A negative family over Op K uses `HomContra`.
Its last slot is positive. `opFun f` reverses the first dimension of
a functor. `coAt2Fun f` reverses only the second.

| Expression | Result |
| --- | --- |
| `ArrowCtx K`, `srcCtx K`, `dstCtx K` | Context of arrows in K, with its two substitutions |
| `edgeCtx K` | Generic transformation from source to target |
| `onEdges f` | Substitution on arrow contexts |
| `edgeAction E` | Transport before an edge is chosen |
| `edgeAction F` | Whole comparison of a forward displayed map or higher lax transfor |
| `modifCylinder m x y` | Compatibility of a modification over the whole Hom from x to y |
| `sectionCtx E` | Category of directed sections |
| `totalAction F` | Map of total categories |

A fixed target gives a functor out of the total. A target over the
preceding prefix gives a displayed map. A target depending on the
single binder gives a section. Over a general directed base the
action must come from the term or be supplied.

In a directed sum, `Sigma (x : K; u : D.map0 x)` infers the
orientation from D. Use `Sigma+` or `Sigma-` to require a sign.
Each later entry sees the whole preceding tuple. The ordinary
type `Sigma (x : X), A x` retains its comma. To group a dependent
prefix before an independent ordered stage use a single directed
sum as a binder type. Its projections, such as `w.fst`, act
functorially. See `HigherCategory.DirectedSums`. The `#movement`
command shows the parameter paths and relative directed stages.
In particular a Hom used as a type may display an object projection.

#### Deriving a movement from the body

Use `fun^m` to write the expression at a point and obtain its action.
Give the binders in dependency order. Each one introduces three
arguments in the result, its source, its target and the change between
them. In this example the change of u must lie over p.

```lean
import HigherCategory.ContextualMovement

def movePoint (K : StrictCat 0) (D : Functor K (CatCart 0)) :=
  fun^m (x : K; u : D.map0 x) : D.map0 x => u

theorem readPoint (K : StrictCat 0) (D : Functor K (CatCart 0))
    (x y : Obj K) (p : Hom K x y)
    (u : Obj (D.map0 x)) (v : Obj (D.map0 y)) (a : Hom D p u v) :
  movePoint K D x y p u v a = a := rfl

#movement movePoint
```

A further dependent coordinate moves over (p,a). The implementation
builds that pair when checking the next coordinate. For a negative
family the corresponding input has type `HomContra D p u v`. See
`Contextual.nextCell` and `Contextual.opposite`. To fix x, put it
among the ordinary arguments of the definition. Then the only
movement binder is `u : D.map0 x`. The theorem `Contextual.vertical`
recovers this restriction by setting p to an identity.

A comma gives independent Cartesian inputs. Separate dependent
extensions with semicolons. Independent Gray stages require their
own ordered action. In particular `Contextual.mixed` varies a source
in its opposite fibre, a target in its fibre and an index in the
opposite Hom. `Contextual.mixedCell` computes the result.
`Contextual.otherOrder` uses the supplied naturality path.

For an existing map F, `onMovement F x y p` gives the image of p.
On a directed transformation it reads the comparison there, on a
Cartesian transformation it reads the naturality path, and on a
modification it evaluates the cylinder. An ordinary function acts on
paths, with its graph used for a dependent result. Choose `Path X`
as the binder category for an ordinary parameter of type X. An
assignment `Obj K → Obj L` alone gives no action on a directed arrow
of K. The forms elaborate to existing checked Core terms.

#### Observing a transformation before choosing an arrow

Import `HigherCategory.TransforAction`. For strict functors F and G
and a lax transformation a between them, `Transfor.postAll A B F G x`
takes the whole transformation category as its source. Its action
on a modification is `Transfor.onModification`. The fixed-target
construction `Transfor.preAll A B F G z` produces Cartesian comparisons.
Both residual functors agree on the entire Hom from x to z.

```en
import HigherCategory.TransforAction
theorem component (A B : StrictCat 0) (F G : Functor A B)
    (a : Hom (FunCatLax A B) F G) (x : Obj A) :
  (Transfor.residual A B F G a x x).map0 (idCat A x) = a.atObj x := rfl
```

For arrows f followed by g, `Transfor.cell A B F G a x y z f g`
is the post comparison. Using an identity for f recovers the
naturality cell at g. Using an identity for a gives the strict
compositor. See `HigherCategory.TransforLaws` for these two calculations
and `HigherCategory.TransforExamples` for a noninvertible input.
The displayed version and change of parameter are in
`HigherCategory.TransforHomd`.

### 1.6 Keeping the entire dependent Hom

Import `HigherCategory.DependentHom`. For D and E on K, let F be
a lax transformation D ⇒ E. Choose x in K, u in E[x], y in K, v in
D[y] and p ∶ x → y. Each line below is a term in the language.
The arguments K, D and E are inferred from F.

| Expression | What is still available |
| --- | --- |
| `Homd.root F` | A Cartesian transformation on K |
| `Homd.atX F x` | A functor out of the opposite source fibre |
| `Homd.row F x u` | A section with a comparison along every target movement |
| `Homd.atY F x u y` | A functor on D[y] into the Cartesian category of index functors |
| `Homd.atV F x u y v` | A functor on the opposite of Hom K x y |
| `Homd.atP F x u y v p` | The category Hom in E[y] from E[p]u to F[y]v |

```lean
import HigherCategory.DependentHom

def beforeBoth {K : StrictCat 0} {D E : Functor K (CatCart 0)}
    (F : Hom (FunCatLax K (CatCart 0)) D E)
    (x : Obj K) (u : Obj (E.map0 x)) (y z : Obj K) (q : Hom K y z) :=
  Homd.along F x u y z q

theorem identityCase {K : StrictCat 0} (E : Functor K (CatCart 0))
    (x : Obj K) (u : Obj (E.map0 x)) (y : Obj K) (v : Obj (E.map0 y)) :
  Homd.atV (Homd.identity E) x u y v = Hom E x u y v := rfl
```

For `c := beforeBoth F x u y z q`, take `(c.atObj v).atObj p`.
The resulting functor transports along E[q] and composes with the
actual laxity witness of F at q and v. `Homd.recovered` evaluates
it at identities. `Homd.advance` keeps q variable. For a generic
section s, `Homd.compare D x s y z q` builds the comparison directly
from s. The raw Cartesian square before reversing the index is
`homdComparison D x s y z q`.

The primitive identity root is `homdRoot E`. The displayed root is
a checked definition. `HigherCategory.DependentHomLaws` compares
these operations with the represented construction in
`HigherCategory.InternalHomd` and tests a directed walking arrow
and a nontrivial loop.

If D and E are on Op K and F is oplax, start at the other end with
`Homd.contraRoot F`. `Homd.contraStart F y` and `Homd.contraRow F y v`
lead to `Homd.contraEnd F y v x`. `Homd.contra F x u y v` has
domain Hom K x y. `Homd.contraAlong F y v x w r` exposes its
comparison at r ∶ w → x. The implementation uses `totalOpFibres`
to reverse the fibres and shift the base above dimension one.
These definitions have a universe parameter, for example
`Homd.along.{1}`. The number selects the category universe and
does not bound the number of further Homs.

### 1.7 Choosing what moves

The ordinary arguments K, D and E of `keep` are internal parameters.
A fixed application keeps them in place. To move them all, take the
dependent sum of the inputs as a type Θ. A path ρ of Θ includes the
necessary transports for D and E. The directed arguments x, u and v
have a movement ((p,α),β) in the target instance after that transport.
The ordinary parameters and directed variables play different roles
in the same judgment.

For an ordinary function `f`, `edgeAction f` and `onEdges f` use the
Path lift. When the codomain depends on the argument they use the
graph x ↦ (x,f x). Write `pathGraph f` to request the graph even when
the codomain is constant. A Path section may use an ordinary term.
The checker constructs its comparison by path induction. A family
of functors between changing fibres also has such a comparison.

```en
import HigherCategory.ParameterAction
namespace ParameterExamples

def liftSection (X : Type) (A : X -> Type) (t : forall (x : X), A x) :=
  fun^f (x : Path X) : Path (A x) => t x

def family (X : Type 1) (K L : X -> StrictCat 0)
    (F : forall (x : X), Functor (K x) (L x)) :=
  fun^f (x : Path X; u : K x) : L x => (F x).map0 u

end ParameterExamples
#movement ParameterExamples.family
#print axioms ParameterAction.wholeRestriction
```

In the second definition F x supplies the action in the directed
fibre. A function on objects alone would leave this information
missing. For the weak presentation use `weakPathMap` and the
explicit pseudofunctors `weakPathToStrict` and `strictPathToWeak`.
Their compositors account for rebracketing.

Follow these implementations in order.

1. `HigherCategory.MovingProjection` computes on (ρ,((p,α),β)).
   At ρ ≡ refl the projection preserves (p,α). The same file shows
   pullback along a general functor of bases. That requires two lifts.
2. `HigherCategory.MovingFlags` moves an n-vertex flag between two
   instances. The path ρ does not add a vertex. Restriction to
   reflexivity leaves the top cell available.
3. `HigherCategory.MovingHom` carries (K,D,E,F) through the represented
   ladder. `roots` keeps the root, `wholeSource` keeps the action on u,
   `beforeVF` keeps the action on v and p, and `whole` keeps the forward
   comparison over a changing q. `laxity` and `retainsHigher` observe
   F's original witness and higher movement of the generating arrow.
   If inferring a transported opposite fails, declare the two legs
   explicitly as in `sourceOver`. Keep the type of a compound Hom
   factored as in `Lifted`.
4. `HigherCategory.FreeCompletion` distinguishes free inversion
   `Groupoidify.Carrier C` from its explicit 1-type reflection
   `Groupoidify.trunc1 C`. The latter takes `Trunc 2` of the former.

---

### 1.8 From a movement to a simplex

Import `HigherCategory.HomLadder` to use ordinary Hom on the two
contexts. For the positive case the base category is K, the families
are D and E, and the displayed map F goes from D to E.

| Expression at level 0 | Result |
| --- | --- |
| `MovementHom.positive.{0} K D E F` | Functor on the opposite source context into functors on the target context |
| `Ladder.row.{0} K D E F x` | Its restriction to the source fibre, still acting on u |
| `Ladder.endpoint.{0} K D E F x u y` | Functor on the target fibre with values in categories of pairs (p,a) |
| `Ladder.displayed.{0} K D E F x u y` | The same variables, retaining a family over the index as the value at v |
| `Ladder.fibre.{0} K D E F x u y v` | Functor from the opposite Hom of K at x,y |
| `Ladder.insert.{0} K D E F x u y v p` | Inclusion of the chosen fibre, acting on all its higher cells |

An arrow between (p,a) and (q,b) includes a change β from p to q.
Its second entry goes from a to the transport of b along β.
`Ladder.over` builds this pair. `Ladder.recover` reads an arbitrary
pair back. For the other sign start at `MovementHom.negative`.
Use `Ladder.back`, `Ladder.origin` and `Ladder.fibreContra`. Now
transport a along β and compare the result to b. In both signs
`Ladder.remaining` or `Ladder.remainingContra` retains the entire
projection after further Hom restrictions.

A label with n vertices chooses its last vertex z and a label with
one fewer vertex in the incoming slice at z. Here are three starting
points for working with labels.

1. Import `HigherCategory.DirectedTriangle`. The image of the triangle
   with the identity on g f as its filling gives the compositor.
   `DirectedTriangle.strict` computes it for a strict functor.
   `DirectedTriangle.recovered` reads an arbitrary directed arrow
   from the crossing of an ordered square.
2. Import `HigherCategory.MarkedSimplicialAction`. The map acts on
   `Incoming.Label n A`. Use `MarkedAction.compose` and
   `MarkedAction.faces` before specializing n. The extension laws at
   the canonical triangle and empty composite are part of this
   profile. An ordinary non-normal map need not preserve a repeated
   vertex by reflexivity.
3. Import `HigherCategory.IntervalReconstruction`. The two interval
   transposes use lax and Gray oplax mapping categories. In
   `Return.labelsAlong` the number of vertices and the number of
   interval directions are independent. `Return.cellsAlong` instead
   keeps an arbitrary number of pairs of parallel endpoints and a
   cell at the final one.

### 1.9 Joint, ordered and path-natural action

Use `FunCatCart A B` for joint evaluation. Use `FunCatNatural A B`
when the coherence is a specified path, as in `cartTransfMk`.
`CatNatural` has ordinary composition of functors and invertible
interchange. A variable path does not license a simultaneous
Cartesian application. Use the comparison in
`HigherCategory.NaturalAction` or keep a parameter fixed.

In `HigherCategory.MixedAction` the two changes of edges in a triangle
have different directions. `MixedAction.actual` retains the loop
at the unit face. `MixedAction.normalize` takes its own equation.
`Comparison.ofStrict` in `HigherCategory.MixedComparison` supplies a
compatible mixed transformation when the map is strict.

For an equivalence e on a directed cell, use `lfMapEquiv F x y e`
for the local action of a pseudo map. Use
`cwhiskerPreEquiv C x y z f e` or `cwhiskerPostEquiv C x y z g e`
for a fixed leg in a pseudo category. These operations retain the
inverse and its two higher witnesses. `PseudoAction.atHeight` in
`HigherCategory.PseudoAction` selects a residual map on a whole input
label and follows an independently chosen word of units and counits.

### Equivalence and inverse data

`Equiv A B` and `A ≃ B` pair a map with contractible fibres.
`InverseData A B` and `A ≃ᵢ B` carry a selected inverse and both
homotopies. Import `Init.Prelude` for the explicit conversions.

```en
import Init.Prelude
def promote (A B : Type) (d : InverseData A B) : A ≃ B :=
  Equiv.ofInverseData A B d
theorem compute (A B : Type) (d : A ≃ᵢ B) (a : A) :
    coe (ua (promote A B d)) a = d.fst a := rfl
```

Use `uaInverse` on chosen data and `ua` on fibre equivalences.
A `calc` chain may combine equality with either relation.
Convert explicitly before switching between the two relations.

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
- `cas_matrix_eq`, `cas_basis_change` and `cas_homology` check matrix identities, the five change-of-basis equations and linear lift equations respectively.
- `cas_cech_p1` checks a change of basis for a finite Laurent block. The comparison with the full Čech complex is a separate obligation.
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

The 315 library modules are grouped below. The 12 showcases live at the root.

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

#### `HigherAlgebra` (37)

`AlgebrasModules`, `AssociativeHigherAlgebraComparison`, `AssociativeSpines`, `BarHochschild`, `BarrBeck`, `BehrendSparsityAndColengthDvd`, `CauchyRealComplexEta`, `CenteredPrimeRemainderOneSided`, `CertifiedCotangent`, `ConnectedDeloopingActions`, `ConstructiveHeightsTwistedLattice`, `CotangentDeformation`, `DirectedEndomorphismAction`, `DoldKanDerived`, `DualizabilityTrace`, `EquivariantCohomology`, `EtaleInvariance`, `ExactFunctors`, `FiniteFourierGaussAndGrowthWindows`, `GroupoidActions`, `HarderNarasimhanSlopes`, `LoopSpaceCyclicHomology`, `MonoidalActions`, `MonoidalComposition`, `MoritaAzumaya`, `PathGroupoidActions`, `PointedFinSetOperadCore`, `PrimeSumsDispersionWolsey`, `SixFunctorsRecollement`, `SmashProduct`, `SmithNormalFormQuotientSlopes`, `SymmetricMonoidalSpectra`, `TStructureHeart`, `TensorMovement`, `Triangulated`, `UntruncatedWordAction`, `WeilRepresentationSeesaw`

#### `HigherCategory` (223)

`Across`, `AdditiveClocks`, `AllNSegalAndComplicial`, `Ambient`, `BasedMovement`, `Bicategory`, `BicategoryCoherenceCore`, `BiclosedGrayAndComplicialBicat`, `BinaryWitness`, `BooleanClosure`, `Bracketing`, `CaTTGlobularWeakOmega`, `CaTTSemanticModelsAndPiOmega`, `CategoricalLayer`, `CategoryOne`, `CellContext`, `ChangeOfPoint`, `ChangeOfSource`, `ChangeOfTarget`, `ChangeProgram`, `Chosen`, `ChosenReverse`, `ComparisonInverse`, `ComparisonPaste`, `ComparisonPrism`, `ComparisonsAt`, `ContextualMovement`, `ContextualSimplexAction`, `CransGrayTensorCubes`, `CurriedLayer`, `DependentHom`, `DependentHomLaws`, `DirectedAction`, `DirectedChoice`, `DirectedContexts`, `DirectedMonads`, `DirectedSums`, `DirectedTriangle`, `DirectedWitness`, `DisplayedImage`, `DisplayedModels`, `DisplayedProgram`, `DisplayedWitness`, `Divider`, `Doubling`, `Enriched`, `EnrichedMaps`, `EquivalenceAction`, `EquivalenceOperations`, `Filling`, `FreeCompletion`, `GrayAction`, `GrayCommaAndSlices`, `GrayDiagonalAndDiamondUnification`, `GrayLocalAction`, `GraySlice`, `HomLadder`, `HomdCoefficient`, `HomdSliceLiftAndTetrahedralAction`, `HomdSlicesAndSkewSharpness`, `IdentityComposition`, `ImageComposition`, `IncomingData`, `IncomingEdges`, `IncomingExtension`, `IncomingImages`, `IncomingNormal`, `IncomingSimplices`, `IncomingTree`, `IndexedPrisms`, `Interchange`, `InternalHomd`, `InternalHomdAction`, `IntervalReconstruction`, `IntervalTranspose`, `IntrinsicCells`, `IntrinsicHom`, `IsoCell`, `IsomorphismWitness`, `Iteration`, `Joint`, `JointRepresentation`, `LabelAction`, `LabelMovement`, `LabelTransport`, `Later`, `LaxFunctor`, `LiftChoice`, `LocalAction`, `LocalEquivalence`, `LocalExamples`, `LocalHoms`, `LocalLayer`, `LocalMaps`, `LocalOperations`, `LocalSkew`, `LowerComparison`, `LowerExamples`, `LowerModels`, `MarkedFilling`, `MarkedSimplicialAction`, `MarkedSite`, `MixedAction`, `MixedComparison`, `MonadLaxBridge`, `MovementGeometry`, `MovementHom`, `MovingFlags`, `MovingHom`, `MovingLocalAction`, `MovingProjection`, `NativeCommaAndChevalleyAdjunctions`, `NativeConcreteCategoriesAndAlgebraicSIP`, `NativeInfinityOneCategoriesAndSIP`, `NativeWeakPathAndSpanPseudoCat`, `NaturalAction`, `NaturalDiagram`, `NormalSkew`, `NormalTriangle`, `OrderedActions`, `OrderedAxes`, `OrderedColumns`, `OrderedCrossings`, `OrderedDiagonal`, `OrderedFibre`, `OrderedIntervals`, `OrderedModels`, `OrderedProjection`, `Oriented`, `OrientedColumn`, `OutgoingData`, `OutgoingExtension`, `OutgoingImages`, `OutgoingTree`, `ParameterAction`, `ParameterPaths`, `ParameterProjections`, `ParameterSections`, `PathActions`, `PathAssociahedron`, `PathColumns`, `PathExtension`, `PathIdentity`, `PathImage`, `PathInclusion`, `PathInstances`, `PathInterpreter`, `PathLift`, `PathPasting`, `PathPresentation`, `PathSliceChange`, `PathSliceImage`, `PathSliceWitness`, `PathSteps`, `PathUnivalence`, `PathWitness`, `PointIso`, `PointwisePaths`, `PostAction`, `Prescribed`, `PseudoAction`, `PseudoOperations`, `PseudoPaste`, `ReflectIso`, `RelativeAction`, `RepeatedMovement`, `RepresentableExtension`, `RepresentedAction`, `RetainImage`, `RightFactor`, `SegalSpaces`, `SignedAction`, `SignedChange`, `SignedRestriction`, `SignedTelescope`, `SimplicialAction`, `SimplicialLaxNerve`, `SimplicialPrisms`, `SimplicialRestriction`, `SkewCategory`, `SkewMap`, `SliceMaps`, `SpanBicategory`, `SquareCoherence`, `SquareModels`, `StableColumns`, `StrictImage`, `StrictPresentation`, `StrictSlice`, `StrictTransfer`, `SyntheticDisplayedAndChevalleyFibrations`, `TerminalAction`, `Transfer`, `TransferAction`, `TransferIso`, `TransforAction`, `TransforExamples`, `TransforHeight`, `TransforHomd`, `TransforLaws`, `TriangleAction`, `TriangleChange`, `TriangleInput`, `TwoActions`, `UnitAction`, `UnivalentAndDisplayedBicategories`, `WeakActionCorrespondence`, `WeakExamples`, `WeakSimplices`, `WeakSquares`, `WeakTransformationsAndCaTTComparison`, `WitnessAction`, `WitnessChoices`, `WitnessComposite`, `WitnessConstruction`, `WitnessDistinction`, `WitnessImage`, `WitnessMaps`, `WitnessPath`, `WitnessProjection`, `WitnessRestriction`, `WitnessReverse`, `WitnessTerms`

#### `Realizability` (8)

`BooleanUnivalence`, `ChurchThesisExtraction`, `ClassifierObstruction`, `DirectedTuringCats`, `EffectiveAnalysisAlgebra`, `EffectiveTopos`, `HigherAssemblies`, `InternalDominances`

## 4. CLI (`endash`) & MCP Server (`endash-mcp`)

### 4.1 CLI Subcommands
```text
endash check <file.en | Module.Id> [--include <dir>] [--strict-axioms | --allow-axioms] [--json]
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

Verification rejects open goals, placeholders and declared assumptions
by default. For exploratory checking with declared assumptions, use
`check --allow-axioms`. The output separates local and imported axioms.
Package builds require completed proofs. The browser distinguishes editing,
incomplete proofs, assumptions, rejection and verification. Cursor
inspection can display unfinished goals without certifying a result.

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
  - `createVerifier(stdlibSnapshotJson, options?)` — Zero-trust challenge/proof verifier (`{ enEnsnapBundle?: string }` enables importing all 315 `.en` library modules).
  - `inspectModuleSource(source, moduleName?, loader?)`, `inspectGoalsAt(source, line, col, options?)`, `runTacticProbe(options)`.
  - `ModuleLoader`, `MemoryModuleProvider`, `VerifiedStdlibBundleCache`, `VerifiedEnEnsnapBundleCache`, `parseEnModule`.
- **Node Filesystem & Build Entry (`@hotdocx/endash-kernel/node`)**:
  - `NodeFsModuleProvider`, `buildEnPackage`, `buildEnLibraryEnsnapBundle`, `checkBookSeries`, `buildBookSeriesSite`, `queryBookSeries`, `runEndashCli`, `EndashMcpServer`, `startStdioMcpServer`.
- **TypeScript Native Library Types (`@hotdocx/endash-kernel/sdk-types`)**:
  - Full AST, `Duality`, `GlobalEnv`, `ElabEnv`, builder, and CAS type definitions backing `stdlib/ts/*.ts`.
