# `endash` — `.en` Language, Tactic, CLI, MCP, & SDK Reference Guide

> **Endash 0.5.0.** Computational paths, direct J and directed terms
> now share one kernel. The [release scope](./README.md) lists the
> coverage. This reference retains older examples under migration.
> Use WPath and WSpaces for the new judgment. Recheck older examples
> from source before relying on their results.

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

#### Working with weak and lax endpoints

A weak category supplies directed composition together with chosen reversible
unit and association constraints. A weak map has reversible unit and pair
comparisons. A lax map has them in the forward direction. The direction of a
transformation is a separate choice. Here is a complete file.

```en
import HigherCategory.NativeAction
import HigherCategory.FillingAction
import HigherCategory.MovingSite

namespace DirectedExample

-- The local operation can be passed on as a whole map.
def local (A B : WeakCat 0) (F : WObj (LaxMap A B)) (x y : WObj A) :=
  LaxMap.local A B F x y

theorem sameSquare (A B : WeakCat 0) (F G : WObj (LaxMap A B))
    (t : WObj (WHom (LaxMap A B) F G))
    (x y : WObj A) (f : WObj (WHom A x y)) :
  LaxMap.observe A B [F,G,t] [x,y,f] =
    LaxMap.observeTranspose A B [F,G,t] [x,y,f] := rfl

def compare (A B : WeakCat 0) (F G : WObj (LaxMap A B))
    (t u : WObj (WHom (LaxMap A B) F G))
    (m : WObj (WHom (WHom (LaxMap A B) F G) t u))
    (x y : WObj A) (f g : WObj (WHom A x y))
    (a : WObj (WHom (WHom A x y) f g)) :=
  LaxMap.agreement A B [F,G,t,u,m] [x,y,f,g,a]

-- The unit of the local map supplies the comparison at the identity.
def atIdentity (A B : WeakCat 0) (F : WObj (LaxMap A B))
    (x y z : WObj A) (f : WObj (WHom A x y)) (g : WObj (WHom A y z)) :=
  FillingAction.fromPair A B F x y z f g

-- Two independent lifts r and s of the same base edge p.
def surface (A : WeakCat 0) (E : NativeHomd.Family A)
    (x : WObj A) (u : Obj (NativeHomd.fibre A E x))
    (y : WObj A) (v : Obj (NativeHomd.fibre A E y))
    (p : WObj (WHom A x y))
    (r s : Obj (NativeHomd.dependent A E x u y v p)) : StrictCat 0 :=
  Hom (NativeHomd.dependent A E x u y v p) r s
end DirectedExample
```

In `surface`, `r` and `s` are dependent arrows above `p`. An object of
the returned category is a 2-cell from `r` to `s` over that fixed edge.
When the edge changes by `a : p → q`, use `MovingSite.face`. Its target
uses the pullback of the lift over `q`. A further change between two
such `a`'s gives `MovingSite.volume`. The two recursive constructions
`FibreTower.restrict` and `WeakTower.restrict` in the corresponding
`HigherCategory` modules continue through any supplied finite telescope.

The brackets in `compare` group the actual arguments. Supply two
endpoints per successive Hom followed by the cell. For instance
`[F,G,t,u,m]` chooses maps F,G and then transformations t,u and a
modification m. These groups elaborate to ordinary curried applications.
At a simultaneous change the output types can differ. Use `toJoint`
to change the boundary of the transposed result. The `agreement`
cell compares this image with the direct result.

| Expression | What it gives |
| --- | --- |
| `WeakCat 0`, `WView C` | A universe of weak categories and the explicit view of a strict category |
| `WObj A`, `WHom A x y` | Objects of A and the full category of arrows from x to y |
| `WId A x`, `WComp A x y z g f` | Identity and composition with f first |
| `WPreAll A x y z`, `WPostAll A x y z` | The two curried orders of composition. Their squares give the two directions of interchange |
| `WeakMap A B`, `LaxMap A B` | Mapping categories with ordinary lax transformations |
| `LaxMap.apply A B F x`, `LaxMap.local A B F x y` | Value and local action of an existing map |
| `LaxMap.promote A B F`, `LaxMap.include A B` | A strict map in the lax profile and the whole map from the strict mapping category |
| `WeakMap.forget A B` | Forget the extra choices of a weak map |
| `LaxMap.evaluation A B x`, `LaxMap.transpose A B` | Evaluate at x or keep x free in transposed evaluation |
| `LaxMap.left A B F G x y`, `LaxMap.right A B F G x y` | The two maps on transformations and arrows |
| `LaxMap.joint A B F G x y` | The whole comparison between those maps |
| `LaxMap.unit A B F x`, `LaxMap.pair A B F x y z f g` | The directed comparisons at an identity or composable pair |
| `LaxMap.site`, `LaxMap.transposeSite` | The two categories at the supplied groups of arguments |
| `LaxMap.toJoint`, `LaxMap.fromJoint` | Whole changes of boundary between these categories |
| `WRev A x y p` | Coherent inverse data indexed by p |
| `WReverse A x y p r` | The reverse specified by r |

Use `WeakMap` in place of `LaxMap` for a map with reversible comparisons.
The suffixes `Oplax`, `GrayOplax` and `LaxOplax` on either name select
the other ordered transformation profiles. They keep the same map
objects. An existing transformation cannot change its orientation this
way. For a weak map, `WeakMap.pairChoice` supplies the inverse data
for `WeakMap.pair`. The two children of an inverse are observed by
`WInvUnitChoice` and `WInvCounitChoice`.

In `LaxMap.thenWeak A B C F G`, F goes first and G has weak strength.
The suffix of `thenWeak` or `thenLax` gives the strength of the second map.
`LaxMap.precomposeLax A B C F` leaves the later lax map free.
`LaxMap.postcomposeWeak A B C G` leaves the earlier lax map free.
Acting on an entire transformation requires the return comparison
provided by the weak outer map.

Omitted universe levels default to zero. Use `WHom.{i}` for an ambient
at level i, `LaxMap.{i,j}` for maps between levels i and j, and
`LaxMap.thenWeak.{i,j,k}` for a composite. Supply all three levels even
when two coincide. See `HigherCategory.NativeAction`,
`HigherCategory.WeakFibreStep` and `HigherCategory.MixedRecovery` for
complete polymorphic examples.

#### Coherent evaluation

Let X have level i and Y level j. Fix u in X. We can evaluate
a diagram at u while leaving the whole diagram variable.
The following complete example keeps the two levels independent.

```en
namespace ReadingAction
def change.{i,j} (X : WeakCat i) (Y : WeakCat j) (u : WObj.{i} X) :
    WObj.{max i (j+1)} (WeakMap.{max i (j+1),j} (WCoherent.{i,j} X Y) Y) :=
  fun^w (F : WCoherent.{i,j} X Y) => WeakMap.apply.{i,j} X Y F u
def smallSource := change.{0,2}
def smallTarget := change.{2,0}
end ReadingAction
```

The result is a weak map. On a transformation its action reads
the component at u. We can apply Hom again to change that
transformation. Replacing a map with a function of its object
values loses the action that this derivation uses.

| To work with | Start from | What remains available |
| --- | --- | --- |
| The same weak maps with ordinary lax transformations | `WCoherentForget` | The projected cell with both projected endpoints |
| A coherent transformation s before choosing an arrow | `WLocalComparison A B F G s x y` | A comparison between whole maps on A(x,y) |
| A change of the constant value of a diagram | `WConstantDiagrams`, `HigherCategory.Weakening` | The action at each fixed object |
| A diagram and its leg together | `WPairIn` or `WPairOut` in `HigherCategory.SignedColumn` | A weak map into lax diagrams in the signed total |
| Recognition on an existing cell | `Yoneda.ActualNat` and `Yoneda.ResidualChecks` | The underlying cell with the tested property |
| Evaluation on a representable | `Yoneda.CoherentYoneda` | The categorical equivalence with its higher inverse witnesses |

The binder needs an action derivation. Applying a fixed weak map
to a changing input is one such derivation. A composition keeps
the order and grouping of its maps. Independent variables can
exchange when the intermediate action factors through a coherent
mapping category. This does not permit diagonal use of an arbitrary
ordered variable, or turn a lax map into a weak one.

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

### Transport under a function type

Import `Paths.Transport` and write `pathView I F` for an ordinary
family `F : I -> Type`, with `I : Type 1`. At i, j and a path p
the result is a pair. Its first field is a path from F i to F j.
The second field compares the ordinary image of p to that path.

```en
import Paths.Transport
def power (K : Type) := pathView Type (fun X => K -> X)

def use (K A B : Type) (e : A ≃ B) (f : K -> A) (k : K)
    (P : B -> Type) (u : P (e.fst (f k))) :
    P ((coe (power K A B (ua e)).fst f) k) := u

def ordinary (K A B : Type) (e : A ≃ B) (f : K -> A) (k : K)
    (P : B -> Type) (u : P (e.fst (f k))) :
    P ((coe (FamilyAction.ordinary Type (fun X => K -> X) A B (ua e)) f) k) :=
  Transport.recover Type (fun X => K -> X) (power K) A B (ua e) f (fun g => P (g k)) u
```

In `use` the index computes directly. In `ordinary` the original
index needs the comparison. A visible Π, Σ or equality selects
a library action. An opaque outer family keeps ordinary transport.
For a family with its own action use `Actions.path` and supply
`Actions.Spec`. For an argument of a moving function, pull back
along the reversed path. `Paths.DirectedProduct` uses a supplied
action on the signed total and keeps the original base arrow.

The universe operations accept explicit levels. For example
`Equiv.univalence.{i} A B` takes A and B in `Type i`, and the
forward coercion is `coe.{i} (ua.{i} e) a`. Use
`Eq.symm.{i+1}` to reverse that universe path. The family of six
declarations includes `Equiv.ofInverseData.{i}` at the next
level to accommodate equivalences whose domain is a universe path
type. `Paths.UniverseLevels` and `Paths.Loops` give checked examples.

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

The 554 library modules are grouped below. The 12 showcases live at the root.

#### Showcases (12)

`AdjunctionShowcase`, `CircleShowcase`, `ComputabilityShowcase`, `FunctorialShowcase`, `GroupoidifyJoinShowcase`, `HigherAlgebraShowcase`, `HomologyShowcase`, `ListShowcase`, `NonStrictHigherCategoryShowcase`, `SheafSchemeShowcase`, `SimplicialCubicalShowcase`, `UnivalentSipShowcase`

#### `AlgebraicGeometry` (23)

`AlgebraicDeRhamHKR`, `AlpogeNovelRHSpine`, `ConstructiveZetaSpine`, `DeligneSignOnlyWeilBound`, `EulerCanonicalSerre`, `FlatnessFppfDescent`, `GenuineLteValMultGaussGrowth`, `GrothendieckK0Chern`, `InfinitesimalJetsHasseValuations`, `LambdaRingsGRR`, `LefschetzWeilTrace`, `LineBundlesPicard`, `PositiveLandauVWin`, `ProjHilbertZeta`, `QCohDescent`, `QCohPseudofunctorAndFiberedDescent`, `ResultantsVandermondeMultiplicity`, `SernauRootLemma`, `SharpGenus1HasseCurveRH`, `StepanovMultiplicitySeesawRH`, `SyntheticTangentEtale`, `UniversalHasseStepanov`, `WittDeltaEtale`

#### `Cat` (2)

`WalkingArrow`, `WalkingEnd`

#### `CategoryTheory` (10)

`AdjointMatePseudofunctors`, `ClovenFibrationsPseudoStraightening`, `CoendsKan`, `GrothendieckFibrationsDescent`, `IdempotentsWeightedEnds`, `Localization`, `MonoidalDay`, `NativeStrictAdjointMatesAndQCoh`, `RepresentingObject`, `YonedaFundamental`

#### `Combinatorics` (2)

`FiniteSetsCard`, `PermutationsSign`

#### `Computability` (12)

`Clock`, `CoherentSearch`, `Dominance`, `FiniteReturnTrace`, `HigherHalting`, `HigherPCA`, `HigherSmnNormalForm`, `LaxClockTransducers`, `MealyTransducers`, `ReadControlTape`, `SecondRecursion`, `UniversalMachine`

#### `Foundations` (9)

`CircleFamily`, `Closure`, `Comparison`, `Family`, `Projection`, `Spaces`, `Sum`, `Tower`, `Winding`

#### `GroupTheory` (2)

`CertifiedCGT`, `UnivalentGroupsActions`

#### `HigherAlgebra` (37)

`AlgebrasModules`, `AssociativeHigherAlgebraComparison`, `AssociativeSpines`, `BarHochschild`, `BarrBeck`, `BehrendSparsityAndColengthDvd`, `CauchyRealComplexEta`, `CenteredPrimeRemainderOneSided`, `CertifiedCotangent`, `ConnectedDeloopingActions`, `ConstructiveHeightsTwistedLattice`, `CotangentDeformation`, `DirectedEndomorphismAction`, `DoldKanDerived`, `DualizabilityTrace`, `EquivariantCohomology`, `EtaleInvariance`, `ExactFunctors`, `FiniteFourierGaussAndGrowthWindows`, `GroupoidActions`, `HarderNarasimhanSlopes`, `LoopSpaceCyclicHomology`, `MonoidalActions`, `MonoidalComposition`, `MoritaAzumaya`, `PathGroupoidActions`, `PointedFinSetOperadCore`, `PrimeSumsDispersionWolsey`, `SixFunctorsRecollement`, `SmashProduct`, `SmithNormalFormQuotientSlopes`, `SymmetricMonoidalSpectra`, `TStructureHeart`, `TensorMovement`, `Triangulated`, `UntruncatedWordAction`, `WeilRepresentationSeesaw`

#### `HigherCategory` (262)

`Across`, `AdditiveClocks`, `AllNSegalAndComplicial`, `Ambient`, `BasedComparison`, `BasedMovement`, `Bicategory`, `BicategoryCoherenceCore`, `BiclosedGrayAndComplicialBicat`, `BinaryWitness`, `BooleanClosure`, `Bracketing`, `CaTTGlobularWeakOmega`, `CaTTSemanticModelsAndPiOmega`, `CategoricalLayer`, `CategoryOne`, `CellContext`, `ChangeOfPoint`, `ChangeOfSource`, `ChangeOfTarget`, `ChangeProgram`, `Chosen`, `ChosenReverse`, `ComparisonInverse`, `ComparisonPaste`, `ComparisonPrism`, `ComparisonsAt`, `ContextualMovement`, `ContextualSimplexAction`, `CransGrayTensorCubes`, `CurriedInterchange`, `CurriedLayer`, `CurriedMaps`, `DependentHom`, `DependentHomLaws`, `DirectedAction`, `DirectedChoice`, `DirectedContexts`, `DirectedMonads`, `DirectedRecovery`, `DirectedSums`, `DirectedTriangle`, `DirectedWitness`, `DisplayedImage`, `DisplayedModels`, `DisplayedProgram`, `DisplayedWitness`, `Divider`, `Doubling`, `Enriched`, `EnrichedMaps`, `EquivalenceAction`, `EquivalenceOperations`, `FamilyVariance`, `FibreBridge`, `FibreInteraction`, `FibreTower`, `FibreTowerAt`, `Filling`, `FillingAction`, `FreeCompletion`, `GrayAction`, `GrayCommaAndSlices`, `GrayDiagonalAndDiamondUnification`, `GrayLocalAction`, `GraySlice`, `HomLadder`, `HomdCoefficient`, `HomdSliceLiftAndTetrahedralAction`, `HomdSlicesAndSkewSharpness`, `IdentityComposition`, `ImageComposition`, `IncomingData`, `IncomingEdges`, `IncomingExtension`, `IncomingImages`, `IncomingNormal`, `IncomingSimplices`, `IncomingTree`, `IndexedPrisms`, `Interchange`, `InternalHomd`, `InternalHomdAction`, `IntervalReconstruction`, `IntervalTranspose`, `IntrinsicCells`, `IntrinsicHom`, `InverseClosure`, `InverseImage`, `InverseProduct`, `InverseTree`, `IsoCell`, `IsomorphismWitness`, `Iteration`, `Joint`, `JointRepresentation`, `LabelAction`, `LabelMovement`, `LabelTransport`, `Later`, `LaxFunctor`, `LiftChoice`, `LocalAction`, `LocalEquivalence`, `LocalExamples`, `LocalHoms`, `LocalLayer`, `LocalMaps`, `LocalOperations`, `LocalSkew`, `LoopProbe`, `LowerComparison`, `LowerExamples`, `LowerModels`, `MarkedFilling`, `MarkedSimplicialAction`, `MarkedSite`, `MixedAction`, `MixedComparison`, `MixedRecovery`, `MonadLaxBridge`, `MovementGeometry`, `MovementHom`, `MovingAction`, `MovingFlags`, `MovingHom`, `MovingLocalAction`, `MovingProjection`, `MovingSite`, `NativeAction`, `NativeCommaAndChevalleyAdjunctions`, `NativeConcreteCategoriesAndAlgebraicSIP`, `NativeContra`, `NativeHomd`, `NativeInfinityOneCategoriesAndSIP`, `NativeMarked`, `NativePasting`, `NativeSquare`, `NativeWeakPathAndSpanPseudoCat`, `NaturalAction`, `NaturalDiagram`, `NormalSkew`, `NormalTriangle`, `ObserveNative`, `OffDiagonalConventions`, `OrderedActions`, `OrderedAxes`, `OrderedColumns`, `OrderedCrossings`, `OrderedDiagonal`, `OrderedFibre`, `OrderedIntervals`, `OrderedModels`, `OrderedProjection`, `Oriented`, `OrientedColumn`, `OutgoingData`, `OutgoingExtension`, `OutgoingImages`, `OutgoingTree`, `ParameterAction`, `ParameterPaths`, `ParameterProjections`, `ParameterSections`, `PathActions`, `PathAssociahedron`, `PathCell`, `PathColumns`, `PathExtension`, `PathIdentity`, `PathImage`, `PathInclusion`, `PathInstances`, `PathInterpreter`, `PathLift`, `PathPasting`, `PathPresentation`, `PathSliceChange`, `PathSliceImage`, `PathSliceWitness`, `PathSteps`, `PathUnivalence`, `PathWitness`, `PointIso`, `PointwisePaths`, `PostAction`, `Prescribed`, `PseudoAction`, `PseudoOperations`, `PseudoPaste`, `ReflectIso`, `RelativeAction`, `RepeatedMovement`, `RepresentableExtension`, `RepresentedAction`, `RetainImage`, `ReversibleEdge`, `RightFactor`, `SegalSpaces`, `SignedAction`, `SignedChange`, `SignedColumn`, `SignedComposition`, `SignedMaps`, `SignedRestriction`, `SignedSite`, `SignedTelescope`, `SimplicialAction`, `SimplicialLaxNerve`, `SimplicialPrisms`, `SimplicialRestriction`, `SkewCategory`, `SkewMap`, `SliceMaps`, `SpanBicategory`, `SquareCoherence`, `SquareModels`, `StableColumns`, `StrictImage`, `StrictPresentation`, `StrictSlice`, `StrictTransfer`, `SyntheticDisplayedAndChevalleyFibrations`, `TerminalAction`, `TerminalIndex`, `Transfer`, `TransferAction`, `TransferIso`, `TransforAction`, `TransforExamples`, `TransforHeight`, `TransforHomd`, `TransforLaws`, `TriangleAction`, `TriangleChange`, `TriangleInput`, `TruncatedTypes`, `TwoActions`, `UnitAction`, `UnivalentAndDisplayedBicategories`, `WeakActionCorrespondence`, `WeakAt`, `WeakExamples`, `WeakFibre`, `WeakFibreStep`, `WeakSimplices`, `WeakSquares`, `WeakTower`, `WeakTransformationsAndCaTTComparison`, `Weakening`, `WitnessAction`, `WitnessChoices`, `WitnessComposite`, `WitnessConstruction`, `WitnessDistinction`, `WitnessImage`, `WitnessMaps`, `WitnessPath`, `WitnessProjection`, `WitnessRestriction`, `WitnessReverse`, `WitnessTerms`

#### `HoTT` (1)

`Circle`

#### `Native` (23)

`Action`, `Automorphism`, `Based`, `Cancellation`, `ChangingMaps`, `Codes`, `Comparisons`, `Degree`, `Disk`, `DiskInverse`, `Display`, `EquivalenceAction`, `Height`, `Labels`, `Literal`, `Observed`, `Poles`, `Quotient`, `Reindex`, `Rotation`, `Side`, `Universe`, `Values`

#### `Paths` (52)

`ActionLaws`, `Actions`, `Based`, `BasedAction`, `BasedCoherence`, `Bisimulation`, `Boundaries`, `ChangingMark`, `ChangingSquare`, `Constructors`, `Context`, `Correspondence`, `Cube`, `Data`, `Direct`, `DirectedProduct`, `Elimination`, `FamilyAction`, `FamilyMarks`, `Frame`, `HigherUniverse`, `Identity`, `Interval`, `IntervalDecoder`, `Iterated`, `LiftPasting`, `Lists`, `Loops`, `MarkBoundary`, `MarkedTransport`, `Modification`, `OutgoingDisk`, `Presentation`, `Reindex`, `RelatedAction`, `RelatedInputs`, `RelationHeight`, `Telescope`, `TelescopeChoice`, `TelescopeStep`, `TelescopeSuffix`, `Transport`, `UniverseAccess`, `UniverseCells`, `UniverseDiagram`, `UniverseEdge`, `UniverseFace`, `UniverseLevels`, `UniversePrinciple`, `UniverseSquare`, `UniverseTransport`, `VaryingLifts`

#### `Realizability` (8)

`BooleanUnivalence`, `ChurchThesisExtraction`, `ClassifierObstruction`, `DirectedTuringCats`, `EffectiveAnalysisAlgebra`, `EffectiveTopos`, `HigherAssemblies`, `InternalDominances`

#### `Yoneda` (156)

`ActualNat`, `AlongSquare`, `Anchor`, `AnchorLeg`, `ArrowMap`, `AtInterval`, `AtSection`, `AxisCells`, `BaseChange`, `BaseHorn`, `BasedModel`, `CancelLeg`, `CategoryAction`, `ChangeSize`, `Classify`, `Coherent`, `CoherentProjection`, `CoherentRestriction`, `CoherentSections`, `CoherentYoneda`, `ColumnCoordinates`, `CompareMotion`, `ConeAction`, `ConeEvaluation`, `ConeMovements`, `ConeNaturality`, `ConeRestriction`, `Coslice`, `CrossFromExchange`, `Decoder`, `DiagramAction`, `DirectComparison`, `DirectEvaluation`, `DirectMove`, `DirectRestriction`, `DirectSpace`, `DirectSquare`, `DirectWeight`, `DirectedTriangles`, `DirectedYoneda`, `EvaluationTriangle`, `EvaluationUnit`, `EveryInput`, `ExchangeArguments`, `ExtensionTriangle`, `FibreFace`, `FibreLaws`, `FinalDiagram`, `FinalPower`, `FinalSpaces`, `FixedLiftReflection`, `FullFaith`, `HornFibre`, `IntervalYoneda`, `InverseFibres`, `LaxTriangle`, `LiftCriterion`, `LiftFaces`, `LiftMarks`, `LiftSquare`, `LocalFibre`, `LocalFibreBase`, `LocalLiftTest`, `LocalUnivalence`, `MapBeta`, `MapFrames`, `Marked`, `MarkedCone`, `MarkedConstant`, `MixedCell`, `MixedChoice`, `ModificationPaths`, `MovingPoint`, `NativeSection`, `NaturalFaces`, `NaturalInterval`, `NaturalOperations`, `NaturalSpace`, `NaturalTests`, `OutgoingLiftDetection`, `OverPaths`, `ParameterFrame`, `Parameters`, `PathBox`, `PathCriterion`, `PathTarget`, `PathVolume`, `PointAction`, `Power`, `PowerChange`, `PowerCone`, `Presented`, `RaiseDiagrams`, `RawWeight`, `ReflectArrows`, `ReflectionOnCells`, `ReindexProduct`, `ReindexProof`, `RelativeHorn`, `RelativeUnivalence`, `RepresentedTower`, `ResidualChecks`, `Restrict`, `RestrictionBridge`, `RestrictionLaws`, `ReturnFrame`, `RowComparison`, `SectionAction`, `SignedLift`, `SignedTotal`, `SizedCoherence`, `SpaceChange`, `SpaceClassifier`, `SpaceComparison`, `SpaceCone`, `SpaceHom`, `SpacePoint`, `SpaceSquare`, `SpaceTriangle`, `SpaceVariation`, `SpaceView`, `SpaceWeight`, `SpaceYoneda`, `SplitAction`, `StableInput`, `TestedChange`, `TestedSquare`, `TestedYoneda`, `TetraImage`, `Total`, `TotalImage`, `TotalPaste`, `TransformationCell`, `TransformationFamilies`, `TriangleTransfer`, `UndoRestriction`, `UniqueTarget`, `UnitAgreement`, `UnitEquivalence`, `UnitMotion`, `UnivalentSections`, `VaryingDiagram`, `VaryingInput`, `VolumeAction`, `WeakChange`, `WeakCone`, `WeakDiagrams`, `WeakExtension`, `WeakLiftDetection`, `WeakNaturality`, `WeakYoneda`, `WeightChange`, `WeightedAction`, `WeightedLift`, `WholePrecomposition`, `WholeReturn`

## 4. CLI (`endash`) & MCP Server (`endash-mcp`)

### Computational paths in directed families

The same judgment applies to the entire import graph. The two commands
below check an incoming comparison and compute an outgoing label.

```sh
node prebuilt/endash-cli.cjs check Foundations.Winding
node prebuilt/endash-cli.cjs eval Foundations.CircleFamily 'Circle.encodeBase SpaceLabels.control'
```

The second command returns `inl 2`. In the incoming calculation,
`LabelWinding.signalValue` supplies the equality of paths that
gives the winding. The family is defined in `Foundations.Family`.
The two labels are in `Foundations.CircleFamily`. Both files are
under `stdlib/en/Foundations/`.

For `D : I -> Type` the action on a path p is transport along
`ap D p`. The library forms the weak map by composing `WPathMap`
with `SpaceCore`. At a fixed type T, an incoming object over x
is a map from T to D(x). An outgoing object is a map from D(x)
to T. Over p the incoming comparison uses postcomposition with
transport. The outgoing comparison uses precomposition.

Use `onMovement` for the action of a dependent function and
`pathGraph` for its lift to the total space. At the next Hom,
a WPath gives the path category on the actual identity type.
The index in `WPath.{1}` records size and places no truncation
bound on the carrier. The ordinary path of types for an equivalence
uses the graph proof and its two trusted telescope operations.
The default loader reads `stdlib/en/`. In Node and browser clients
use `new ModuleLoader()` and `loadVerifiedElabSnapshot(bytes)`.
A full snapshot has format `endash-unified-snapshot-v1`. Recheck
older sources using this judgment. Cartesian application requires
a strict presentation. An arbitrary type supplies a weak path
category.

### Ordinary path induction

From the root of the exported repository run

```sh
node prebuilt/endash-cli.cjs check stdlib/en/Native/Degree.en
node prebuilt/endash-cli.cjs axioms Native.Universe Native.univalence
node prebuilt/endash-cli.cjs eval Native.Literal Literal.direct
node prebuilt/endash-cli.cjs eval Native.Literal Literal.constant
node prebuilt/endash-cli.cjs eval Native.Degree Measure.answer
node prebuilt/endash-cli.cjs eval Native.Degree Measure.again
node prebuilt/endash-cli.cjs eval Native.Observed 'Distinguish.n Distinguish.inverseTurn'
```

The axiom report is empty. The trusted signature includes contraction
and exchange of telescopes with transport laws of univalence strength.
The evaluations give `false`, `8`, `inl 4`, `inl 8` and `inr 0` in order.
The last three encode winding numbers 4, 8 and −1. These
examples share the prelude and loader with directed clients.
The checker rejects unproved global axioms.

### 4.1 CLI Subcommands
```text
endash check <file.en | Module.Id> [--include <dir>] [--json]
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
  - `createVerifier(stdlibSnapshotJson, options?)` — Zero-trust challenge/proof verifier (`{ enEnsnapBundle?: string }` enables importing all 554 `.en` library modules).
  - `inspectModuleSource(source, moduleName?, loader?)`, `inspectGoalsAt(source, line, col, options?)`, `runTacticProbe(options)`.
  - `ModuleLoader`, `MemoryModuleProvider`, `VerifiedStdlibBundleCache`, `VerifiedEnEnsnapBundleCache`, `parseEnModule`.
  - `serializeElabSnapshot` and `loadVerifiedElabSnapshot` for full snapshots. Replay uses the default v3 kernel.
  - `basedFamily` and `basedElimination` build ordinary terms for structured motives. Import `Native.Based` before checking the result.
- **Node Filesystem & Build Entry (`@hotdocx/endash-kernel/node`)**:
  - `NodeFsModuleProvider`, `buildEnPackage`, `buildEnLibraryEnsnapBundle`, `checkBookSeries`, `buildBookSeriesSite`, `queryBookSeries`, `runEndashCli`, `EndashMcpServer`, `startStdioMcpServer`.
- **TypeScript Native Library Types (`@hotdocx/endash-kernel/sdk-types/*`)**:
  - Full AST, `Duality`, `GlobalEnv`, `ElabEnv`, builder, and CAS type definitions backing `stdlib/ts/*.ts`.
