<a id="chapter-7"></a>

# 7. Truncation And Categorical Height

An induction principle tells us how to construct data. A truncation principle
tells us how much distinction that data can retain. These ideas meet in the
walking-endomorphism proof: contextual elimination first constructs a
directed 2-cell, and one-dimensionality then shows that the parallel
1-arrows it connects are equal.

There are two related height measures in emdash. Recursive groupoidal
truncation measures the identity types of a classifier. Recursive categorical
dimension measures the hom-categories of a directed category. They agree in
important boundary cases, but they are not the same definition. Keeping them
separate lets us use equality locally without declaring all directed arrows
invertible.

## 7.1 Recursive Truncation

The truncation levels begin at `-2` and continue by successor. For a
classifier `A`, define

$$
\begin{aligned}
\mathsf{isTrunc}_{-2}(A)
  &:=\mathsf{isContr}(A),\\
\mathsf{isTrunc}_{n+1}(A)
  &:=\prod_{x,y:A}\mathsf{isTrunc}_{n}(x=y).
\end{aligned}
$$

Thus:

- a `(-2)`-truncated classifier is contractible;
- a `(-1)`-truncated classifier is a proposition;
- a `0`-truncated classifier is a set;
- a `1`-truncated classifier has set-valued identity types;
- each further level permits one more layer of identity structure.

The recursive equation is the important part. To prove that `A` is
`(n+1)`-truncated, one proves that every identity classifier `x=y`
is `n`-truncated. Truncation arguments can therefore descend through
identity types until they reach contractibility.

<!-- evidence:LOGIC-TRUNCATION-PREDICATE -->

> **Formal status — checked.** `LOGIC-TRUNCATION-PREDICATE`.
> Endash uses a natural number $d$ for the bound $d-1$. The base
> of `IsTruncFromProp` is `IsProp` at $d=0$, and $d=1$ is
> `IsSetGrpd`. The contractible case has its own definition.
> We write $n$ for the mathematical level and $d$ for the code
> throughout the computations below.

This is a property of an existing classifier. Supplying
`h:isTrunc_n(A)` does not replace `A` by a quotient, erase its
points, or create a new type. It certifies that higher identity distinctions
already collapse at the stated level.

## 7.2 Truncation Evidence Is Itself A Property

There may be many expressions witnessing that `A` is `n`-truncated.
Mathematically, the choice should not matter. The evidence classifier itself
is proposition-valued:

$$
\mathsf{isProp}\bigl(\mathsf{isTrunc}_n(A)\bigr).
$$

Consequently any two truncation witnesses are equal. Packages may retain the
witness for later use without turning it into observable structure.

<!-- evidence:LOGIC-TRUNCATION-EVIDENCE-PROP -->

> **Formal status — checked.** `LOGIC-TRUNCATION-EVIDENCE-PROP`.
> `TruncatedTypes.property` quantifies over a natural number $d$ and
> a small type. At zero, compare the two candidate proofs on $x,y$.
> Either proof makes the type a proposition, hence a set, so the two
> paths agree. For a successor apply the induction hypothesis to
> the identity type. Function extensionality finishes both steps.

The proof gives a path between the witnesses. We may retain the
actual witness in a dependent pair and project it whenever it is needed.

## 7.3 Closure Principles

The recursive definition supports the standard structural operations.

First, truncation is monotone:

$$
\mathsf{isTrunc}_n(A)
\longrightarrow
\mathsf{isTrunc}_{n+1}(A).
$$

A type with no distinctions above level `n` also has none above the
weaker level `n+1`.

Second, dependent functions preserve a pointwise truncation bound. If every
`B(x)` is `n`-truncated, then

$$
\prod_{x:A}B(x)
$$

is `n`-truncated. At successor levels the proof uses the equivalence
between equality of functions and pointwise equality.

Third, dependent sums preserve a common bound. If `A` and every
`B(x)` are `n`-truncated, then

$$
\sum_{x:A}B(x)
$$

is `n`-truncated. The successor proof analyzes equality of dependent
pairs as a base path together with a path over it.

<!-- evidence:TRUNC-CLOSURE -->

> **Formal status — checked.** Evidence `TRUNC-CLOSURE`. The active
> operations are `IsTruncFromProp.succ`, `IsTruncFromProp.pi`
> and `IsTruncFromProp.sigma`, at every natural-number index.

Truncation is also invariant under equivalence and closed under retracts. For
the latter, suppose `Y` is a retract of `X`: there are maps

$$
Y\xrightarrow{s}X\xrightarrow{r}Y
$$

with $r\circ s$ equal to the identity on `Y`. Any truncation
bound on `X` descends to `Y`.

<!-- evidence:TRUNC-RETRACT -->

> **Formal status — checked.** `TRUNC-RETRACT`.
> `TruncatedTypes.retract` takes a section, a retraction and the
> pointwise return paths $h_y:r(sy)=y$. At the successor step it
> applies the induction hypothesis to a retract of path spaces.

The latter retraction sends $p:sy=sy'$ to
$h_y^{-1}\cdot\mathsf{ap}_r(p)\cdot h_{y'}$, with composition in
path order. The two endpoint adjustments are essential. Path induction
reduces the return law to cancelling $h_y^{-1}$ against $h_y$.

## 7.4 Universes Of Truncated Classifiers

For a bound coded by $d$ put

$$
 \mathcal U_d=\sum_{A:\mathcal U}\mathsf{IsTruncFromProp}(d,A).
$$

This classifier of small types lies in the next universe. Write $|X|$
for the carrier of $X:\mathcal U_d$. How does a path between two
packages remember the bound? The answer factors into two steps,

$$
 (X=Y)\ \simeq\ (|X|=|Y|)\ \simeq\ (|X|\simeq |Y|).
$$

For the first equivalence project a path to the carriers. In reverse,
induct on the carrier path. When it is reflexivity there remain two
truncation witnesses on one type. Section 7.2 gives a path between
them. The projection law follows by path induction. For the other
law the base case asks whether the chosen path from the witness to
itself agrees with reflexivity. It does, because a proposition is a set.

Only the second step uses univalence of the universe of small types.
A carrier equivalence therefore determines a path of packages, and
projecting this path back to an equivalence recovers the specified
map with its fibre evidence. Even when $X$ and $Y$ coincide, the
chosen equivalence can act nontrivially on elements.

<!-- evidence:UNIV-TRUNCATED -->

> **Formal status — checked.** `UNIV-TRUNCATED`.
> In `HigherCategory.TruncatedTypes`, `carriers` and `univalence`
> give the two stages. `recover` recovers the given equivalence.
> The proof `onCarrier` uses path induction. The round trip on an
> arbitrary carrier path does not compute by reflexivity.

This argument concerns objects given by small types with a property.
A directed category needs its own hypothesis relating object paths to
its equivalences.

## 7.5 Finite Directed Dimension

Truncation follows identity types. Directed dimension follows hom-categories.
The nonnegative dimension codes are generated by

$$
0_{\mathsf{cat}}
\qquad\text{and}\qquad
\mathsf{succ}_{\mathsf{cat}}(n).
$$

Their classifier is recursive:

$$
\begin{aligned}
\mathsf{isNCat}(0,C)
  &:=\mathsf{isDiscreteCat}(C),\\
\mathsf{isNCat}(n+1,C)
  &:=\prod_{x,y:\operatorname{Obj}(C)}
       \mathsf{isNCat}
       \bigl(n,\operatorname{Hom}_C(x,y)\bigr).
\end{aligned}
$$

A zero-dimensional category is discrete. A one-dimensional category may have
nonidentity directed 1-arrows, but each of its hom-categories is discrete. A
two-dimensional category may have nontrivial 2-cells, while the next homs are
discrete, and so on.

What can be concluded about the object type? In dimension zero
discreteness includes sethood of the objects. In a successor step
the hypothesis refers to Homs. To pass from a bound there to a bound
on $x=y$ we need a comparison. For example suppose the map

$$
 (x=y)\longrightarrow\operatorname{Obj}(C(x,y))
$$

has a retraction at every required pair. Then Section 7.3 transfers
the truncation bound on the right to the identity type on the left.
Iterating this argument, with the corresponding retractions in the
successive Homs, gives the object bound. An inclusion of paths with
no return data does not give this proof.

<!-- evidence:CAT-DIMENSION -->

> **Formal status — mathematical development.** The conditional
> argument above uses retractions at the stated levels. In Endash
> the recursive directed dimension test is used to type the walking
> examples. `CAT-DIMENSION` records concrete category constructions.
> It supplies no general return map from arrows to paths.

## 7.6 One-Dimensionality Of The Walking Endomorphism

The WalkingEnd signature contains

$$
\mathsf{isNCat}(1,W).
$$

Unfolding the successor clause gives, for every `x,y:Obj(W)`,

$$
\mathsf{isDiscreteCat}
  \bigl(\operatorname{Hom}_W(x,y)\bigr).
$$

In particular the based hom

$$
H_x:=\operatorname{Hom}_W(*,x)
$$

is discrete. Given two based arrows $p,q:*\to x$, a directed
2-cell

$$
\alpha:p\longrightarrow q
\quad\text{in }H_x
$$

can therefore be converted to an equality `p=q` of objects of the
hom-category.

<!-- evidence:WE-ONE-DIMENSIONAL -->

> **Formal status — checked.** Evidence `WE-ONE-DIMENSIONAL`.
> The one-dimensionality witness of the walking endomorphism
> specializes to discreteness on its Homs. The proof of
> `WalkingEnd.power_encode` uses the resulting conversion of
> a normalization cell into a path.

This operation is local to the next hom. It does **not** produce an arrow
$q\to p$, an inverse for `p`, or an inverse for `ell` in
`W`. Equality between the *objects of a discrete hom-category* and
invertibility of those objects as *arrows of the ambient category* are
different statements.

## 7.7 The Exact Height Step In Encode–Decode

Chapter 8 constructs, for every based arrow $p:*\to x$, a directed
normalization cell

$$
\nu_p:
p\longrightarrow
\mathsf{decode}_x(\mathsf{encode}_x(p))
$$

inside `H_x`. Only then does hom-discreteness give

$$
p=
\mathsf{decode}_x(\mathsf{encode}_x(p)).
$$

This is the sole step in the hard inverse where one-dimensionality is used.
It converts already-constructed directed information into equality; it does
not help construct the information.

The other inverse,

$$
\mathsf{encode}_*(\ell^n)=n,
$$

is proved independently by Nat induction using the zero and successor
computations. It does not require hom-discreteness. Nat sethood plays two
nearby but distinct roles: it makes the concrete `BNat` hom-category
discrete, and it can be transported backward along the final carrier
equivalence to give a second proof that the based-endomorphism carrier is a
set. Neither role should be substituted for the directed normalization step.

This separation is a model for later proofs:

1. build a cell using functorial or contextual action;
2. invoke a dimension hypothesis at the exact hom level where the cell lives;
3. extract equality only if the target theorem needs it.

The intermediate cell can carry an orientation or support further
composition even when its equality shadow cannot.

## 7.8 From Properties To A Reflector

The predicate asks whether an existing type has a bound. Truncation
constructs a new type. With the same index $d$ the pair consisting
of `Trunc d A` and its truncation witness is an element of
$\mathcal U_d$. Write $\iota$ for the point constructor.

Given a type $B$ with the required bound, restriction along $\iota$
is an equivalence

$$
 (\lVert A\rVert_{d-1}\to B)\ \simeq\ (A\to B).
$$

The inverse is recursion. Restriction of the extension computes
to the original map. In the opposite order compare the extension
of the restriction with the original map at each truncated point.
The motive is an identity type of $B$. Monotonicity gives the
required bound for that motive, so induction applies. On a point
of $A$ the two values agree by computation. Function extensionality
gives the path of functions.

This proof also gives the identity and composition laws for the map
induced by truncating both ends of a function. For composition the
two candidates extend the same map from $A$, namely
$x\mapsto \iota(g(fx))$.

<!-- evidence:TRUNC-REFLECTOR -->

> **Formal status — checked.** `TRUNC-REFLECTOR`.
> `TruncatedTypes.reflect` builds the package.
> `TruncatedTypes.universal` proves the mapping property.
> `TruncatedTypes.identity` and `TruncatedTypes.compose`
> give paths. None of these operations constructs a truncation
> of an arbitrary directed category.

## 7.9 Propositions, Sets And Higher Bounds

Here are useful ways of reading the code $d$.

| Code | Mathematical bound | Elimination |
| --- | --- | --- |
| $0$ | Proposition, level $-1$ | Into proposition-valued motives |
| $1$ | Set, level $0$ | Into set-valued motives |
| $2$ | Groupoid, level $1$ | Into motives whose identity types are sets |
| $d+1$ | Level $d$ | The bound at $d$ holds on each identity type |

The separate spelling `Trunc0` denotes **set** truncation. The
maps `Trunc.toTrunc0` and `Trunc.ofTrunc0` relate it to `Trunc 1`.
The set quotient uses this bound after forming a coequalizer.
At a higher index, `Trunc 3 (Susp Circle)` is a 2-type by construction.
Identifying it with a specified Eilenberg–MacLane space also needs a
calculation of its homotopy groups.

```en
import Init.Prelude

def vol0PropTruncDemo (A B : Grpd 0) (f : A -> B) (u : PropTrunc A) : PropTrunc B :=
  PropTrunc.map f u

theorem vol0PropTruncMapBeta (A B : Grpd 0) (f : A -> B) (x : A) :
    vol0PropTruncDemo A B f (PropTrunc.mk x) = PropTrunc.mk (f x) :=
  rfl

theorem vol0SetQuotSound (r : 0 = 0) :
    SetQuot.mk (A := Nat) (R := fun x y => x = y) 0 =
      SetQuot.mk (A := Nat) (R := fun x y => x = y) 0 :=
  SetQuot.sound r
```

A constant map from `PropTrunc Bool` to `Bool` is harmless.
Trying to recover the original Boolean using the point equation of
the recursor fails. A proof that `Bool` is a set does not meet the
proposition bound on the motive.

```en invalid
import Init.Prelude

def krausEscapeRejected (u : PropTrunc Bool) : Bool :=
  Trunc.rec 0 Bool Bool (fun x _ => rfl) (fun b => b) u
```

<!-- evidence:TT-NAT-TRUNC-LADDER -->

> **Formal status — checked.** Evidence `TT-NAT-TRUNC-LADDER`. `IsTruncFromProp`,
> `Trunc`, `PropTrunc`, `Coeq`, and `SetQuot` are kernel-checked in `Init.Prelude`
> with `0` axioms, providing propositional support (`Rosolini` dominance,
> `Volume III`) and uniform finite Postnikov truncations.
