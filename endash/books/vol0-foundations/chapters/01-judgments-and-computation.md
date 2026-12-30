<a id="chapter-1"></a>

# 1. Judgments, Universes, And Computation

A foundation does not begin by placing mathematical objects in a previously
given container. It begins by saying which expressions may be formed, which
expressions inhabit which classifiers, and which calculations count without
further proof. The elementary judgments of `endash` have the familiar shape

$$
\Gamma\vdash A\;\mathsf{type},\qquad \Gamma\vdash a:A,\qquad \Gamma\vdash a\equiv b:A.
$$

The last display uses $\equiv$ only as the glyph for *judgmental* or
definitional conversion, decided in `endash` by typed normalization-by-evaluation
(`eval` / `readback` / `conv`). It is not an inhabitant of an identity type.
This distinction matters throughout both volumes: NbE computation makes two
expressions interchangeable inputs to every typing rule, while an identity path
$p : x =_A y$ is mathematical data that can itself be transported, inverted,
and compared.

At each universe level $i$ we will use two kinds of input.

* A term of `Type i` may have nontrivial identity paths and paths between
  paths. In a type family, transport along a path has an inverse.
* The objects of a category also form a type. The category has a
  further operation, the directed Hom. It can contain arrows between
  objects with no path between them.

For a type $X$, its path category $\operatorname{Path}(X)$ has object
type $X$ and Hom from $x$ to $y$ given by
$\operatorname{Path}(x=y)$. This is a strict presentation even when
the identity types have no finite truncation bound.

We start with `StrictCat`, strict functors and the two ordered
directions of transformations. The strict, path-natural and Gray
profiles of composition have different rules when two inputs
move together. The weak layer adds `WeakCat` with its own mapping
categories. An explicit view, `WView`, lets us use strict data
there. [Chapter 11](#chapter-11) explains how the different kinds
of maps fit together. [Appendix G](#appendix-formal-presentation)
gives the judgments and identifies the trusted operations.

<a id="chapter-1-1"></a>

## 1.1 Contexts, Dependent Functions, And Dependent Pairs

A judgment is made in a context. In the groupoidal fragment, declarations form
an ordinary dependent telescope:

$$
x:A,\quad y:B(x),\quad z:C(x,y)\;\vdash\;t:D(x,y,z).
$$

In Chapter 2, `endash` refines contexts into **bunched modal contexts**
distinguishing Cartesian sibling separation (`,`) from directed functorial
steps (`;`). Within a single groupoid universe `Grpd(u)`, dependent functions
and dependent pairs have the standard classifiers

$$
\prod_{x:A}B(x)
\qquad\text{and}\qquad
\sum_{x:A}B(x).
$$

Lambda abstraction `fun x => b` introduces a dependent function, and
application `f a` computes by $\beta$-reduction during NbE evaluation, along
with $\eta$-conversion for functions and pairs. A dependent pair `(x, u)` has
projections `fst` and `snd` satisfying judgmental $\beta/\eta$ conversion.

Equality of dependent pairs consists of a base path $p : x =_A x'$ together
with a dependent fibre path over $p$. For dependent functions, `endash`
provides pointwise homotopy application (`happly`) and function extensionality
(`funext`), exposed ergonomically in `.en` proofs via the `ext` and `funext`
tactics, destructuring `let ⟨a, b⟩ := ...`, and `obtain ⟨w, hw⟩ := h`.

<!-- evidence:TT-SIGMA-PI-PATHS -->

> **Formal status — checked.** Evidence `TT-SIGMA-PI-PATHS` covers dependent
> pair and product classifiers (`Prod.ext`, `Subtype.ext`), dependent path
> transport, and function extensionality in `Init.Prelude` and `Init.Nat`.

<a id="chapter-1-2"></a>

## 1.2 Three Ways Expressions Agree

The word “equal” hides three operationally distinct relations in `endash`.

First, **judgmental NbE conversion** ($t \equiv u$) evaluates both sides into
semantic semantic-domain values (`Value`), executing $\beta$-reductions,
structural recursors (`natElim`, `listElim`, `J`, `circleElim`, `pushoutElim`),
bitstream duality involutions (`composeDuality`), strict functor laws on
`Path`, computational `JoinCat` $\beta+\eta$, dependent `homd` / `homdc`
projections, and Došen cut spines, before reading back canonical forms.

Second, **elaboration-time unification** solves implicit arguments (`_`, `{x : A}`),
universe level parameters (`universe u v`), and typeclass instances (`[AbGroup G]`,
`[DecidableEq α]`) during bidirectional `.en` elaboration (`src/elab/*`),
emitting fully explicit Core terms that the kernel checks without unification
heuristics.

Third, an **internal identity path**

$$
p : x =_A y
$$

is first-class mathematical data in `Eq(A, x, y)`. In `.en` surface syntax,
proofs of equality and chains of inverse data (`≃ᵢ`) can be composed
using `calc` blocks, `rw`, `symm`, `trans`, and `congr`. For example, `Nat.add`
computes on its left constructor (`0 + n ≡ n`, `succ m + n ≡ succ (m + n)`),
whereas right-zero (`Nat.add_zero`) and associativity (`Nat.add_assoc`) are
proved propositionally by induction.

> **Formal status — mathematical development.** This three-layer architecture
> separates the small deterministic NbE kernel from elaboration convenience;
> every theorem claim relies strictly on kernel-checked explicit Core terms.

<a id="chapter-1-3"></a>

## 1.3 Elementary Inductive Classifiers

The groupoidal layer provides built-in inductive classifiers for `Empty`,
`Unit`, `Bool`, `Nat`, and polymorphic `List α` (together with user-declared
inductive ADTs, structures, and classes in `.en`):

$$
\begin{array}{c|c}
\mathsf{Empty} & \text{no constructor}\\
\mathsf{Unit} & \mathsf{tt}\\
\mathsf{Bool} & \mathsf{false},\mathsf{true}\\
\mathbb{N} & 0,\mathsf{succ}(n)\\
\mathsf{List}(\alpha) & \mathsf{nil},\mathsf{cons}(x, xs).
\end{array}
$$

For $\mathbb{N}$, a motive $P : \mathbb{N} \to \mathsf{Grpd}(u)$, base value
$z : P(0)$, and step $s : \prod_{n:\mathbb{N}} P(n) \to P(n+1)$ determine
$\mathsf{natElim}(P, z, s, n) : P(n)$ with judgmental $\beta$-computation on
`zero` and `succ`. Disjointness (`Nat.zero_ne_succ`, `Bool.false_ne_true`),
injectivity (`Nat.succ_inj`), decidable equality (`DecidableEq`), and Hedberg
sethood (`IsSetGrpd`) follow constructively with `0` axioms.

<!-- evidence:TT-ELEMENTARY-INDUCTION -->

> **Formal status — checked.** Evidence `TT-ELEMENTARY-INDUCTION` covers the
> elementary inductive classifiers, eliminators, constructor discrimination,
> arithmetic laws, and decidable equality in `Init.Prelude` and `Init.Nat`.

<a id="chapter-1-4"></a>

## 1.4 Identity And Path Induction

For $x, y : A$ in `Grpd(u)`, `Eq(A, x, y)` classifies identity paths,
introduced by $\mathsf{refl}_x : x =_A x$. Elimination via path induction (`J`)
computes judgmentally on literal reflexivity:

$$
\mathsf{J}(A, x, P, d, x, \mathsf{refl}_x) \equiv d.
$$

Symmetry ($p^{-1}$), transitivity ($p \cdot q$), nondependent action on paths
($\mathsf{eqAp}_f(p) : f(x) = f(y)$), covariant transport ($\mathsf{coe}$), and
dependent action on paths ($\mathsf{eqApd}_f(p)$) are derived and checked once
and for all without equality reflection or Axiom K.

<!-- evidence:TT-EQUALITY-INDUCTION -->

> **Formal status — checked.** Evidence `TT-EQUALITY-INDUCTION` covers
> reflexivity, dependent path elimination, transport, `congrArg` / `eqAp`, and
> dependent path action in `Init.Prelude` and `HoTT.Circle`.

<a id="chapter-1-5"></a>

## 1.5 Propositions, Sets, And LCF-Certified Algebra

Under propositions-as-types, negation is $\neg A := A \to \mathsf{Empty}$,
logical equivalence is `Iff A B`, and subtypes `{ x : A // P x }` pair a
witness with propositional evidence (`Subtype.ext` when `P x` is a proposition
`IsProp (P x)`).

Crucially, `endash` pairs synthetic homotopy/category theory with an **untrusted
`BigInt` computer-algebra oracle** (`src/cas/*`: Smith Normal Form over
$\mathbb{Z}$ and $k[x]$, Buchberger Gröbner bases, syzygy modules, projective
resolutions, and spectral-sequence page solvers) gated by **LCF-style kernel
verification**. Every CAS tactic (`by cas_basis_change`, `by cas_cech`, `by cas_ext`,
`by cas_spectral_seq`) reifies concrete witness matrices into Core terms whose
identities ($P A Q = D$, $d \circ d = 0$, lifting witnesses) are verified
directly by `checkTerm` with `0` axioms.

<a id="chapter-1-6"></a>

## 1.6 From Terms To Directed Actions

Identity paths in `Grpd(u)` are reversible, so any ordinary function acts on
them automatically via `eqAp`. Directed categories in `StrictCat(u)` and
`GrayCat(u)` add genuinely non-invertible arrows: a directed functor must act
coherently on objects, 1-arrows, 2-cells, and higher cells without assuming
inverses exist. Chapter 2 introduces `endash`'s direct `Q`-free categorical
kernel that makes this functorial action native to the type checker itself.
