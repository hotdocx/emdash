<a id="chapter-4"></a>

# 4. Equivalence And Univalence

Univalence is often summarized by the phrase “equivalent things may be
identified.” In a directed setting, that sentence must be typed with care.
Equivalent *classifiers*, isomorphic objects of a 1-category, recursively
invertible arrows, and arbitrary functors are different notions. The theory
becomes clearer, not more cumbersome, when each receives its own interface.

The WalkingEnd example is the test. Its generator is a perfectly good arrow,
and `Code` sends it to a perfectly good functor, but neither is an
equivalence. At the same time, the final comparison between its endomorphism
carrier and Nat is a type equivalence. Univalent foundations must support both
statements without forcing one into the shape of the other.

<a id="chapter-4-1"></a>

## 4.1 Maps With Contractible Fibres

For a function `f:A -> B` and `b:B`, its homotopy fibre is

$$
\mathsf{fib}_f(b)
:=\sum_{a:A}(f(a)=b).
$$

The function is an equivalence when every such fibre is contractible. A
`TypeEquiv(A,B)` packages `f` with this evidence. The centre of the
fibre over `b` selects an inverse value `f^{-1}(b)`, and its path
component gives

$$
f(f^{-1}(b))=b.
$$

Contractibility of the fibre also yields the other law

$$
f^{-1}(f(a))=a.
$$

Suppose we start instead with a chosen inverse $g$ and homotopies
$\eta:gf\sim 1$ and $\epsilon:fg\sim 1$. Their choices can be
observed. For the identity of the circle, choose the identity again
as inverse. Keep the first homotopy reflexive. Changing the second
one from reflexivity to rotation changes its value at the base point
from the constant path to the generating loop.

To contract the fibres we first adjust the second homotopy. Write
$\cdot$ for traversal from left to right.

$$
\epsilon'(b) =
\epsilon(f(g b))^{-1} \cdot
\mathsf{ap}_f(\eta(g b)) \cdot \epsilon(b).
$$

Naturality and path cancellation give
$\mathsf{ap}_f(\eta a)=\epsilon'(f a)$. This triangle supplies the
base case of path induction in the fibre. We then move the contraction
to the original centre $(g b,\epsilon b)$. Its two projections compute
the chosen inverse and counit. The other homotopy is now obtained
from the contraction. Reconstructing both original homotopies would
contradict the circle calculation.

In the surface language `A ≃ᵢ B` denotes `InverseData A B` and
`A ≃ B` denotes `Equiv A B`. The conversion is explicit. For a
fixed map, `Equiv.isProp` identifies any two proofs that its fibres
are contractible. This uses function extensionality and path induction.

<!-- evidence:EQUIV-TYPE -->

> **Formal status — checked.** Evidence `EQUIV-TYPE` covers homotopy
> fibres, the equivalence-map predicate, `TypeEquiv`, its selected
> inverse, and both inverse paths.

<a id="chapter-4-2"></a>

## 4.2 Algebra Of Type Equivalences

Equivalences have reflexivity, symmetry, and composition:

$$
\begin{aligned}
\mathsf{id}_A &: A\simeq A,\\
e^{-1} &: B\simeq A,\\
e_{BC}\circ e_{AB} &: A\simeq C.
\end{aligned}
$$

Composition is written in categorical order. The forward map sends
`a` first through `e_AB` and then through `e_BC`. Its inverse acts
in the opposite order. These evaluations compute by reflexivity.
The two triangle identities are path proofs.

<!-- evidence:EQUIV-TYPE-ALGEBRA -->

> **Formal status — checked.** Evidence `EQUIV-TYPE-ALGEBRA` covers
> reflexivity, symmetry, composition, and their selected forward-map
> computation.

<a id="chapter-4-3"></a>

## 4.3 Univalence In The Groupoid Universe

Every universe path `p:A=B` induces a type equivalence by transporting
elements:

$$
\mathsf{idtoequiv}(p):A\simeq B.
$$

For small types the Core operation on chosen inverse data gives
a universe path $u(e)$ whose transport computes the two supplied
maps. To decode a fibre equivalence, extract its inverse data and
use the based path

$$
\mathsf{ua}(e)=u(1_A)^{-1}\cdot u(e).
$$

The first factor transports by the identity. Coercion along the whole
path computes the forward map. Coercion along its reverse computes
the selected inverse. Path induction reduces the first round trip
to cancellation of the identity package's loop with its inverse.
For the second, path induction compares the forward map with
transport. Equality of forward maps suffices because the remaining
fibre evidence is proposition-valued.

$$
\mathsf{ua}(\mathsf{idtoequiv}(p))=p,
\qquad
\mathsf{idtoequiv}(\mathsf{ua}(e))=e.
$$

These two equations hold by proofs. The second concerns the
contractible-fibre package. The two distinct circle choices explain
why it cannot be demanded of every raw inverse record.

<!-- evidence:UNIV-GROUPOID -->

> **Formal status — checked.** `Equiv.univalence` packages the comparison
> for small types. `Equiv.pathRoundTrip` and `Equiv.equivalenceRoundTrip`
> prove the laws recorded under `UNIV-GROUPOID`.

<a id="chapter-4-4"></a>

## 4.4 Universes With Retained Truncation Evidence

For each truncation level `n`, the theory also packages a classifier
together with evidence that it is `n`-truncated:

$$
\mathsf{TruncU}_n
:=\sum_{A:\mathsf{Grpd}}\mathsf{isTrunc}_n(A).
$$

The evidence is retained, not erased. Nevertheless, because truncation
evidence is proposition-valued, equality of packages is controlled by
equality of their carriers. Combining that fact with groupoid univalence gives
the restricted comparison

$$
(A,h_A)=(B,h_B)
\simeq
A\simeq B.
$$

The familiar universes of propositions, sets, and groupoids are the `-1`,
`0`, and `1` cases of this package. This is a concrete example of
structure identity: once a field is proposition-valued, identifying the
carrier supplies the dependent identification of that field.

<!-- evidence:UNIV-TRUNCATED -->

> **Formal status — checked.** Evidence `UNIV-TRUNCATED` covers the
> carrier-equivalence view of paths between packaged truncated classifiers and
> its named encode/decode laws. It is a restricted univalence theorem, not a
> truncation reflector.

<a id="chapter-4-5"></a>

## 4.5 Three Categorical Notions Of Invertibility

At the categorical layer we distinguish three interfaces.

An ordinary isomorphism between objects `x,y:C` consists of a forward
arrow, one inverse arrow, and equality-valued left and right inverse laws:

$$
f:x\to y,\qquad
g:y\to x,\qquad
g\circ f=\mathrm{id}_x,\qquad
f\circ g=\mathrm{id}_y.
$$

For a fixed arrow there are two further questions.

* Can one solve the left and right inverse problems independently?
  `HigherCategory.IsNativeBiInv1` stores a solution in each of the
  two fibres. The two inverse arrows need not be supplied as a
  single term.
* Can one choose directed comparisons and keep choosing inverses
  at the resulting higher arrows? `Chosen.Equivalence` uses an
  indexed tree. Its root gives an arrow $g:y\to x$ and arrows
  $\eta:1_x\to g f$ and $\epsilon:f g\to 1_y$. Its two children
  answer the same question about $\eta$ and $\epsilon$ in their
  respective Homs.

For `C : StrictCat j`, `IsomorphismWitness.lift` constructs the
second kind of evidence from `IsIso C x y f`. It keeps the inverse
$g$ and uses path induction on the two cancellation paths.
The path for $g f$ is reversed so the unit points toward the
composite. Each resulting arrow comes from a path and has its own
ordinary inverse data. Corecursion repeats this construction on
either branch.

<!-- evidence:EQUIV-OMEGA -->
<!-- evidence:EQUIV-ORDINARY-ISO-LIFT -->

> **Formal status — checked.** `IsomorphismWitness.ofPath`
> constructs the selected arrow and its tree from an object path.
> `IsomorphismWitness.branches`, `IsomorphismWitness.leftChild` and
> `IsomorphismWitness.rightChild` compute the root comparisons
> and their two subtrees.

To go back, `IsomorphismWitness.back` takes maps from directed
cells to paths in the two endomorphism Homs. Even this recovers
only ordinary inverse data. Identifying isomorphic objects by a path
requires a separate univalence statement.

<!-- evidence:UNIV-FULL-OBJECT-ISO -->

> **Formal status — research boundary.** Evidence
> `UNIV-FULL-OBJECT-ISO` records the intentionally absent two-sided
> ordinary-isomorphism/object-equality theorem. Its absence does not weaken the
> checked path-to-equivalence construction used elsewhere in the book.

<a id="chapter-4-6"></a>

## 4.6 Which Inverse Evidence Is A Property?

For a fixed $f:x\to y$, consider
$$
\left(\sum_{g:y\to x} g f = 1_x\right)
\times
\left(\sum_{h:y\to x} f h = 1_y\right).
$$
Given one inhabitant, composition by $f$ has an inverse on each
relevant Hom. The two displayed fibres are therefore contractible.
This proves that any two inhabitants agree, with no set condition
on the Hom types.

The formula uses two independent inverse variables. Contractibility
of these fibres alone gives no uniqueness theorem for a single
chosen inverse with two cancellation paths or for an entire tree
of directed comparisons.

<!-- evidence:EQUIV-EVIDENCE-PROP -->

> **Formal status — checked.** `HigherCategory.isNativeBiInv1_isProp`
> proves the displayed proposition for strict categories at level zero.

<a id="chapter-4-7"></a>

## 4.7 Hom Action And Groupoidal Sources

Let $F:C\to D$ be a strict functor. Given a tree on $f:x\to y$,
`WitnessImage.send` maps its selected inverse by $F$. It maps the
unit and counit by the two local Hom functors. The two recursive
calls work in those Homs, where they can observe further choices
in exactly the same way. The source and target may live at
different universe levels.

In particular, take a family $D:C\to\mathsf{Cat}_{\rm cart}$.
For each arrow $f$ with such a witness, `WitnessImage.fibre`
gives one on the transport functor $D[f]$. Its inverse computes to
$D[g]$, where $g$ is the given inverse of $f$. A groupoidal source
with a specified witness at every arrow supplies this premise
uniformly. An arbitrary directed source need not supply it.

<!-- evidence:EQUIV-HOM-ACTION -->

> **Formal status — checked.** `WitnessImage.next` computes the
> inverse at a further Hom. `WitnessImage.inverseTransport`
> computes the inverse of the fibre transport.

<a id="chapter-4-8"></a>

## 4.8 Why Successor Needs No Univalence In Chapter 8

The circle's universal cover sends an invertible loop to successor on the
integers. To define it as a universe-valued family, one first recognizes
successor as an equivalence and then uses univalence to obtain a universe
path.

The WalkingEnd code has a different type:

$$
\mathsf{Code}:W\longrightarrow\mathsf{Cat}_{\mathrm{cart}}.
$$

Its generator is a directed arrow in `W`, so its image need only be a
functor. Natural-number successor qualifies directly even though it misses
zero and has no inverse. Forcing univalence into this step would change the
mathematics by demanding reversibility where the signature deliberately has
none.

The carrier equivalence at the end of the proof is nevertheless genuinely a
type equivalence, and the surrounding universes retain their checked
univalence interfaces. The lesson is not that univalence disappears. It is
that univalence governs equivalence and identity, while directed functoriality
also governs noninvertible action.

Chapter 26 returns to the other side of this contrast with the now-active
Circle construction. Integer successor is first packaged as an equivalence;
univalence then turns it into the universe loop used by the universal cover.
The WalkingEnd and Circle codes therefore share an encode–decode rhythm while
retaining different reasons why their monodromy is well typed.
