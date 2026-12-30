<a id="chapter-31"></a>

# 31. Additive, Abelian, And Homological Computation

How can homology be a computational construction without asking its users to
assemble naturality squares by hand? The answer begins with the universal
operations themselves. A kernel is supplied by a whole right adjoint; a
cokernel by a whole left adjoint. Their units, counits and mate operations
construct the maps that homological algebra needs. Homology and its connecting
transformation are then built from those operations at their actual native
inputs.

This order matters. Selecting an object called a kernel and later attaching
an externally indexed collection of factors does not by itself provide the
whole functor or its higher action. Here the functor and adjunction come
first. In the ordinary-category part of the development, their observations
also yield familiar factor, reconstruction and uniqueness records. Those
records are useful views of the same construction.

Two mathematical settings will recur. In the first, assume the
indicated adjoints, naturality, normality and descent operations.
We explain the whole transformations and their intended computations
in the notation of the precursor calculus. This is the mathematical
development in Sections 31.1–31.9. In the second, supply actual
windows and maps between them. The Endash library proves the
induced composition law in a preadditive category and makes
the connecting and exactness arguments on abelian groups.
The two levels have different hypotheses.

The last sections ask how a matrix calculation can implement
the categorical program. They give an example over the integers
and describe the additional interpretation needed for a whole
sequence of presented modules.

## 31.1 Addition Belongs To The Homs

A preadditive category has a set-valued abelian group
$\operatorname{Hom}_C(A,B)$ for every pair of objects, and composition is
bilinear. Thus parallel arrows can be added and subtracted, and

$$
h\circ(f+g)=h\circ f+h\circ g,
\qquad
(f+g)\circ k=f\circ k+g\circ k.
\tag{31.1}
$$

There is a zero arrow for every ordered pair of objects. Composing a zero
arrow on either side gives zero. The set-valued hypothesis concerns these
particular Homs; it does not impose a global truncation on the ambient
functorial type theory.

To obtain an additive category, supply the selected cartesian structure of
[Chapter 30](#chapter-30). A binary product becomes a biproduct. If its
projections are $p_A,p_B$, define the injections by

$$
\iota_A=\langle\operatorname{id}_A,0\rangle,
\qquad
\iota_B=\langle0,\operatorname{id}_B\rangle.
$$

The product laws give the four projection–injection equations, and
bilinearity gives

$$
\iota_A\circ p_A+\iota_B\circ p_B
=\operatorname{id}_{A\oplus B}.
\tag{31.2}
$$

Consequently arrows out of the same object $A\oplus B$ are assembled by
$f\circ p_A+g\circ p_B$. Product and coproduct are two universal uses of
this selected object. No equality between independently chosen objects is
needed. The chosen terminal object is also initial: its identity is zero,
which forces every arrow from it to be the corresponding zero arrow. We
therefore write this object as $0$.

Finite-free modules give a concrete model. Direct sum supplies the product,
rank zero supplies the zero object, and matrix addition supplies the Hom
groups. This explains why block matrices become useful later: they express
operations already available in any additive category.

<!-- evidence:ADDITIVE-HOM-BIPRODUCTS -->

> **Formal status — checked.** `ADDITIVE-HOM-BIPRODUCTS`.
> `PreadditiveCat` and `AdditiveCat` supply the indicated structures
> as data. Use the chosen biproducts wherever a block map occurs.

## 31.2 Universality As A Whole Adjunction

Let C be the ordinary additive target and let D(C) be its native **oplax**
walking-arrow diagram category, `Functor_oplax_cat WalkingArrow_cat C`.
Its objects represent strict walking-arrow functors; the mapping profile
keeps the orientation needed to turn a whole transformation into an arrow
family. Evaluation at the two vertices gives
functors e₀,e₁:D(C)→C. The zero object determines two further whole functors:

J(A) = (A→0), I(A) = (0→A).

The primary universal data are actual functors K,Q:D(C)→C with adjunctions

J ⊣ K, Q ⊣ I.

A kernel structure consists of K together with its adjunction evidence. It
does not require an earlier dictionary of selected kernels. Dually, a
cokernel structure consists of Q and its adjunction evidence. These are
internal terms with the action supplied by their existing categorical
owners.

The counit J∘K⇒id, evaluated at the source vertex, gives the whole kernel
inclusion κ:K⇒e₀. The unit id⇒I∘Q, evaluated at the target vertex, gives the
whole cokernel projection π:e₁⇒Q. Their endpoint computations expose the
usual arrows κ(d):K(d)→dom(d) and π(d):cod(d)→Q(d).

Now take an entire diagram transformation u:J(A)⇒d. Transposition under
J ⊣ K produces an arrow u♯:A→K(d). The adjunction reconstruction is an
identity between whole diagram maps. Its source observation is the familiar
equation κ(d)∘u♯=u₀. The inverse mate returns u, including the diagram data
that made it a kernel test. The cokernel operation is dual: a whole map
v:d⇒I(B) transposes to v♭:Q(d)→B, and its target observation gives
v♭∘π(d)=v₁.

The same operations apply to families. Postcomposition lifts the original
adjunction to the relevant functor categories, so a whole transformation is
transposed at once. The formal caller supplies that transformation; it does
not separately prove a naturality square for every parameter arrow. Generic
functor and transfor action remain responsible for the coherence of the
result.

<!-- evidence:NATIVE-KERNEL-COKERNEL-UNIVERSALITY -->

> **Formal status — checked.** `NATIVE-KERNEL-COKERNEL-UNIVERSALITY`.
> For a specified map and kernel data, `Kernel.adjunction_univ`
> compares cones from a probe with maps into the kernel. One
> round trip compares the underlying cone arrows. The other
> compares maps into the kernel. `Cokernel.adjunction_univ` is
> dual. A whole adjunction of diagram categories needs additional
> variation in the arrow.

### The Diagram Presentation And Its Reconstruction

The walking-arrow diagram and the complete arrow-object presentation have
different jobs. The former is the domain of K and Q. The latter exposes a
source, a target and an arrow together, and is useful for observing a result.
Let E evaluate a diagram to its complete arrow, and let D introduce a diagram
from such an arrow.

For ordinary functor diagrams, the development supplies a natural
DefIso D∘E≅id. The native oplax-family reconstruction is derived from this
ordinary source comparison by whole exchange, retaining the actual family. Both directions have identity components at the two walking-arrow
vertices. Applying K or Q to the actual reconstruction maps therefore retains
their categorical action and exposes the endpoint computation. The inverse
comes from the same DefIso package.

This reconstruction is a declared extension of the existing diagram
interface. It is not claimed to follow from the old introduction β rules
alone. Nor is it an unrestricted identification of strict functor diagrams
with higher lax-arrow categories. The ordinary-target guard and the stated
structural presentation are retained.

The whole comparisons for transformations to a terminal constant family and
from an initial constant family are derived from the corresponding
adjunctions and categorical reconstruction. They retain the actual family,
forward and inverse maps. Their point endpoints compute to identities, and
their whole endpoint and inverse equations are proved by the existing
categorical evaluation laws. Canonical input diagrams can use reconstruction
directly.

<!-- evidence:ORDINARY-DIAGRAM-UNIVERSALITY -->

> **Formal status — mathematical development.** `ORDINARY-DIAGRAM-UNIVERSALITY`
> uses the kernel and cokernel comparisons already described.
> Reconstruction of arbitrary diagrams is an assumption of
> this presentation.

### Ordinary Factor Records As Derived Views

For an ordinary arrow d:B→D, the adjunction can also be observed in the usual
form. A test u:T→B with d∘u=0 has a factor through κ(d), together with
reconstruction and uniqueness. Cokernel observations give the corresponding
colifts. The native record view retains K(d) or Q(d); it does not choose
another universal object.

This is the appropriate place for the familiar factor spaces
Σ(v:T→K(d)), κ(d)∘v=u and their contractions. They express the ordinary
universal property and support existing ordinary consumers. They are not
prerequisites from which the primary whole K and Q are reconstructed.

The distinction becomes important in higher categories. Contractibility of
the object space of a Hom category does not control its noninvertible higher
arrows. A general categorical terminality interface should contract the whole
Hom category coherently. [Chapter 30](#chapter-30) now distinguishes the whole contraction interface
and the checked ordinary terminal/initial adjunction presentations. A general
higher replacement of terminality remains separate. Univalence does not
remove the need to specify the level at which contraction is asserted.

## 31.3 Coimage, Image, And Normality

The same whole adjunctions construct coimage and image. For a diagram d,
form the cokernel of its kernel inclusion and the kernel of its cokernel
projection:

Coim(d) = Q(κ(d)), Im(d) = K(π(d)).

These formulas abbreviate composites of whole functors. The structural
inclusion and projection are whole transformations, so their arrow diagrams
are whole inputs to Q and K.

Transposition and reconstruction produce the canonical comparison

c:Coim⇒Im.

It is the comparison for which d factors through its original coimage
projection and image inclusion. The construction of c precedes any
invertibility assumption. Normality then supplies fixed-forward ΩAlong
evidence on that actual transformation. Its inverse data are retained in
the existing equivalence package.

This order prevents a common ambiguity. An arbitrary isomorphism between
objects named Coim(d) and Im(d) does not establish that the canonical map is
invertible. The normality premise concerns c itself. The same discipline
will define exactness at a pair of arrows.

The ordinary algebraic consequences remain useful. In an additive category,
a difference kernel constructs a fibre product: the kernel of [f,−g] has
projections whose composites with f and g agree. The dual cokernel of the
column ⟨f,−g⟩ constructs a pushout. The existing ordinary universal records
support these familiar calculations. In the direct connecting construction
below, the needed pullback along a kernel has a particularly economical
native form, K(d∘p), using the same K.

<!-- evidence:NATIVE-COIMAGE-IMAGE-NORMALITY -->

> **Formal status — mathematical development.** `NATIVE-COIMAGE-IMAGE-NORMALITY`
> uses the additional normality data of the abelian setting.
> An arbitrary preadditive category need not supply them.

## 31.4 Whole Homology From A Native Zero Diagram

A one-degree homology input retains the incoming object A, an outgoing
walking-arrow diagram d:B→D, and a whole diagram map h:J(A)⇒d. Its incoming
face is e:A→B, and its diagram compatibility expresses d∘e=0. The native
input is the object on which the universal constructions act.

This formulation keeps the directed data. It is not merely three object
names accompanied by external naturality equations. The input lives in the
existing native zero-cone category, whose Hom structure comes from the
internal dependent-Hom foundations.

Apply the right adjoint K to obtain the cycle family Z. The mate of the
original input gives the whole boundary transformation

β:A⇒Z.

Apply the original Q to the arrow family of β. The resulting whole homology
functor is

H = Q∘Arr(β).

Its quotient transformation q:Z⇒H is the corresponding observation of the
unit. All three objects A, Z and H remain those selected by the original
whole data. No ordinary kernel or cokernel record is needed to define H.

For a native map of inputs, the Hom action of H gives the induced map on
homology. Its cycle and quotient reconstruction laws follow from the same
whole transformations. A matrix chain map can later be introduced into this
native Hom, but it does not define a separate homology algorithm in the
formal layer.

### Comparing Presentations By Actual Maps

A family-level homology and the observation of the global H functor may
present their boundary diagrams differently. The useful comparison is an
actual map between those diagrams, with its inverse data and endpoint
components. Applying Q to that map gives the homology comparison. Applying
Q to the inverse gives the retained inverse operation.

This exposes the action needed by consumers. An equality of diagram or
functor objects, followed by a generic path transport, may conceal that
action even when the endpoint objects are mathematically equivalent. In the
qualified point and column comparisons, categorical reconstruction is the
primary operation. Ordinary equations record the laws of the constructed
maps; they do not replace them.

If parameters vary in a directed category, a whole comparison must also
retain its action and coherence in those parameters. A successful point
observation alone is not evidence for that stronger interface.

<!-- evidence:NATIVE-WHOLE-HOMOLOGY -->

> **Formal status — checked.** `NATIVE-WHOLE-HOMOLOGY`.
> `Homology.map_comp` takes a preadditive category, three chain
> windows with their chosen universal data and two composable
> maps of windows. It compares the induced map of the composite
> with the composite of induced maps in the indicated Hom.

### Classifying A Whole Family Of Native Inputs

Let J:C→D(C) be the existing embedding A↦(A→0). A coherent family of inputs
consists of A:B→C, D:B→D(C), and one whole transformation h:J∘A⇒D. The
native classifier is a functor

```text
Γ : B → Z(C),       Γ(b) = (A(b),D(b),h_b),
```

where Z(C) is the original native input category with projections p,q and
universal transformation τ:J∘p⇒q. Its construction uses the existing native
Hom, section and Sigma action. It retains the action already supplied by
A,D,h, with no extra naturality-square input from the caller.

The original projection comparisons and triangle data are whole:

```text
S : p∘Γ ≅ A,       T : q∘Γ ≃ D,
T∘τΓ ≅ h∘J(S).
```

They retain their selected inverse maps. The shared graph can also accept a
whole internal Hom action directly; the h-based classifier specializes it to
the native action of h. This is the same construction used for the
identity-image extraction in Chapter 12.

<!-- evidence:NATIVE-COMMA-FAMILY-CLASSIFICATION -->

> **Formal status — mathematical development.** `NATIVE-COMMA-FAMILY-CLASSIFICATION`
> requires the indicated diagram comparison at the level of
> families. The window theorem takes its inputs directly.

Transposing h through K gives β:A⇒K∘D and then H_family=Q∘Arr(β). The global
native construction applies the same operations to p,q,τ. The actual
boundary-diagram isomorphism, followed by the original whole Q, now gives

```text
H_family ≅ H_native∘Γ.
```

Both sides use the current K,Q and their original selected objects. The
comparison is a whole natural isomorphism with inverse data; evaluation at a
parameter recovers its downstream point view. The Freyd-model specialization
retains the original model functor H_native. It adds no model contract.

<!-- evidence:WHOLE-HOMOLOGY-FAMILY-COMPARISON -->

> **Formal status — mathematical development.** `WHOLE-HOMOLOGY-FAMILY-COMPARISON`
> records the induced maps used on individual windows. To
> compare whole families one needs compatibility under all
> the specified changes.

## 31.5 Exactness At The Canonical Comparison

Consider a whole composable pair f:A⇒B and g:B⇒D, together with its native
zero-composition input. Applying the existing image and kernel functors gives
an actual canonical transformation

χ:Im(f)⇒K(g).

Exactness means ΩAlong(χ), with χ fixed. In particular, the witness includes
the inverse data for this comparison. It does not merely assert that two
endpoint objects happen to be isomorphic.

There are two useful operations on this interface. First, a whole exactness
family can be evaluated at a parameter. Second, an equivalence between actual
native zero inputs transports exactness to the canonical comparison at the
new input. The generic naturality of the canonical Im⇒Ker transformation
supplies the required compatibility. The caller is not asked to provide an
additional naturality square.

For the LES, this matters when comparing a whole family presentation with
the H arrows used by the CAS-facing model. Actual input maps and their
selected inverses reconcile the presentations. Target zero composition is
derived from the source input and the comparison; it is not a new premise.
Only after this categorical step are the complete arrow observations related
to the displayed matrices.

The concrete observation certificate therefore retains two pieces together:
the canonical exactness witness at a fixed native input X, and a path from
its complete observed arrow pair to the chosen displayed pair. Extending
that observation path leaves the Ω witness unchanged, including its inverse
slots. It does not authorize replacing X by another input without the
categorical comparison required above.

<!-- evidence:NATIVE-CANONICAL-EXACTNESS -->

> **Formal status — mathematical development.** `NATIVE-CANONICAL-EXACTNESS`
> uses canonical comparison as the criterion. Section 31.7
> identifies the precise exactness calculation on elements.

## 31.6 Constructing The Whole Connecting Transformation

Consider a short exact sequence of chain complexes, written degreewise as

0→Aₙ ─iₙ→ Bₙ ─pₙ→ Dₙ→0.

The differentials lower degree, and i and p commute with them. The formal
construction works with whole row families and their maps. Four consecutive
rows retain the neighboring boundary and cycle data needed by a homology
window. The whole kernel and cokernel structures, row exactness and normality
are explicit inputs.

Write Zᴰₙ=K(dᴰₙ) for the source cycle object. The native pullback needed to lift
cycles through pₙ is constructed using the same kernel functor:

Eₙ = K(dᴰₙ∘pₙ).

Its inclusion into Bₙ and the kernel mate give r:Eₙ→Zᴰₙ. In the whole-family
construction these are transformations. The upper short-exact row makes r
an epimorphic cover, through the actual coimage comparison and its retained
inverse. There is no choice of a section of pₙ.

Apply dᴮₙ to the inclusion Eₙ→Bₙ. Row commutation and the definition of Eₙ
show that the result is killed by pₙ₋₁. Exactness of the lower row and the
original kernel operation therefore produce a whole lift into Aₙ₋₁.
The next differential vanishes on this lift. Transposition into the original
cycle object and the original homology quotient give

θ:Eₙ⇒Hₙ₋₁(A).

The construction now makes two universal descents. First, θ kills the kernel
of r, so it descends to γ:Zᴰₙ⇒Hₙ₋₁(A). Second, γ kills the original source
boundary βᴰₙ, so it descends through qᴰₙ:Zᴰₙ⇒Hₙ(D). The result is the whole
connecting transformation

δₙ:Hₙ(D)⇒Hₙ₋₁(A).

Let ρ=qᴰₙ∘r. Its reconstruction is

δₙ∘ρ = θ.

The same cover proves uniqueness. Any whole transformation with this
reconstruction agrees with δₙ. A single descent along ρ is also compared
with the two-stage construction as a whole transformation. This gives a
useful computational characterization while keeping the source quotient
and all inverse choices visible.

Naturality has not been added after an elementwise construction. The lifts,
cover maps and descents were whole operations throughout. Their generic
functorial and natural action supplies the action of δ. A component δₙ[x]
is an observation of that transformation.

<!-- evidence:NATIVE-HOMOLOGY-CONNECTING -->

> **Formal status — mathematical development.** `NATIVE-HOMOLOGY-CONNECTING`
> describes the two descents for the categorical map. The
> abelian group calculation in Section 31.9 fixes the sign of
> the resulting representative.

## 31.7 Exact Homology Windows And Finite Assembly

The connecting transformation completes the five-term window

Hₙ(A) → Hₙ(B) → Hₙ(D) ─δₙ→ Hₙ₋₁(A) → Hₙ₋₁(B).

There are three interior exactness assertions: at Hₙ(B), at Hₙ(D), and at
Hₙ₋₁(A). Each concerns the canonical Im→Ker comparison for the actual
adjacent pair. The proofs construct the required kernel and cokernel zero
properties through whole lifts, quotient descents, additive differences and
cover cancellation. Normality then supplies invertibility of that fixed
comparison.

The proof strategy retains the actual maps. For example, an equality after
a quotient is established by the original quotient cancellation; an equality
after a cover is reflected through that same cover. An image or kernel is
not replaced by an unrelated isomorphic object merely because its endpoints
look appropriate. The resulting Ω evidence records the inverse data used
by consumers.

<!-- evidence:NATIVE-HOMOLOGY-WINDOW-EXACTNESS -->

> **Formal status — mathematical development.** `NATIVE-HOMOLOGY-WINDOW-EXACTNESS`
> relates the categorical positions to the element argument.
> The next calculation treats the middle position in detail.

### Shared Boundaries And Indexing

Finite assembly must share the boundary data between adjacent
steps. In particular a cycle used at the bottom of one square
must have the same differential when it occurs in the next.

There is a concrete test for exactness at $H_n(B)$. Let $z_B$
be a cycle whose image is $d_D(w_D)$. Lift $w_D$ along the
surjection in degree $n+1$ and call the lift $w_B$. The difference
$z_B-d_B(w_B)$ maps to zero. Exactness of the middle row now
supplies $z_A$ with

$$
z_B-i_n(z_A)=d_B(w_B).
$$

Apply the differential. The chain equations and the cycle
condition kill the right hand obstruction. Injectivity in degree
$n-1$ then gives $d_A(z_A)=0$. All three rows have been used.

<!-- evidence:HOMOLOGY-BOUNDED-ITERATOR -->

> **Formal status — checked.** `HOMOLOGY-BOUNDED-ITERATOR`.
> `LES.exact_at_HB` is this three-row construction.
> `LES.two_window_chain` combines two adjacent windows.
> To extend the comparison along an arbitrary complex, one
> must retain the shared endpoints and the hypotheses at every
> step.

## 31.8 The General Native Snake

The general snake construction starts with whole transformations

A ─a⇒ B ─b⇒ X ─c⇒ D, c∘b∘a=0.

Neither a monic nor c epic is assumed. These omissions matter: replacing A
by Im(a), or D by Im(c), would change the outer terms and require further
comparisons. The native input retains the original whole data.

The two universal operations define α:A⇒K(c) and γ:Q(a)⇒D, with
κ(c)∘α=b∘a and γ∘π(a)=c∘b. Now form E=K(γ∘π(a)), using the original
whole K. The map π(a) on E lifts to a cover ρ:E⇒K(γ). The map b on E lands
in K(c); passing through the original quotient of α gives θ:E⇒Q(α).

The image factorization and whole kernel lifts show that θ kills K(ρ).
Descent gives the snake connecting transformation

∂:K(γ)⇒Q(α), ∂∘ρ=θ.

The cover ρ proves uniqueness. The construction is again internal and
categorical: it uses whole maps, their native universal transpositions and
the same selected quotient. No family of hand-written naturality squares is
supplied to assemble ∂.

The other four arrows are the original K and Q actions on the two induced
diagram maps. They give

K(α) → K(b) → K(γ) ─∂→ Q(α) → Q(b) → Q(γ).

The four interior canonical Im→Ker comparisons are invertible. Their proofs
use the same E, ∂ and cover data, with additive difference representatives
and cancellation where required. All six terms remain in scope; the result
is not reduced to a short exact pair with monic a and epic c.

<!-- evidence:NATIVE-SNAKE-CONNECTING -->
<!-- evidence:NATIVE-SNAKE-SIX-TERM -->

> **Formal status — checked.** `NATIVE-SNAKE-CONNECTING` and
> `NATIVE-SNAKE-SIX-TERM`. For homomorphisms $a,b,c$ of abelian
> groups with $cba=0$, `Snake.well_defined` checks independence
> of the representative and `Snake.six_term_exact` checks the
> four interior positions. At $K(\gamma)$, for example, from
> $b(v)=b(a(u))$ take $v-a(u)$ in $K(b)$. This gives the required
> antecedent without changing the class of $v$.

## 31.9 Relating The Two Native Connecting Constructions

The LES was defined directly from its own whole window. The general snake
was defined from its own native triple. Their agreement is a mathematical
result between these two new constructions, not a compatibility test against
a former record-based implementation.

For a four-row homology window, use the block maps

a = [dᴮₙ₊₁,iₙ], b = dᴮₙ, c = ⟨dᴮₙ₋₁,pₙ₋₁⟩.

Thus a has source Bₙ₊₁⊕Aₙ and target Bₙ; c has target Bₙ₋₂⊕Dₙ₋₁.
The middle chain-zero and row-commutation laws give c∘b∘a=0. This constructs
an actual input to the general native snake without choosing new kernels or
cokernels.

Whole universal comparisons then identify its connecting endpoints. Write

R:K(γ)≃Hₙ(D), L:Q(α)≃Hₙ₋₁(A)

for the retained forward maps with their inverse data. The connecting-map
comparison is

δₙ∘R = L∘∂.

The sign is positive for these conventions. For a cycle $z_D$,
choose a lift $b$ with $p_n(b)=z_D$. The commutative square gives
$p_{n-1}(d_B b)=0$. Thus a representative $z_A$ for the boundary
has $i_{n-1}(z_A)=d_B b$. This is the same positive representative
seen by the snake. To lift this calculation to the equation of
whole transformations one must also supply the comparisons $R,L$
at the indicated boundaries.

<!-- evidence:NATIVE-SNAKE-LES-COMPARISON -->

> **Formal status — checked.** `NATIVE-SNAKE-LES-COMPARISON`.
> `LES.direct_delta_and_snake_agreement` takes the short exact
> rows and a commuting chain square in abelian groups. Its
> agreement on representatives fixes the sign. The four-row
> block argument explains the more general categorical question.

## 31.10 Native Models And Complete CAS Observations

Polynomial presentations make the universal constructions executable. A
presentation retains generators and a relation matrix. A raw morphism retains
its matrix and relation-preservation data. Equality of the induced quotient
maps has its own coefficient witness. A raw matrix can therefore be nonzero
while representing the zero arrow in the presented-module category.

The CAS layer computes kernels, quotients, homology and connecting data using
these representations. A retained categorical program records its algebraic
prerequisites and keeps the selected results. The formal layer has a different
role: it expresses the whole universal constructions and proves the
categorical statements about their actual maps.

To interpret these presentations in a Freyd model, one needs kernel and
cokernel adjunctions, normality and a zero object. A comparison of induced
quotient maps must include their endpoints. In particular, interpreting an
entire displayed sequence requires agreement on the middle object of
each adjacent pair. Matrix equations do not supply this agreement.

<!-- evidence:NATIVE-FREYD-MODEL -->

> **Checked integral example.** The nonsplitting calculation and the
> nonzero connecting class are formal results. The Freyd model and the
> assignment of the displayed matrices to its arrows are further inputs.

### What the three-row calculation establishes

Start with a three-row window of abelian groups satisfying the hypotheses
of `LES.exact_at_HB`. The conclusion gives exactness at the middle
homology. To apply it to a displayed pair, one must identify its maps
with the two induced maps. A proof for a longer window must also
account for the positions on both sides of the connecting map.

<!-- evidence:NATIVE-CAS-DISPLAYED-EXACTNESS -->

> **Checked equations and conditional exactness.** `IntRing.BasisChange`
> specifies the change of bases. `LES.exact_at_HB` concerns the supplied
> categorical window. The cited declarations leave the interpretation
> of a complete displayed CAS diagram open.

## 31.11 A Nonsplit Example With A Nonzero Connecting Map

<a id="homology-nonsplit-worked-example"></a>

Take R=ℚ[x] and S=R/(x), regarded as an R-module. Consider the complexes
supported in degrees one and zero:

A• = (R ─x→ R), B• = (R ─x→ R), D• = (S ─0→ S).

Multiplication by x gives i:A•→B•, and quotient projection gives p:B•→D•.
In each supported degree the row is

0→R ─x→ R→S→0.

The row is nonsplit. An R-linear map s:S→R must satisfy
x·s(1̄)=s(x·1̄)=0. Multiplication by x is injective on R, so s is zero.
It cannot be a section of the quotient projection. The connecting computation
therefore cannot rely on a chosen R-linear section.

The homology objects are

H₁(A)≃H₁(B)≃0, H₀(A)≃H₀(B)≃S,

H₁(D)≃S, H₀(D)≃S.

After simplifying the display, the nontrivial part is

0→S ─δ₁→ S ─0→ S ─id→ S→0, δ₁=id.

A representative explains the sign. Lift the class of r in H₁(D) to r in
B₁ and apply the differential, obtaining xr. This is i₀(r), so the
resulting class in H₀(A) is the class of r. Replacing r by r+xu changes
that result by the boundary xu. This calculation explains the universal
lift and descent; it does not choose a linear section S→R.

### Retaining The Actual Presentations

The raw matrices carry more information than the simplified display. The
differential of D is stored as [x] between presentations with relation [x].
It is zero as a quotient map. The returned connecting and induced matrices
are

δ₁=[1], H₀(i)=[x], H₀(p)=[1].

The selected H₀(D) has one generator and relation matrix [x x]. The cokernel
construction retains both the original relation and the incoming image.
Although those columns generate the same submodule as [x], the result is
not silently replaced by a smaller presentation. Neighboring windows and
formal observations continue to use that selected object.

For example, H₀(i)∘δ₁ has raw matrix [x], while the target H₀(B) has relation
matrix ρ=[x]. The coefficient matrix [1] witnesses

ρ[1]=[x]=[x][1]−[0].

Reifying this coefficient witness supplies the corresponding quotient-map
equation. A raw nonzero matrix and a zero arrow are compatible statements
because they refer to different levels of the representation.

### What A Complete Sequence Certificate Would Require

With three complexes in degrees $-1,0,1,2$ there are twelve
degreewise homology objects. To compare a displayed segment
with the categorical construction one must also identify its
arrows. Here are the interior positions for the eight-term
segment with successive connecting maps.

| Position | Required exactness |
| --- | --- |
| $H_1(A)$ | Target of the degree-two window |
| $H_1(B)$ | Middle of the degree-one window |
| $H_1(D)$ | Source of the degree-one window |
| $H_0(A)$ | Target of the degree-one window |
| $H_0(B)$ | Middle of the degree-zero window |
| $H_0(D)$ | Source of the degree-zero window |

Sharing the labels of the two occurrences of an object is
insufficient. The representation maps must compare the two
arrows there in the same coordinates. The categorical window
argument applies once those comparisons have been supplied.

What does a change of basis establish? Given a matrix $M$, the witnesses
are $U,U^{-1},V,V^{-1}$. Four equations check the inverses and the fifth
checks $UMV=D$. With identity changes every matrix is equivalent to
itself. In particular $\mathrm{diag}(2,3)$ satisfies the equations, even
though $2$ does not divide $3$.

The stronger Smith check verifies the shapes, the diagonal with zeros
after the nonzero prefix, the choice of associates and the witnesses
$d_{i+1}=q_i d_i$. The reported rank counts this prefix. A linear
lifting equation is a separate obligation.

> **Formal status — checked.** The tactic `cas_basis_change` supplies
> the five equations of `IntRing.BasisChange` or `F2Poly.BasisChange`.
> For concrete inputs `verifySmithWitness` checks the additional
> predicates. The integral nonsplitting and nonzero boundary arguments
> have their own proofs `IntRing.bockstein_nonsplit` and
> `IntRing.bockstein_delta_nonzero`.

## 31.12 Computation, Qualifications, And Further Work

Three distinct assertions have appeared. A certificate can prove
a matrix equation. A window argument can establish categorical
exactness. An interpretation can show that the first calculation
implements the second at the displayed endpoints. No single
change-of-basis equation supplies that interpretation.

This is also the point of computing with the whole maps. Once a
comparison is available in the required profile we can specialize
it to a parameter and ask for its further actions. To do so for
an arbitrary family of complexes requires the categorical input
of Sections 31.1–31.9. Neither the finite examples nor the
representative argument alone constructs a theory of unbounded
derived categories.

The operation-and-prerequisite architecture has affinities with
[CAP](#ref-cap-project) and the separation of categorical algorithms from
ring computations in [homalg](#ref-homalg-meta). The relevant distinctions
between constructive computation, image completion and theorem proving also
appear in Posur's [constructive methods](#ref-posur-methods),
[image completion](#ref-posur-images), and
[free Abelian categories for theorem proving](#ref-posur-free-abelian).
These references provide context; the qualified native constructions and
the explicit model contracts described above determine the present interface.
