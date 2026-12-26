<a id="chapter-29"></a>

# 29. Simplexes From Dependent Homs

A directed edge has two vertices and one arrow. A directed triangle adds three
edges and a comparison between a composite edge and a direct one. A
tetrahedron adds four triangles and a cell relating their comparison data. The
pattern continues, but its usual description becomes increasingly
combinatorial: every new dimension carries many faces, and those faces must
agree on all of their shared lower faces.

Functorial type theory offers another description. Begin with a category
$C$. Choose an object, then an outgoing arrow, then an outgoing arrow in the
category of outgoing arrows, and continue. Each new choice is made in a
category whose objects already contain the entire previous boundary. Its
arrows contain a base arrow together with a dependent arrow above transport.
The next hom action therefore supplies the next coherence without asking for
a separately written coherence record.

This chapter relates that native dependent presentation to the familiar
combinatorics of standard simplexes. Injective monotone maps give a computing
category of faces. Finite ordinals explain their combinatorics, while directed
joins provide the formal source shapes. Representables give standard
semisimplices. Iterated outgoing
paths give the native dependent cells. Finally, a structural recursion builds
one canonical dependent simplex inside every $\Delta[n]$ and maps it along
every functor $\Delta[n]\to C$.

The constructions are deliberately semisimplicial: faces are present,
degeneracies are not. The canonical ordinal construction computes one chosen
simplex and its nonempty face observations in variable dimension. A further
construction now gives whole native simplex categories and comparison maps
with selected geometric mapping categories. Their transformation profile and
structural assumptions are part of the theorem; they do not identify ordinary
ordinal diagrams with arbitrary filled dependent simplexes.

## 29.1 The Shape Before The Coordinates

Write $\Delta_{\mathrm{ord}}[n]$ for the finite ordinal category

$$
0\longrightarrow 1\longrightarrow\cdots\longrightarrow n,
\tag{29.1}
$$

including the unique composite arrow $i\to j$ whenever $i\leq j$. A functor
$H:\Delta_{\mathrm{ord}}[n]\to C$ is the conventional categorical presentation of an
$n$-simplex in $C$. At dimension two it selects three vertices, the three
arrows

$$
p_{01}:x_0\to x_1,
\qquad
p_{12}:x_1\to x_2,
\qquad
p_{02}:x_0\to x_2,
\tag{29.2}
$$

with $p_{12}\circ p_{01}=p_{02}$ under the ordinary ordinal interpretation: a
public strict functor preserves that composite exactly. At dimension three,
the four restrictions of $H$ to three vertices are its triangular faces.

A general dependent triangle can instead retain a nonidentity filler. Such a
filler is not the compositor of a non-strict public functor. The native
join-built shapes below retain their selected cross action; their full
identification with ordinary ordinals or another chosen simplex doctrine
requires its own mapping/universality qualification.

There are already three distinct notions in this paragraph.

- The category $\Delta_{\mathrm{ord}}[n]$ is the *ordinary ordinal shape*.
- The representable $\operatorname{Hom}(-,[n])$ on the category of injective
  ordinal maps is the *standard semisimplex*.
- The data obtained by repeatedly entering an outgoing-path category is the
  *dependent simplex*.

The first is a finite source category. The second records how all smaller
faces enter that source. The third is a native normal form for the data seen
inside a target. The value of the construction below is not that these three
expressions can be printed. It is that their face and higher-cell operations
are owned by functors already present in the theory.

For the native formulas below, write $\Delta[n]$ for the repository's
selected join-built source. Its recursion has the familiar ordinal form,
but no identification of all its higher structure with
$\Delta_{\mathrm{ord}}[n]$ is being asserted:

$$
\Delta[0]\equiv\mathbf 1,
\qquad
\Delta[n+1]\equiv\Delta[n]\star\mathbf 1.
\tag{29.3}
$$

The new terminal vertex receives one arrow from every old vertex. Thus
joining with $\mathbf 1$ adds exactly the new final vertex and all arrows that
point toward it. The construction is directed: it does not add inverse arrows
from the new vertex back into the old ordinal.

## 29.2 Faces Form A Computing Category

Use the augmented cardinal convention. The natural number $m$ represents the
finite ordinal with $m$ vertices, so zero is the empty ordinal, one is a
vertex, two is an edge, and three is a triangle. An injective monotone map from
the $p$-vertex ordinal to the $n$-vertex ordinal can be encoded by a word of
length $n$: at each target position, either skip that position or keep it.

The structural constructors have the form

$$
\begin{aligned}
\mathsf{skip}&:\mathsf{Face}(p,n)
  \longrightarrow\mathsf{Face}(p,n+1),\\
\mathsf{keep}&:\mathsf{Face}(p,n)
  \longrightarrow\mathsf{Face}(p+1,n+1).
\end{aligned}
\tag{29.4}
$$

The all-keep word is identity. Composition substitutes one word into the kept
positions of another. Its four skip/keep cases are ordinary structural
recursion, so closed faces compute rather than requiring a theorem for every
pair of dimensions.

These codes are classified as sets before becoming public face maps. The
classification removes unwanted higher ambiguity in the combinatorial index,
while restricted recursion preserves computation on visible constructors.
They form the homs of the internal augmented semi-simplex category
$\Delta_+^{\mathrm{inj}}$:

$$
\operatorname{Obj}(\Delta_+^{\mathrm{inj}})=\mathbb N,
\qquad
\operatorname{Hom}(p,n)=\mathsf{Path}(\mathsf{Face}(p,n)).
\tag{29.5}
$$

Identity and composition are the identity and composition of face codes. The
homs are locally discrete, but the enclosing category remains an ordinary
internal category, so functors and transfors on it use the generic iterable
action calculus.

The standard $n$-simplex is now Yoneda:

$$
\boldsymbol\Delta[n]
  :=\operatorname{Hom}_{\Delta_+^{\mathrm{inj}}}(-,n+1).
\tag{29.6}
$$

The shift by one converts from dimension to vertex count. Evaluating
$\boldsymbol\Delta[n]$ at a $p$-vertex ordinal returns the code of a
$p$-vertex face of $[n]$. Restriction is composition of face codes. A
groupoid-valued semisimplicial diagram is consequently a functor

$$
X:(\Delta_+^{\mathrm{inj}})^{\mathrm{op}}\longrightarrow\mathbf{Grpd},
\tag{29.7}
$$

and postcomposition with the path-category operation realizes all its levels
and face maps as a Cat-valued presheaf. Because realization is one whole
postcomposition functor, arrows between diagrams and their higher action are
retained as well.

<!-- evidence:SEMISIMPLICIAL-FACE-SUBSTRATE -->

> **Formal status — checked.** Evidence
> `SEMISIMPLICIAL-FACE-SUBSTRATE`. Skip/keep face codes, their composition,
> the augmented injective index category, join-built ordinal shapes, Yoneda
> standard semisimplices, and whole groupoid-to-Cat diagram realization are
> active. No degeneracy maps or full simplex category are asserted.

## 29.3 A Simplex Is An Iterated Outgoing Path

The combinatorial index says which face is selected. It does not yet explain
why a higher simplex should have the right dependent boundary. That
explanation begins with the outgoing-arrow category from Chapter 5:

$$
\operatorname{PathOut}_C(x)
  =\sum_{y:C}\operatorname{Hom}_C(x,y).
\tag{29.8}
$$

An object is an endpoint $y$ and an arrow $p:x\to y$. An arrow between
$(y,p)$ and $(z,q)$ contains an arrow $r:y\to z$ together with a cell from
$r\circ p$ to $q$. Thus one step into `PathOut` adds a vertex, the edge from
the fixed source, and the comparison that makes the resulting triangle
coherent.

This observation can be iterated. Put

$$
S_0(C):=C.
\tag{29.9}
$$

After choosing a flag $s_k\in\operatorname{Obj}(S_k)$, define

$$
S_{k+1}(C;s_0,\ldots,s_k)
  :=\operatorname{PathOut}_{S_k}(s_k).
\tag{29.10}
$$

A zero-simplex is an object $x_0$ of $C$. A one-simplex is an object
$e_{01}=(x_1,p_{01})$ of $\operatorname{PathOut}_C(x_0)$. A two-simplex is
an object $t_{012}$ of
$\operatorname{PathOut}_{\operatorname{PathOut}_C(x_0)}(e_{01})$.
Unpacked readably, it contains an edge $p_{02}$ and an arrow from $e_{01}$ to
$e_{02}$; the latter contains $p_{12}$ and a two-cell

$$
\alpha_{012}:p_{12}\circ p_{01}\Longrightarrow p_{02}.
\tag{29.11}
$$

No triangle record has been introduced. Equation (29.11) is the dependent
fibre component of an arrow in a Sigma total.

The generic calculation is worth stating. Let
$E:K\to\mathsf{Cat}_{\mathrm{cart}}$, fix $(x,u)$ and $(y,v)$, and put
$I=\operatorname{Hom}_K(x,y)$. The identity dependent-Hom presheaf
$H:T(I)\to\mathsf{Cat}_{\mathrm{cart}}$ has value
$H[p]=\operatorname{Hom}_{E[y]}(E[p](u),v)$. The native category formula is

$$
\operatorname{Hom}_{\sum E}((x,u),(y,v))
=O\!\left(\sum_{O(I)}O_{\mathrm{fib}}(H)\right).
\tag{29.12}
$$

Here $T$ reverses dimension 1 and $O$ every positive dimension, as in
Chapter 14. Its objects are the familiar pairs
$(p,\alpha:E[p](u)\to v)$. The two dualities retain the correct higher
arrows; an ordinary undualized sum of these values would not specify them.

The fibre value is precisely a dependent hom. Specializing $E$ to the
representable family $\operatorname{Hom}_C(x_0,-)$ gives (29.11). Nesting
this hom slice beneath the next outgoing-path Sigma gives tetrahedra, then
higher simplexes. The recursion is therefore semantic before it is coded:
every stage is built from the existing `Hom`, dependent `Sigma`, and
dependent-hom owners.

With both total endpoints fixed, (29.12) projects $(p,\alpha)$ to $p$ and,
through covariant fibre action, to $E[p]{(u)}$ in the already fixed fibre
$E(y)$. The latter is internal transport, not the independently varying
simplex target supplied by the outer `PathOut` Sigma in (29.8).

## 29.4 Why A Tetrahedron Has Four Surfaces

An ordinary globular arrow has two endpoints, whereas a tetrahedron has four
faces. The recursive triangle category supplies the difference through two
nested fibrations.

Write

$$
S_1=\operatorname{PathOut}_C(x_0),
\qquad
S_2=\operatorname{PathOut}_{S_1}(e_{01}).
$$

For a visible $e_{01}=(x_1,p_{01})$, a triangle in $S_2$ has the nested form

$$
t_{012}=(e_{02},q_{012}),
\qquad
e_{02}=(x_2,p_{02}),
\qquad
q_{012}=(p_{12},\alpha_{012}).
$$

The outer pair remembers the target edge $e_{02}$. The inner Hom-of-Sigma pair
remembers the base edge $e_{12}=(x_2,p_{12})$ and comparison $\alpha_{012}$.

Now take two triangles $t_{012},t_{013}\in S_2$. An arrow

$$
\Theta:t_{012}\longrightarrow t_{013}
\tag{29.13}
$$

is the volume of the tetrahedron $0123$. Its ordinary source and target are
the faces $012$ and $013$. Two whole line projections provide the remaining
faces:

$$
\begin{aligned}
d_{02}(t_{01i})&=e_{0i},
&d_{02}[\Theta]&=t_{023},\\
d_{12}(t_{01i})&=e_{1i},
&d_{12}[\Theta]&=t_{123}.
\end{aligned}
$$

The first is the target projection of the outer `PathOut` Sigma. The second
uses the base-arrow projection of the inner Hom-of-Sigma, whose dependent
fibre is organized by `homd_int`. Pairing them gives one whole boundary
functor. Their shared vertices and edges are consequently preserved by
ordinary functor action rather than imposed by a hand-written boundary
equation.

An ordinary functor $F:C\to D$ maps the whole recursive triangle category by
iterated `PathOut` action. Within its fixed-endpoint Hom-of-Sigma slice, the
displayed part is mapped by the existing internal dependent action: the base
cell is retained while the fibre cell is sent through the next displayed hom
action. Applying the hom action once more remains meaningful. This is the same
iteration that produced the laxity witness of Chapter 28; here its geometric
reading is a higher simplex.

<!-- evidence:DEPENDENT-SIMPLEX-INTERNAL-ACTION -->

> **Formal status — checked.** Evidence
> `DEPENDENT-SIMPLEX-INTERNAL-ACTION`. The fixed-endpoint dependent hom is the
> active hom of a Sigma total and retains its base/transport observations. The
> recursive `PathOut` triangle category has whole target-line and base-line
> projections whose hom actions expose faces $023$ and $123$. A visible
> tetrahedral constructor computes through the existing displayed internal
> action, and one further hom action is retained. No standalone tetrahedron
> filler or coherence record is added.

## 29.5 Codes Without A Second Semantics

Equations (29.9)-(29.10) are dependent in a strong sense: the category at the
next stage depends on the previously selected object. Ordinary recursion into
a fixed codomain cannot store that changing type directly. An internal code
is useful here, but only if it remembers the native category rather than
interpreting a parallel syntax of cells.

The intrinsic code has two constructors. Its zero case is indexed by $C$.
Its successor stores an existing code indexed by $K$ and a flag
$x\in\operatorname{Obj}(K)$, and is indexed by
$\operatorname{PathOut}_K(x)$. Schematically,

$$
\begin{aligned}
\mathsf{zero}_C
  &: \mathsf{Code}(C,0;C),\\
\mathsf{step}(c,x)
  &: \mathsf{Code}(C,n+1;\operatorname{PathOut}_K(x))
     \quad(c:\mathsf{Code}(C,n;K)).
\end{aligned}
\tag{29.14}
$$

The semicolon records the already-decoded category. Public code packaging may
hide $K$, but decoding merely projects that index. It does not traverse a
syntax tree and rebuild `Hom`, `Sigma`, or `PathOut`. This makes the code an
internal witness to the changing boundary, not a second definition of what a
simplex means.

Faces recurse simultaneously on the flagged code and the skip/keep word.
There are three structural situations.

1. Skipping the newest vertex selects a face of the fixed flag and returns a
   constant whole functor.
2. Keeping the newest vertex after skipping its predecessor selects the
   corresponding face through the first projection of `PathOut`.
3. Keeping both newest vertices maps the whole outgoing path by the recursively
   selected lower face functor.

The third case is where higher action matters: a face is not only a function
on stored points, but a functor on the outgoing-path category. The result
retains its own hom action. Direct and sequential face presentations are not
globally collapsed to one judgmental normal form; the structural recursion
provides the selected whole observation. The focused edge-zero-two followed
by vertex-one comparison does compute to the direct whole face; this
particular observation is not a general composition theorem for face codes.

## 29.6 The Ordinal Source Grows By A Transformation

The code recursion describes arbitrary flags. To compare it with the standard
ordinal, one needs a canonical flag in every $\Delta[n]$. The directed join
equation (29.3) supplies the first step. Extend the identity of the old
ordinal across
$\Delta[n]\star\mathbf 1$. The old observed outgoing-path map and the
primitive join outgoing-path map are related by one whole transformation.

Suppose a nonzero stage has already produced:

$$
d,\qquad F,G:K\longrightarrow B,
\qquad\epsilon:F\Longrightarrow G.
\tag{29.15}
$$

For a selected old source $s\in\operatorname{Obj}(K)$, the new code and source
are

$$
d':=\mathsf{step}(d,F(s)),
\qquad
s':=(G(s),\epsilon_s).
\tag{29.16}
$$

The second expression is an object of
$\operatorname{PathOut}_B(F(s))$: its endpoint is $G(s)$ and its outgoing
arrow is the component of the whole transformation. For the next flag, lift
$\epsilon$ through `PathOut`. The lift is again a whole transformation, so its
component supplies the next cell and its hom action remains available.

The first stage uses the identity-join comparison. Every later stage repeats
the same `PathOut` lift. This makes (29.16) a structural successor, not a table
with separate clauses for triangles, tetrahedra, and four-simplexes.

## 29.7 The Four-Simplex As A Decisive Finite Test

Dimension four is the first compact test that combines the recursive source,
a genuinely higher component, every coface, arbitrary target mapping, and a
retained next action. Beginning with the canonical source edge and triangle,
the join comparison is lifted three times:

$$
\begin{aligned}
\epsilon_1&:=\text{identity-join outgoing-path comparison},\\
\epsilon_2&:=\operatorname{PathOutLift}(\epsilon_1,e_{01}),\\
\epsilon_3&:=\operatorname{PathOutLift}(\epsilon_2,t_{012}),\\
\omega_{01234}&:=(\epsilon_3)_{s_{0123}}.
\end{aligned}
\tag{29.17}
$$

The component $\omega_{01234}$ is the fourth-level cell. Pairing it with its
endpoint constructs an object of the existing native four-simplex classifier;
it is not supplied as an opaque filler.

For every functor

$$
H:\Delta[4]\longrightarrow C,
\tag{29.18}
$$

the existing mapped-code action sends this single source to a dependent
four-simplex in $C$. The five skip-one-vertex codes expose its tetrahedral
faces

$$
0123,\qquad 0124,\qquad 0134,\qquad 0234,\qquad 1234.
\tag{29.19}
$$

Native Sigma projections separately expose the source, target, base
tetrahedron, and readable dependent top component. These two views have the
same intended geometry, but they retain different construction histories.
The development does not force every code-selected face to be judgmentally
equal to every native projection.

The same construction is checked for an arbitrary target category, a selected
computationally strict target map, and an exact path-category target. A wrong
recursive source is rejected, the top cell is not identified with an
arbitrary replacement, and the next action of $\epsilon_3$ remains available.

<!-- evidence:ORDINAL-DEPENDENT-FOUR-SIMPLEX -->

> **Formal status — checked.** Evidence
> `ORDINAL-DEPENDENT-FOUR-SIMPLEX`. One canonical four-simplex is constructed
> from the generic join comparison and repeated whole `PathOut` lift. It maps
> under every $H:\Delta[4]\to C$, exposes all five cofaces, passes strict and
> path-valued profile checks, remains noncollapsed, and retains one higher
> action.

## 29.8 The Variable-Dimensional Theorem

The finite calculation is not the definition. It validates the structural
successor that Nat recursion can iterate. Let

$$
\mathsf{Obs}(C,n)
  :=\sum_{c:\mathsf{DependentSimplexCode}(C,n)}
      \operatorname{Obj}(\operatorname{decode}(c)).
\tag{29.20}
$$

This is the present object package called `DependentSimplexObservation`. It
contains both the intrinsic boundary code and one object of its native decoded
category.

<!-- evidence:ORDINAL-DEPENDENT-SIMPLEX-RECURSION -->

> **Formal status — checked.** **Theorem 29.1 (the variable-dimensional ordinal
> dependent simplex).** Evidence `ORDINAL-DEPENDENT-SIMPLEX-RECURSION`. For
> every natural number $n$ there is a canonical
> $s_n\in\mathsf{Obs}(\Delta[n],n)$ computed by Nat recursion and the
> structural successor (29.16). Every $H:\Delta[n]\to C$ induces a canonical
> observation $H_*(s_n)\in\mathsf{Obs}(C,n)$. Every nonempty injective face
> code has a whole face observation. Base and successor computations,
> selected source objects through dimensions zero to four, wrong-index
> rejection, noncollapse of the successor cell, and one generic next action
> are checked.

The theorem is uniform in $n$, but its validation claim is deliberately
finite where readability matters. The source and successor are genuinely
variable-dimensional; the explicit zero-through-four checks show that the
recursor reaches the existing native classifiers and the expected finite
geometry. They are not an induction theorem identifying the new source
judgmentally with every earlier hand-written presentation.

The theorem also separates construction from observation. The canonical
source lives once in $\Delta[n]$. Mapping it by $H$ uses the generic mapped
decoder; it does not reconstruct the source in $C$. Face restriction then
uses the generic code action. Thus source recursion, target mapping, and face
selection are three composable whole operations.

## 29.9 Comparison With Other Recursive Presentations

Semisimplicial types are a well-known stress test for dependent type theory.
The boundary of an $(n+1)$-simplex depends on all lower dimensions, and the
coherence needed at the next stage depends on that boundary. Different
approaches make different parts of this dependency primitive.

Kolomatskaia and Shulman's displayed type theory presents semisimplicial types
through a compact displayed or cone interface
[12](#ref-kolomatskaia-shulman-sst). Herbelin and Ramachandra reconstruct the
frame, restriction, and coherence dependencies through iterated parametricity,
first for semisimplicial and semicubical sets and then in an indexed very
dependent formulation
[13](#ref-herbelin-ramachandra-parametricity),
[14](#ref-herbelin-ramachandra-very-dependent). These comparisons clarify why
neither an ordinary fixed-codomain Nat recursor nor a flat record of faces is
sufficient.

The emdash construction chooses another ownership boundary. Categories and
category-valued families are already internal types. `PathOut` is already a
Sigma of a representable. A hom in that Sigma already exposes a dependent
hom. Whole functor and transfor action already iterate. The semantic simplex
is therefore built from these owners directly. The code layer is introduced
only to internalize the changing native category in variable dimension.

This does not make the external combinatorics disappear. Face codes remain
the clean way to name arbitrary restrictions, and the semi-simplex category
organizes them globally. Nor does it prove that every other presentation is
equivalent. It shows a computational bridge at a precise point: the same
simplex can be observed combinatorially by injective faces and natively as an
iterated dependent outgoing path.

## 29.10 Whole Native And Geometric Nerves

The ordinary-ordinal statement must still be qualified:

$$
\operatorname{Functor}_{\mathrm{cat}}(\Delta_{\mathrm{ord}}[n],C)
\simeq
\mathsf{DependentSimplex}_{\mathrm{cat}}(C,n).
\tag{29.21}
$$

Equation (29.21) is not established with its displayed ordinary mapping
category. A strict functor from an ordinary ordinal cannot classify arbitrary
nonidentity dependent-triangle fillers merely by a change of notation. The
`DependentSimplexObservation(C,n)` in (29.20) remains its earlier groupoid-valued
object total. The whole construction below has its own category and geometric
shape; it does not silently change that observation type.

### The selected mapping profile

Write $\mathcal M(S,C)$ for the selected oplax mapping category
`Functor_oplax_cat S C`. Its objects are strict functors, with the declared
oplax transformation profile. Let $J_n$ be `native_join_simplex_shape n` and
let $\mathcal S_n(C)$ be `native_simplex_cat C n`. The native categories are
constructed by internal recursion of whole category-valued coefficients,
using dependent totals and outgoing-path data. The geometric shapes are
constructed separately by the selected join operation.

There are whole functors

$$
\mathcal S_n(C)
\underset{\mathrm{decode}_n}{\overset{\mathrm{encode}_n}{\rightleftarrows}}
\mathcal M(J_n,C),
\tag{29.22}
$$

with internal whole-functor comparisons

$$
\mathrm{decode}_n\circ\mathrm{encode}_n
=\operatorname{id}_{\mathcal S_n(C)},
\qquad
\mathrm{encode}_n\circ\mathrm{decode}_n
=\operatorname{id}_{\mathcal M(J_n,C)}.
\tag{29.23}
$$

Here $n$ is an internal natural-number parameter. The maps retain their
actual inverse data; the inverse is not merely asserted to exist. The
comparison includes the zero-dimensional case and the whole action on maps,
not only the objects of a finite list of dimensions.

These results are relative to selected structural interfaces. Native-arrow
reconstruction has a generic eta contract. The geometric tensor has both
closures with their whole beta/eta laws. Terminal join has a coherent
coslice-universality interface. Whole nerve families and their parameter
actions have declared internalization interfaces. For the chosen strictly
natural comparison, the inverse core assembles its pointwise inverse data
into a whole inverse. The recursive maps, face comparisons and final inverse packages are derived using those
interfaces. The theorem is not a derivation of every interface from the
lowest Sigma/Hom rules.

The comparison functors take the native or geometric data themselves. They
do not require the caller to attach a separate collection of boundary-equality
proofs to each cell. Equality evidence belongs to the comparison theorem and
its inverse package. This remains distinct from a claim that every raw
presentation has the same literal runtime normal form.

### Whole families on the face indices

The augmented index $\mathcal D=\mathsf{SemiDeltaPlus}_{\mathrm{cat}}$ counts
vertices. At index zero the native level is terminal and the geometric shape
is empty. At index $n+1$ the native level is $\mathcal S_n(C)$ and the
geometric shape is $J_n$. This is the same dimension-to-vertex offset used
earlier in the chapter.

The whole native and geometric families have types

$$
N_\triangle(C),G_\triangle(C):
T(\mathcal D)\longrightarrow\mathsf{Cat}_{\mathrm{cart}},
\tag{29.24}
$$

where $T$ is the dimension-one opposite from Chapter 14. Both families
interpret the same face codes. Their comparison respects complete index Hom
action, identities, composition and the empty augmentation. It is not just
a collection of unrelated levelwise equivalences.

There is a parallel cubical result. Let
$\mathcal Q=\mathsf{SemiCubePlus}_{\mathrm{cat}}$ and let $Q_n$ be
`nerve_geometric_shape_cat n`: terminal in degree zero, and the selected
fixed-bracketing tensor cube in positive degrees. The geometric level is
$\mathcal M(Q_n,C)$, and its native counterpart is
`CubicalLevel_cat C n`. Whole encoder and decoder maps give both inverse laws
and respect the existing cube face words, with coordinate order retained.
The resulting semicubical families have the form (29.24) with $\mathcal Q$
in place of $\mathcal D$.

The parameter $C$ is also internal. For either face index $\mathcal I$, write

$$
\mathcal F_{\mathcal I}
=\operatorname{Cart}\bigl(T(\mathcal I),
                         \mathsf{Cat}_{\mathrm{cart}}\bigr).
\tag{29.25}
$$

The native and geometric assignments are whole functors
$N_{\mathcal I},G_{\mathcal I}:\mathsf{Cat}_{\mathrm{cart}}\to\mathcal F_{\mathcal I}$. Their comparison is packaged with whole
inverse data in the corresponding functor category. The Cartesian parameter
profile is essential: it does not admit an arbitrary lax transformation
between coefficient maps as a strict parameter transformation. It does not,
however, truncate $C$; $C$ remains an arbitrary strict omega-category.

<!-- evidence:NATIVE-NERVE-FACE-COMPARISON -->
<!-- evidence:SIMPLICIAL-CUBICAL-DEGENERACY-KAN -->

> **Formal status — checked.**
> **Theorem 29.2 (simplicial/cubical nerves, codegeneracies, and Kan vs. directed horns).**
> Evidence `NATIVE-NERVE-FACE-COMPARISON` and `SIMPLICIAL-CUBICAL-DEGENERACY-KAN`.
> In `endash` (`Cat.Simplicial` and `Cat.Cubical`), injective face categories
> (`Simplicial.DeltaInjCat1`, `Cubical.SemiCubeCat1`), tetrahedron 4-face
> projections (`Simplicial.tetrahedron_all_four_faces`), inner-face nerve
> composition (`Simplicial.nerve_inner_face_composes`), simplicial and cubical
> codegeneracies satisfying the cosimplicial/cocubical identity triangles
> (`Simplicial.intervalCodegS0`, `Simplicial.interval_codeg_coface_triangles`,
> `Cubical.cubeCodeg2_0`, `Cubical.cubeCodeg2_1`,
> `Cubical.cube_codeg_coface_triangles`), mixed-variance `homdc`
> (`Cubical.homdc_representable_beta`), and the groupoidal 2D Kan open-box
> filler (`Cubical.grpd_open_square_hcomp2`) contrasted with directed open-horn
> non-filling (`Cubical.directed_open_horn_unfillable`) are all proved with
> `0` axioms.

### Full Simplicial $\Delta$, Street-Oriental `PathOut` Lax Nerves, All-$n$ Segal Spines, and Thin 2-Complicial $(\infty, 2)$-Spaces

Building on the semi-simplicial recursion above, `HigherCategory.SimplicialLaxNerve`,
`HigherCategory.SegalSpaces`, and `HigherCategory.AllNSegalAndComplicial` close the
full-$\Delta$ degeneracy, all-$n$ Segal/Rezk $(\infty, 1)$ spine equivalence, and
thin 2-complicial $(\infty, 2)$ nerve characterization with `0` axioms:

1. **Full simplicial category `DeltaCat1` (the simplicial indexing part of `NF-4S`).**
   The family `HigherCategory.SimplexMapCode p n` classifies all
   order-preserving maps $[p] \to [n]$ (both injective faces and surjective
   degeneracies), packaged as `HigherCategory.DeltaCat1 : Cat1` with elementary
   cofaces `HigherCategory.deltaCoface`, elementary codegeneracies
   `HigherCategory.deltaCodeg`, cosimplicial cancellation identities by `rfl`
   (`HigherCategory.cosimplicial_codeg_coface_1_01`), and monotone separation
   `HigherCategory.mono11_const0_ne_id`.
2. **Degenerate `PathOut` simplices, `Nat`-indexed `iteratedPathOutTotal`, and synthetic Street-oriental lax $\omega$-functors.**
   Iterated outgoing-arrow categories `HigherCategory.S1Cat`, `HigherCategory.S2Cat`,
   `HigherCategory.S3Cat`, and recursive `HigherCategory.iteratedPathOutTotal` carry
   native degeneracy operators (`HigherCategory.simplex1Degen0`,
   `HigherCategory.simplex2Degen0`, `HigherCategory.simplex2Degen1`,
   `HigherCategory.iteratedPathOutDegPair`) via `reflOut` / `idCat`. Mapping into this
   tower yields `HigherCategory.StreetNormalLaxFunctor` and
   `HigherCategory.StreetLaxFunctor`, where 2-cell compositors emerge directly as
   `S2Cat` triangle fillers (`HigherCategory.thresholdLoopLoop_emergent_compositor_eq`
   by `rfl`, while `HigherCategory.threshold_refutes_strict_composition` refutes
   strict functoriality).
3. **All-$n$ (`∀ n : Nat`) Segal & Rezk Complete Segal $(\infty, 1)$-spaces and stratified thin 2-complicial $(\infty, 2)$-spaces (`HigherCategory.SegalSpaces`, `HigherCategory.AllNSegalAndComplicial`).**
   Over full simplicial groupoid spaces $\Delta^{\mathrm{op}} \to \mathsf{Grpd}(0)$
   (`HigherCategory.FullSimplicialSpace`), recursive $n$-edge Segal spines
   `HigherCategory.SegalSpineN` and `HigherCategory.segalSpineMapN` lift the degree-2
   Segal condition `HigherCategory.IsSegalSpace` and Rezk completeness
   `HigherCategory.IsCompleteSegalSpace` to **all $n : \mathsf{Nat}$**
   (`HigherCategory.IsAllNSegalSpace`, `HigherCategory.IsCompleteAllNSegalSpace`):
   every untruncated $G : \mathsf{Grpd}(0)$—including HoTT `Circle`—induces a Complete
   All-$n$ Segal $\infty$-groupoid (`HigherCategory.fullPathSpace_isCompleteAllNSegalSpace`,
   `HigherCategory.circle_isCompleteAllNSegalSpace`), every locally-set 1-category
   nerve `HigherCategory.fullCat1Nerve` satisfies `IsAllNSegalSpace` across all
   $n : \mathsf{Nat}$ (`HigherCategory.fullCat1Nerve_isAllNSegalSpace`, with
   `WalkingArrow` complete via `HigherCategory.fullWalkingArrowNerve_isCompleteAllNSegalSpace`
   and non-univalent `IndiscreteBool` separated by
   `HigherCategory.fullIndiscreteBoolNerve_not_completeAllNSegal`), and 2-categorical
   Duskin nerves (`HigherCategory.Bool2CellStrict2Cat`) refute 1-Segal collapse
   (`HigherCategory.bool2CellNerve_not_segal`, `HigherCategory.fullBool2CellSpace_not_allNSegal`)
   while **positively inhabiting** stratified `HigherCategory.Thin2ComplicialSpace`
   under invertible/identity thin marking (`HigherCategory.strict2CatToThin2Complicial`,
   `HigherCategory.bool2CellThin2Complicial`), whereas coarse all-thin marking violates
   thin-horn uniqueness (`HigherCategory.bool2CellCoarseAllThin_not_complicial`).
   Furthermore, `HigherCategory.BiclosedGrayAndComplicialBicat` extends Duskin nerve
   adequacy from strict 2-categories to **every locally-set weak bicategory**
   `B : Bicat` (`HigherCategory.bicatDuskinSpace2`, `HigherCategory.bicatToThin2Complicial`)
   with 3-simplex associator tetrahedra verifying $\alpha_{h,g,f}$ composition coherence,
   proving that genuinely non-strict `HigherCategory.SmallSpanBicat` (`id ∘ id ≠ id`)
   positively inhabits `Thin2ComplicialSpace` (`HigherCategory.smallSpanThin2Complicial`).
   Completing the bridge between native functorial categories and simplicial $(\infty, 1)$-spaces,
   `HigherCategory.NativeInfinityOneCategoriesAndSIP` constructs the untruncated coherent
   nerve `HigherCategory.nativeInfty1Nerve` for arbitrary `C : StrictCat 0`—requiring
   **zero `IsSetGrpd` truncation** on Hom-$\infty$-groupoids
   (`HigherCategory.nativeInfty1Nerve_isAllNSegalSpace`)—and proves the bidirectional
   Rezk completeness equivalence
   `HigherCategory.nativeInfty1_univalent_iff_completeAllNSegal`
   ($\mathrm{IsUnivalentNativeInfty1Cat}(C) \leftrightarrow \mathrm{IsCompleteAllNSegalSpace}(\mathrm{nativeInfty1Nerve}(C))$,
   separating non-univalent `HigherCategory.indiscreteBoolTotalNerve_not_completeAllNSegal`),
   while `HigherCategory.CaTTSemanticModelsAndPiOmega` complements simplicial and
   complicial nerves with all-dimensional globular cellular pasting spaces
   `HigherCategory.FreeBataninPasting` and proves contractibility
   `HigherCategory.piOmegaPasting_isContr` across every `BataninTree` and every
   dimension $d \in \mathbb{N}$. The library derives the strict incoming and outgoing
   slices from signed totals. `HigherCategory.nativeDecInLiftLax`
   and `HigherCategory.nativeDecOutLiftLax` take a specified context
   and lift data. For paths, `LaxPath.k5Stasheff4CellEquiv`
   compares the nine facets of the five-input associahedron.
   `HigherCategory.evalCatt1InWeakPath_subst` interprets substitution
   in the path model and retains the chosen path pasting.
   Unbounded all-dimensional $(\infty, \omega)$ complicial adequacy remains a separate
   research horizon.

<!-- evidence:FULL-DELTA-STREET-LAX-AND-SEGAL-SPACES -->

```en
import HigherCategory.AllNSegalAndComplicial
import HigherCategory.BiclosedGrayAndComplicialBicat

namespace Vol0.Ch29.FullDeltaAndSegal

open HigherCategory

theorem delta_codeg_coface_id_rfl :
    mapComp 1 2 1 (deltaCodeg 1 0) (deltaCoface 1 1) = mapId 1 :=
  cosimplicial_codeg_coface_1_01

def circle_all_n_complete_segal :
    IsCompleteAllNSegalSpace (fullPathSpace Circle) :=
  circle_isCompleteAllNSegalSpace

theorem indiscrete_bool_not_complete_all_n_segal :
    IsCompleteAllNSegalSpace fullIndiscreteBoolNerve -> Empty :=
  fullIndiscreteBoolNerve_not_completeAllNSegal

def bool2cell_thin_complicial_nerve : Thin2ComplicialSpace :=
  bool2CellThin2Complicial

def small_span_weak_bicat_thin_complicial_nerve : Thin2ComplicialSpace :=
  smallSpanThin2Complicial

theorem two_cell_nerve_not_1segal :
    IsSegalSpace bool2CellNerveSpace2 -> Empty :=
  bool2CellNerve_not_segal

end Vol0.Ch29.FullDeltaAndSegal
```

### Reading the component before choosing an edge

A directed context keeps the entire earlier movement. With
`x : K`, `u : E.map0 x` and `v : D.map0 (x,u)`, the argument to
D is the pair (x,u). When the first coordinate stays still, the
second can still move. The last comparison then depends on the arrow
(id,a). Context length counts the number of entries. Cell dimension
counts iterated Homs. In a tower of representables a new entry
describes a further face, which is why the two counts can look similar.

The first declaration below omits the movement argument. Its result
is an entire functor on the opposite Hom. The second declaration
extends a context twice and recovers the prefix as a single functor.
Its action on a cell retains the edge and the intervening face.

```en
import HigherCategory.DirectedAction
namespace PrefixAction

def local (K : StrictCat 0) (E : Functor K (CatCart 0))
    (x : Obj K) (u : Obj (E.map0 x)) (y : Obj K) :
    Functor (E.map0 y) (FunCatCart (Op (Hom K x y)) (CatCart 0)) :=
  fun^f (v : E.map0 y) : FunCatCart (Op (Hom K x y)) (CatCart 0) =>
    Hom E x u y v

def forgetLast (K : StrictCat 0) (E : Functor K (CatCart 0))
    (D : Functor (Sigma (x : K; u : E.map0 x)) (CatCart 0)) :=
  fun^f (x : K; u : E.map0 x; v : D.map0 (x,u)) :
    Sigma (a : K; b : E.map0 a) => (x,u)

end PrefixAction
#print axioms DirectedAction.localHigher
#print axioms DirectedAction.onHigher
```

For a map F of positive families, `edgeAction F` is a modification
before a point of the base or fibre is fixed. The same comparison
can be extracted by applying `totalAction F` to a transported
identity. In a representable family the extra input over a line
p is a surface. Repeating the construction, a volume belongs over
the whole earlier movement (p,a). The two pastes bounding that
volume are explicit in `Intrinsic.top` in
`HigherCategory.IntrinsicCells`. A walking arrow and two unequal
loops test the directed and groupoidal cases independently.

### Two ways to move a simplex

Keep the ordinary parameters together as θ. A path ρ from θ₀ to θ₁
moves the whole diagram. For example a path of (K,D,E) already
compares D over a change of K and E over a change of the first total.
Transport the source flag along ρ. A directed movement in the new
instance then consists of a line p, a face α over p, and a cell β
over (p,α). In the total category the movement is (ρ,((p,α),β)).
Each dependent component has the transported boundary of the earlier
components. The additional path changes the instance of the simplex.
It contributes no new vertex.

Setting ρ to reflexivity gives the relative action. This still lets
a directed entry over `Path Circle` traverse the loop. A different
operation changes the base along a general functor. Pull the first
family back along that functor and the second along the induced map
of totals. The square for the projection commutes in
`ParameterProjection.keepSquare`.

For the represented dependent Hom, let F vary too. The comparison
χ at q ∶ y → z is still a transformation before choosing the fibre
object v and the incoming edge p. Applied to an arrow a, χ acts by
E[q] on a and postcomposes with the laxity of F at q and v.
Taking p and a to be the appropriate identities extracts exactly
that laxity. The following example varies the displayed map by a
path k between generating arrows a and b. The recovered path
computes to k.

```en
import HigherCategory.MovingHom
namespace Vol0.Ch29.Motion

def beforeChoosingAnObject := MovingHom.whole

theorem remember (B : StrictCat 0) (x y : Obj B) (a b : Hom B x y)
    (k : a = b) : MovingHom.observedPath B x y a b k = k := rfl

end Vol0.Ch29.Motion
#print axioms MovingHom.laxity
#print axioms MovingHom.noBound
```

Here `MovingHom.whole` is the section of the varying category
of comparisons. At ρ ≡ refl the comparison **between** two instances
becomes the identity on χ. The directed χ can remain noninvertible.
`MovingHom.higher` computes on a further directed cell, while
`MovingHom.retainsHigher` observes a path between changes of the
generating arrow. Both observations use the same construction.

### What can be iterated

Fixing a pair of parallel objects produces a Hom. Fixing one
vertex and taking the outgoing slice retains an entire arrow to
the next vertex. Iterating these two operations produces different
data. `Moving.face` takes an edge and its movement. Over a base edge
that movement is exactly the triangle filling. In `Moving.overFace`
the next variable is an arrow of the previous slice. Its movement
supplies the fourth triangle and the volume of the tetrahedron.
`Moving.top` reads the volume with the pastes of the two pairs of
triangles as its source and target. `Moving.moving` computes its
image after changing the first edge. One can recover a supplied
arrow in any strict category from such an image by `Moving.observeBeta`.

The two lengths in `Moving.residual` are internal natural numbers.
After a flag of n outgoing slices and m parallel Hom restrictions,
the result still contains a functor. Its unit and composition
equations are `Moving.residualUnit` and `Moving.residualComp`.
This iteration has no fixed last dimension. Each step uses the
data specified by its input flag or parallel pair. It supplies no
rule to fill an arbitrary boundary.

The chain nerve has its own theorem. `HigherCategory.NativeNerveSimplex`
records a last vertex and a chain of length n ending there.
`HigherCategory.nativeInfty1Nerve_isAllNSegalSpace` gives a
quasi-inverse for the spine map at every n for a small strict C.
It requires no set-truncation hypothesis on the objects or Homs.
`HigherCategory.nativeInfty1Nerve_isComplete_of_univalent` uses
univalence of C to prove completeness. This comparison of chains
does not identify arbitrary directed triangle fillings or volumes.

## 29.11 The End Of The Fifth Spiral

The earlier chapters moved repeatedly between points and arrows, local data
and whole action, directed cells and paths. Simplexes make that movement
recursive. A point becomes an outgoing arrow. An outgoing arrow becomes an
arrow between outgoing arrows. The base and fibre of that arrow become two
faces of the next cell. Its whole image supplies another face. Repeating the
same construction raises the dimension without changing foundations.

The combinatorial and dependent views play complementary roles. Face words
say which vertices survive. Yoneda packages all such restrictions into the
standard semisimplex. Directed join constructs the ordinal source. Dependent
hom and Sigma explain the cell above its boundary. Whole transformation action
constructs the successor. The code merely remembers which native category the
next step inhabits.

This is the computational lesson of Theorem 29.1. Higher-dimensional data need
not be introduced as an ever-growing list of coherence fields when the theory
already knows how a dependent arrow acts. The retained action is the resource
from which the next dimension is observed.

The checked layers retain distinct roles. Theorem 29.1 constructs the canonical
ordinal semi-simplex; Theorem 29.2 compares whole native and geometric face
categories. In `HigherCategory.HomdSliceLiftAndTetrahedralAction`, the
natural number in `homdDescend` counts the steps down a tower of Homs.
The first step recovers the displayed action. The incoming lift recovers the
compositor (`readInLift_recovers_compositor`). In either orientation, the
identity lift preserves the fibre 3-cell over an identity base cell by
reflexivity (`decInLift_id_preserves_3cell_rfl` and
`decOutLift_id_preserves_3cell_rfl`). The tetrahedral comparison keeps
the associator in the boundary.
`HigherCategory.DeltaCat1`, `HigherCategory.SegalSpaces`, and
`HigherCategory.AllNSegalAndComplicial` supply full monotone degeneracies
(closing `NF-4S` for simplicial nerve models over `DeltaCat1`, while keeping raw
semi-simplicial ordinal Homs distinct from full reflexive globes),
`PathOut` Street lax nerves, all-$n$ Rezk Complete Segal $(\infty, 1)$-spaces,
and stratified thin 2-complicial $(\infty, 2)$-spaces while keeping $(\infty, 1)$
groupoidal spines cleanly separated from directed 2-cells. Keeping those boundaries
visible lets the checked recursion serve as a foundation for higher simplicial and
$(\infty, \omega)$ methods without erasing their dimensional distinctions.

The next chapter changes scale rather than dimension. It returns to the
structural cuts of Chapters 9 and 12 and asks how products, terminality, and
adjunctions behave when the objects being varied are themselves arrows in a
slice. The same insistence on whole action will turn finite cartesian
structure into the indexed chain $\Sigma_u\dashv u^*\dashv\Pi_u$.
