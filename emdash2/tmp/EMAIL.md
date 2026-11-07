LONGER TECHNICAL APPENDIX
=========================

Functorial Type Theory in emdash v3.2

Local development snapshot reviewed 2026-10-28, after the strict-functor
and corrected-duality foundations migration. This is an unsent correspondence
draft. The local book is 0.10.2-dev and overview article is 0.4.2-dev; these
local revisions are not a claim of a new DOI, Pages or other publication.

Abstract. Functorial Type Theory asks what happens when the substitutional
discipline of dependent type theory is extended to genuinely categorical
variables: objects may vary along arrows, families carry directed transport,
and functoriality and naturality are internal operations that may compute
rather than external proof obligations. The emdash v3.2 research artifact
develops this idea in an outer dependent logical framework and an inner
directed dependent theory of categories, Cat-valued families, Sigma totals,
sections, dependent homs, functors, transfors, profunctors, and selected
universal constructions.

Several mathematical threads expose the architecture. Directed arrow induction
transports reflexive data along a canonical Sigma arrow and computes ordinary
composition. A monad-primary full-functor interface combines whole unit and
multiplication observations with whole Kleisli extension, while ordinary
composition computes Došen's triangular reductions. Selected binary and empty
products expose whole projection, pairing, and terminal-arrow computation;
inside slices, chosen pullback and dependent-product structures extend them to
the three-adjoint chain `Σ_u ⊣ u* ⊣ Π_u`. A directed higher-inductive walking
endomorphism is normalized to the natural-number powers of its generator. In
local geometry, the locus where a section becomes invertible is constructed
first as a sieve D_U(s), before one asks whether an open represents it; finite
localization charts then generate a Zariski topology, while a direct
return/glue/silent categorical HIT constructs fixed-site Cat-valued
sheafification. Returning to the groupoidal layer, a Circle/Integer
encode-decode theorem restores inverse powers, category-indexed
groupoidification characterizes maps out by a whole mapping equivalence, and
one profiled Gray right closure exposes a nonidentity walking-square
interchanger from the same internal laxity action. That laxity is also
internalized cubically by applying the same triangular `homd_int` after an
inner Sigma total has made edges into objects. Generic Sigma-Hom then exposes
lax squares, and iterating the resulting derived lax-arrow category produces
cubes; `{L,R,*}` face codes act through whole restriction functors and retain
higher action. Finally, injective face codes form an internal semi-simplex
category. Directed join builds the geometric candidate shapes `Delta[n]`,
and the internal dependent hom
keeps the base-arrow layer of a dependent cell functorial. Iterated outgoing
paths place that layer beneath an independently varying target endpoint. This
nested double fibration produces native dependent simplexes. One Nat recursion
constructs a canonical ordinal source in variable dimension, maps it into
arbitrary target categories, exposes every nonempty face, and retains another
higher action; selected computations are checked through dimension four.

A further algebraic thread connects these internal structures to a focused
native TypeScript computer-algebra engine. Categorical programs lower whole
universal operations to polynomial and matrix computations while retaining
their selected objects, maps, relations, and factor data. Coherent kernel and
cokernel adjunctions make homology a whole functor. A direct whole connecting
transformation, native window exactness, and a general native snake with its
LES comparison are exercised by a nonsplit polynomial-module computation.
Both displayed proof–CAS diagrams now carry derived native exactness
certificates. Explicit model and interpretation contracts let the formal
layer use the same selected results without running the universal algorithms
again or pretending that finite equations establish those contracts.

A whole native classifier Γ now packages coherent family inputs and gives
H_family≅H_native∘Γ with the original inverse data. Ordinary Hom-comparison
inputs also construct whole unit/counit data and introduce the existing
Adjunction interface through scoped proof-time agreement, preserving its
native mate and triangle computation heads.

The same distinction between readable syntax and explicit structure appears
in the implementation. A TypeScript elaborator accepts usual binder-and-
variable notation for a reviewed ordinary/natural/displayed fragment and
lowers it to backend-neutral explicit emdash Core. The Core is checked and
evaluated by a small TypeScript dependent-LF kernel; selected judgments can
also be emitted deterministically to the authoritative Lambdapi/emdash
development. Thus the two logical-framework realizations share an explicit
categorical boundary without pretending that the complete Lambdapi library
has already been transferred. A client-side reviewer exposes representative
source, explicit Core, inferred type, computation, and rejection evidence
without requiring a production Lambdapi process in the browser.

Book: https://doi.org/10.5281/zenodo.21544186

Research status. The native migration is installed: categories and public
functors are strict, while ordinary transformations are conventional lax.
The former whole-opposite/Sigma-Hom contracts have been replaced by the
explicit dualities, coefficient admission and direct Homd ladder below.
Current source checks are not a global consistency or normalization theorem.
The public Cat:Cat convention and selected structural computation contracts
retain their research status; applications retain their supplied models and
ordinary-target assumptions.

The original TypeScript foundations migration and local book/article update
were accepted at their recorded snapshots. A later Pi/Sigma section-profile
correction still needs its separate frontend adaptation. Current native nerve
work is an isolated audit: it has substantial whole-map computation, but its
unfinished reconstruction, comparison and index laws are not production
results or established equivalences.

Conventions. `Cat` names the public universe with
`Hom_Cat(A,B) = Functor_cat(A,B)`: strict functors, lax transformations.
`Cart(A,B)` has strict functors and strict transformations. The admitted
coefficient universe `Cat_cart` satisfies `Hom_Cat_cart(A,B) = Cart(A,B)`.
Both a family E and a represented family Hom_K(x,−) land in Cat_cart.
This does not make an arbitrary displayed map FF strictly natural across K.
The notation `A ⊢ B` means `Hom_{Cat_cat}(A,B)`; `F:A→B` also denotes a
functor in ordinary mathematical prose. The ambient category matters for
whole mapping profiles: `Hom_{Cat_cart}(A,B)=Cart(A,B)`. Diagrams are
functors into a coefficient, so ⊢ applies to them as well.

Write T for dimension-one reversal (`Op_cat`), R for reversal of dimensions
2 and above (`CoAbove2_cat`), O=R∘T for total reversal (`TotalOp_cat`), and C₂
for dimension-two reversal (`CoAt2_cat`). Unadorned `^op` below means T.
Fibrewise T sends a family over K to one over C₂(K); fibrewise O sends it
to one over R(K). All four dualities leave the objects of a category
unchanged; they reverse different dimensions of cells.

Directed dependent hom and arrow induction
-------------------------------------------

For an admitted family and fixed source data,

```
E : K ⊢ Cat_cart,     x : K,     u : E[x],
```

the local dependent Hom retains the familiar value

```
homd_id_(E,x,u,y,v) : T(Hom_K(x,y)) ⊢ Cat_cart
homd_id_(E,x,u,y,v)[f] = Hom_{E[y]}(E[f](u),v).
```

The migration preserves this value while correcting its whole y-assembly.
For fixed E,x,u, abbreviate the target component
`homd_id_tgt_func(E,x,u,y)` by homd_y; its presheaf value at v,f is the
displayed Hom. The name homd_z means the same component at z. A forward
`q:y→z` gives

```
χ_q : homd_y(v,f) → homd_z(E[q](v),q∘f),     χ_q(a) = E[q](a).
```

The former positive `Π(Functor_catd(E,Presheaf_x))` over Kᵒᵖ requested the
reverse comparison. This already fails for an ordinary walking-arrow base:
if E[0] is discrete with distinct u,v and E[1] is terminal, its component
at x=0 and f=id₀ would require 1→∅ instead of the available ∅→1.

In a fully ordinary interpretation, negative sections repair that direction.
For the contravariant family M of local functor categories over L=Kᵒᵖ, define
`Π⁻ (t : L), M[t] := (Π⁺ (t : L), (M[t])ᵒᵖ)ᵒᵖ`.
The inner family has transport `(M[p])ᵒᵖ`; the section comparison becomes
`homd_y→M(qᵒᵖ)(homd_z)`, and the outer opposite restores the direction of maps
between sections.
This recovers the traditional-looking ladder with Π⁻ in place of Π.
It is a semantic comparison, not an installed higher-classifier equality.
For arbitrary higher K, the shifted duality bases also obstruct the proposed
ordinary diagonal. The current Q-valued transformation retains the required
mixed comparison directly. Its internal classifiers are

```
P(I)       = T(Functor_cat(I,T(Cat_cart)))
Hom_Q(A,B) = Cart(A,P(B))
I_x        = Hom_K(x,−) : K ⊢ Cat_cart
S_E(x)     = Transf_{K,Q}(ι∘E,ι∘I_x).
```

Here ι:Cat_cart→Q leaves category objects unchanged. It sends F:A→B to
the represented Q arrow `ι(F):A⇸_Q B`, with presheaf value
`ι(F)(a,b)=Hom_B(b,F(a))`. Thus ι∘E has arrow action ι(E[q]). Call Q
**UProf**, the profunctor coefficient universe; its kernel owner is
`Homd_coeff_cat`. It is distinct from the later fixed-endpoint
`Prof_cat(A,B)` classifier. An object of P(I) has a presheaf view
`T(I) ⊢ Cat_cart`; that observation does not identify
P(I)'s higher mapping structure with a Cartesian presheaf category. A section
representing a strict functor on a walking 2-cell must retain its image of
that cell. The Cartesian index profile would force distinct components to
agree; the ordinary default lax presheaf profile supplies the wrong direction.
P(I) supplies the required transported profile. Q's represented/unit operations
are structural computational interfaces, not a claim to have constructed
general coend semantics.

For F=E[q] and J=Hom_K(x,q), the whole y-transformation has comparison
`ι(J)∘_Q homd_y ⇒ homd_z∘_Q ι(F)`. To observe χ_q at (v,f), introduce the
represented identity `id_{J(f)}` on the left and apply that comparison.
The right composite evaluates to `homd_z(F(v),J(f))`, and the resulting map
sends a to `E[q](a)`. This recovers χ_q without identifying the entire left
composite with an ordinary restriction.

The identity construction has a direct internal projection ladder:

```
homd_id_int(E) : Hom_{Cart(K,Cat_cart)}(E,H_E)
  where H_E[x] = T(S_E(x))

at x: homd_id_src_func(E,x)       : T(E[x]) ⊢ S_E(x)
at u: homd_id_src_sec(E,x,u)      : Obj(S_E(x))
at y: homd_id_tgt_func(E,x,u,y)   : E[y] ⊢ P(Hom_K(x,y))
at v: an object of P(Hom_K(x,y))
      with view homd_id_(E,x,u,y,v)
at f: Hom_{E[y]}(E[f](u),v).
```

The canonical root is a strict transformation; general transfors remain
lax. y is internal to the whole Q-valued transformation. There is no larger
`(y,v,f)` base or final currying step standing in for this ladder.

The complete intermediate type, with the category's object classifier
understood, is `homd_E(x,u) : Hom_{K ⊢ Q}(ι∘E,ι∘Hom_K(x,−))`.

For a compact display, let the natural-variable binder `x :ⁿₛ K` specify
strict naturality across x, leaving ⊢ with its usual meaning. The inner
`y :ⁿ K` and ⇸_Q denote the lax
Q-transformation just described. With the whole x-action of H_E retained,

```
homd_id_int(E) : x :ⁿₛ K ; E[x] ⊢ (y :ⁿ K ; E[y] ⇸_Q Hom_K(x,y))ᵒᵖ.
```

No extra Q label on the y-variable is needed. Its transformation category
uses Hom inside K⊢Q; the C₂ correction belongs to the outer target family.

Write HomdRep_K for the existing Homd_representable_func(K), and name its
shifted companion over K by Γ_K, or HomdSourceIndex_K. Then

```
Γ_K := C₂(HomdRep_K) : K → C₂(K ⊢ Q)
H_E = Hom_{C₂(K ⊢ Q)}(ι∘E,−) ∘ Γ_K.
```

With ~ the outer x-slot and − the inner y-slot, a compact shorthand for
that same whole target is

```
homd_id_int(E) : Hom_{Cart(K,Cat_cart)}(E, Hom_{C₂(K ⊢ Q)}(ι∘E,ι∘Hom_K(~,−))).
```

The slot notation retains the Γ_K action. The equality
`Hom_{C₂(K ⊢ Q)}(F,G)=T(Hom_{K ⊢ Q}(F,G))` explains the outer opposite
of the y-transformation category: it reverses maps between whole
transformations, with maps between profunctor components at each y.

The root component `E[x] ⊢ T(S_E(x))` is the transpose of the familiar
source-contravariant map `T(E[x]) ⊢ S_E(x)` displayed above. This choice
keeps the root over K. The inner P(I) separately records the required index
transformation profile; its presheaf object view does not erase that profile.

For `FF : Functord(D,E)`, the public `homd_int(FF)` is a defined composite
of the identity core with the target action of FF. Its leaf is

```
homd_(FF,x,u,y,v)[f] = Hom_{E[y]}(E[f](u),FF[y](v)).
```

FF has strict fibre functors and can retain nonidentity base naturality
cells. Those cells are extracted from its internal action, not supplied as
extra witnesses to Homd. The five terminal constant presentations are whole
proof-time comparisons, not literal constant runtime reductions.

For `I=Hom_K(x,y)` and `H=homd_id_(E,x,u,y,v)`, Sigma-Hom is

```
H : T(I) ⊢ Cat_cart
O_fib(H) : O(I) ⊢ Cat_cart
Hom_{Σ_K E}((x,u),(y,v)) = O(Σ_{O(I)} O_fib(H)).
```

Its arrow objects are `(f,α)` with `f:x→y` and `α:E[f](u)→v`. This pair
formula does not replace the negative-index total at higher dimensions.
Strict family transport gives

```
(q,β) ∘ (p,α) = (q∘p, β ∘ E[q][α]).
```

Sections retain their ordinary transformation-backed meaning:
`Π(E) = Transf_{K,Cat_cart}(const(1),E)`, through the kernel's stable Pi
facade. The current Sigma-section bridge is the forward whole functor
`sigma_functord_sec_func`; arbitrary sections over a Sigma projection are
not identified with displayed functors at every higher level.

Fix a category `Z` and `x : Z`. The outgoing-arrow category is

```
PathOut_Z(x) = x ↓ Z = Σ(y : Z), Hom_Z(x,y).
```

Its objects are `(y,p)` with `p : x → y`. In the ordinary coslice,
`(x,id_x)` is initial. The canonical arrow to `(y,p)` is not literally the
base arrow `p`: it is the Sigma arrow whose base component is `p` and whose
fibre component is an identity. More precisely,

```
ρ_{x,y,p}
  := σ_transport_arrow(Rep_Z(x),p,id_x)
   = σ_arrow(p,id_p)
  : (x,id_x) → (y,p),
```

where the second presentation uses the endpoint computation

```
Rep_Z(x)[p](id_x) = p ∘ id_x = p.
```

Thus `id_p` is an arrow in the transported fibre, and `p` is the first
component of the total arrow `ρ`.

For a motive and reflexive datum

```
E : PathOut_Z(x) ⊢ Cat_cart
u : E[(x,id_x)],
```

fixed-source arrow induction is the section

```
Ind_x(E,u) : Π(a : PathOut_Z(x)), E[a]

Ind_x(E,u)(y,p) = E[ρ_{x,y,p}](u).
```

This resembles path induction but assumes no inverse for `p`. It extends
data at the reflexive outgoing arrow along a directed total arrow.

For the composition motive

```
E[(y,p)] := Rep_Z(y) ⊢ Rep_Z(x)
```

and initial datum `id : Rep_Z(x) ⊢ Rep_Z(x)`, evaluation gives ordinary
composition. For `p : x → y` and `q : y → z`,

```
Ind_x(E,id)[(y,p)][z][q] ↝ q ∘ p.
```

The runtime normal form is the represented-hom cut `(q)_*(p)`; ordinary
composition is its typed mathematical presentation. The calculation is not a
special rewrite attached to a theorem name: it passes through motive
transport along `ρ`, representable action, and generic hom action.

The source object may itself vary. An arrow `r : x → y` induces

```
r^* : (y ↓ Z) ⊢ (x ↓ Z)
r^*(z,q) = (z,q ∘ r).
```

Consequently the section-taking target varies by pullback:

```
Π(a : x ↓ Z), E(a)
  ⊢
Π(b : y ↓ Z), E(r^*(b)),

s ↦ (b ↦ s(r^*(b))).
```

The source-indexed induction theorem is therefore one displayed
transformation. Its naturality is internal to that transformation rather
than supplied as a family of external squares.

The notation is also executable. The accepted frontend profile supports
examples such as

```
λ^f  x. (H x) (K x)
λ^nd k : K. composeCells (theta k) (eta k)
```

with `^f`, `^n`, `^fd`, and `^nd` marking functorial, natural,
displayed-functorial, and displayed-natural binding. Variable occurrences are
recursively factored through identity, weakening, pairing, evaluation,
reindexing, totalization, and internal action. The resulting explicit Core
can be checked directly by TypeScript/emdash and, for the reviewed profile,
emitted to Lambdapi/emdash for conformance. Unsupported variance or escaped
variables are rejected. The subsequent native Pi/Sigma correction has an
explicit unfinished frontend adaptation; these examples do not qualify that
newer transfer merely by retaining its former source syntax.


A directed HIT and its normalization
------------------------------------

The first concrete directed higher-inductive calculation declares a global,
opaque, one-dimensional walking endomorphism rather than defining its hom as
a word type or as the natural numbers:

```
constant WalkingEnd : Cat

base : Obj(WalkingEnd)
loop : Hom_WalkingEnd(base,base).
```

Apply the whole-HIT recursor to the category universe, choosing the
equality-local category `ℕ` at the base and successor on the loop:

```
Code := rec_WalkingEnd(Cat_cart; ℕ, Succ)

Code[base] = ℕ
Code[loop] = Succ : ℕ ⊢ ℕ.
```

Every based arrow acts through `Code`, so its action on zero defines

```
encode_x(p) = Code[p](0).
```

The inverse is not obtained by inspecting `p` as a word. Define forward
powers and the based representable family:

```
power(0)   = id_base
power(n+1) = loop ∘ power(n)

Rep_base[x] = Hom_WalkingEnd(base,x).
```

The loop action and successor are related by the spiral transformation

```
spiral : Rep_base[loop] ∘ power ⇒ power ∘ Succ.
```

The contextual displayed eliminator then produces one coherent decoder over
all endpoints:

```
decodeᵈ := indᵈ_WalkingEnd(Code,Rep_base,power,spiral)

decode_x : Obj(Code[x]) → Hom_WalkingEnd(base,x)
decode_base = power

norm_p : p → decode_x(encode_x(p))
         inside Hom_WalkingEnd(base,x).
```

Only after this directed normalization cell is constructed does
one-dimensionality turn it into equality. At the base,

```
power(encode_base(p)) = p
encode_base(power(n)) = n

Hom_WalkingEnd(base,base) ≃ ℕ
    (equivalence of underlying carriers).
```

The answer is `ℕ`, not `ℤ`, because direction matters: `loop` has no right
inverse. The equivalence follows from whole-HIT elimination and its base/loop
computations; `ℕ` was not installed as the hom by definition.

At the next hom level, the Eckmann–Hilton calculation concerns
2-endomorphisms of an identity 1-cell:

```
2End_B(x) = Hom_{Hom_B(x,x)}(id_x,id_x)

α,β : 2End_B(x)
β · α = β * α = α · β.
```

Here `·` is vertical composition and `*` is horizontal composition derived
from whiskering. Their common unit and interchange identify the two products
and force commutativity.


Groupoidal realization and a directed Gray interchanger
--------------------------------------------------------

The path category places equality inside the same iterable categorical
interface. For a groupoidal classifier `A`,

```
Obj(Path(A))       = A
Hom_Path(A)(x,y)   = (x = y).
```

This is not groupoidification: `Path(A)` exposes equality already present in
`A`, whereas groupoidification freely realizes directed arrows as paths. A
representative closure theorem makes the distinction computationally useful:

```
Path(A × B) → Path(A) × Path(B)
```

is the identity on objects and an equivalence on every hom. For a dependent
family over `A × B`, direct transport along a paired path agrees with transport
first in either coordinate; the two comparisons form a coherent diamond.

The Circle is an opaque groupoidal HIT rather than a quotient of WalkingEnd:

```
Circle : Grpd
base   : Circle
loop   : base = base.
```

Its dependent eliminator computes both at the point and at the dependent
action on the loop:

```
circle_ind(D,b,ell)(base)       ↝ b
apd(circle_ind(D,b,ell),loop)   ↝ ell.
```

The ordinary constant-family `ap` equation remains propositional, so there is
one selected higher-constructor computation rather than two competing normal
forms. Localizing natural-number successor to an equivalence gives the
Integer classifier. Circle monodromy is successor, and universal-cover
encode/decode yields

```
Hom_Circle(base,base) ≃ ℤ.
```

The comparison `WalkingEnd → Path(Circle)` sends `loop^n` to the nonnegative
Circle power. More generally, every directed category `C` has a groupoidal
realization with one whole unit

```
Groupoidify(C) : Grpd
η_C : C → Path(Groupoidify(C)).
```

For every groupoid `G`, restriction along `η_C` and whole extension are inverse
at the level of mapping categories:

```
Hom_Grpd(Groupoidify(C),G)
  ≃_ω Functor(C,Path(G)).
```

The recursor computes on represented points and on dependent action over every
represented source arrow; beta and eta are paths between whole functors, so
higher action is retained. Specializing `C` to the two-ended WalkingArrow
recovers the independently presented groupoidal Interval up to equivalence.
This is the target-side universal property. Source action
`Groupoidify(H)`, the whole `Groupoidify_func`, and the packaged adjunction
with `Path` remain future interfaces.

The same internal-action calculus keeps directed transformation data visible.
Public functors preserve identities and composition strictly:

```
F[id_x] = id_{F[x]},       F[g∘f] = F[g] ∘ F[f].
```

Their existing extracted compositor has canonical strict behavior.
`IsStrictFunctor(F)` is descriptive, with canonical evidence; the former
`StrictFunctor` carrier and `strict_functor` admission wrapper are retired.
A separate LaxFunctor/weak-category interface remains future design work.

For an ordinary transformation ε:F⇒G, the retained conventional lax direction
has a genuinely directed comparison

```
λ_ε(p) : G[p] ∘ ε[x] ⇒ ε[y] ∘ F[p].
```

The pre/right leg is strict; the post/left comparison may be nonidentity.
At an identity arrow, the intended unit law makes λ_ε(id_x) the identity of
ε[x], not ε[x] itself an identity. Additional intrinsic unit reductions have
isolated native-audit qualification and are not all installed production cuts.
StrictTransfor and StrictFunctord remain meaningful stronger classifiers.

The selected `GrayHom_lax` profile retains strict maps and lax
transformations. Its chosen right closure is

```
GrayHom_lax(A ⊗_R B,C)
  ≃_ω GrayHom_lax(A,GrayHom_lax(B,C)).
```

Coevaluation at two walking arrows and intrinsic transformation action
produce a nonidentity interchanger

```
χ : a₁ ∘ b₀ ⇒ b₁ ∘ a₀.
```

The comparison comes from transformation laxity; it does not require lax
public functors. This selected closure and higher-cell consumer are not a
complete Gray monoidal or arbitrary tensor-coherence development.


Cubical cells from the same internal action
--------------------------------------------

A square is still produced by dependent Hom and Sigma, rather than a new
primitive square former. The corrected whole mixed-family input is

```
E : T(K₁) ⊢ Cart(K₂,Cat_cart)
Edge_E = Sigma_coeff(K₂) ∘ E : T(K₁) ⊢ Cat_cart
D_E = TotalOp_catd(Edge_E) : O(K₁) ⊢ Cat_cart
homdc_int(E) = homd_int(id_D_E)
TwoSided_E = O(Σ_{O(K₁)} D_E).
```

The Cartesian parameter profile admits the inner Sigma coefficient. Applying
Homd at target edge `(y₂,v)`, source edge `(x₂,u)`, and `a:x₁→y₁` gives the
local Hom category

```
Hom_{Edge_E[x₁]}((x₂,u), Edge_E[a^op](y₂,v)).
```

Its objects are `(b,α)` with

```
b : x₂ → y₂
α : E[x₁][b](u) → E[a^op][y₂](v).
```

For `E=hom_int(id_C)`, the two actions give `b∘u` and `v∘a`. Thus the derived
`LaxArrow(C)` has edge objects and square arrows `(a,(b,α))`, where
`α:b∘u⇒v∘a`. The square includes the chosen higher cell α, but no separate
proof of naturality or equation certificate is an operational input.
The higher Hom retains the corrected negative-index total. `CubicalArrow`
is a transparent name for this construction.

Native levels are internal Nat recursion:

```
NC₀(C) = C
NCₙ₊₁(C) = LaxArrow(NCₙ(C)).
```

The existing `{L,R,*}` face-code layer supplies selected whole restrictions
and retains higher action. Its profiled map APIs must not be confused with
an automatic common-index equivalence of geometric and native nerves.

The current isolated continuation constructs whole maps in both directions
between geometric oplax diagrams and native cubes at every dimension, using
the selected right tensor bracketing. The intermediate iterated walking
profile is `G_I(C)=Functor_oplax_cat(I,C)`, with its actual Odd-dual encoding.
Both geometric degree-zero inverse laws and the whole first round trip on
iterated walking diagrams are derived. The native walking second inverse,
whole mixed-evaluation/positive closure cancellation, and common-index
compatibility remain open. Existing diagram-object round trips do not prove
those missing equalities of whole mapping functors. Wider degeneracies,
connections and Kan/Segal/Rezk claims retain their own boundaries.


Simplexes from dependent homs
------------------------------

The combinatorial and dependent descriptions of a simplex are both internal.
In the augmented convention, an injective ordinal map is a skip/keep code

```
Face(p,n),
```

whose identity and composition compute structurally. These codes form the
locally discrete homs of the augmented semi-simplex category. Yoneda gives the
standard representable semisimplex, while directed join gives the ordinal
source shapes

```
Delta[0]   = 1
Delta[n+1] = Delta[n] * 1.
```

The bridge to the dependent presentation is the whole internal dependent hom
`homd_int`: it supplies the inner base-arrow-and-comparison layer of a
simplex, while the enclosing `PathOut` Sigma retains its independently varying
target edge. Put `S_0(C)=C`; after selecting `s_k : Obj(S_k)`, define

```
PathOut_C(x) = Σ(y : C), Hom_C(x,y)
S_{k+1}     = PathOut_{S_k}(s_k).
```

For a visible first edge `e₀₁=(x₁,p₀₁)`, a triangle is an object

```
t₀₁₂ = (e₀₂,q₀₁₂) : S_2,

e₀₂  = (x₂,p₀₂)
q₀₁₂ = (p₁₂,α₀₁₂).
```

Here `α₀₁₂ : p₁₂ ∘ p₀₁ ⇒ p₀₂`. The outer `PathOut` Sigma and the inner
`homd_int`/Hom-of-Sigma presentation give two genuinely different whole line
projections:

```
d_target(t₀₁₂) = e₀₂ = (x₂,p₀₂)
d_base(t₀₁₂)   = e₁₂ = (x₂,p₁₂).
```

If `Θ : t₀₁₂ → t₀₁₃` is a tetrahedral volume, ordinary source and target give
faces `012` and `013`, while functor action gives

```
d_target[Θ] = face 023
d_base[Θ]   = face 123.
```

Thus the four surfaces arise from the ordinary endpoints and the two nested
fibrations, not from a separately postulated tetrahedron record or boundary
equation. The next internal action remains available, so the construction
continues beyond a capped tetrahedron.

An intrinsically indexed flag code records the changing native category
without reimplementing it. A whole stage

```
F,G : K ⊢ B
ε : F ⇒ G
```

sends an old source `s` to

```
code'   = step(code,F[s])
source' = (G[s],epsilon[s]).
```

The first stage is induced by identity extension across the ordinal join;
later stages lift `epsilon` through `PathOut`. Nat recursion therefore
constructs a canonical source for variable `n`. Mapping it under arbitrary
`H : Functor(Delta[n],C)` and restricting it by the existing nonempty
`FaceCode` action are whole operations. Dimensions zero through four, all
five tetrahedral faces of the four-simplex, noncollapse, and a retained next
action are checked.

The S_k categories in this earlier construction depend on the previously
chosen flag. `DependentSimplexObservation(C,n)` collects an intrinsic code
and an object of its decoded category in a Grpd-valued package; by itself it
does not supply the directed category of all n-simplexes. The newer isolated
whole construction is described immediately below.

The geometric levels already exist as
`CoherentNerveLevel_cat(C,n) = Functor_cat(Delta[n],C)`. Generic nonempty
face realizations also exist, but their whole identity/composition comparison
and join reconstruction remain assembly boundaries. Consequently neither the
whole native simplicial nerve nor a whole equivalence with these geometric
levels has been completed. The intended comparison must preserve face and
higher action, with actual maps and a retained inverse.

The current index is `SemiDeltaPlus_cat`, with vertex counts and injective
maps only: dimension n uses n+1 vertices and a p-face uses
`FaceCode(p+1,n+1)`. A full simplex category also needs degeneracies. Moreover,
a native triangle retains an arbitrary directed α, so its geometric mapping
profile must be specified; ordinary strictly commuting ordinal diagrams
alone do not classify arbitrary higher lax triangles. The Cat-valued
comparison is stronger than a comparison of object collections. Degeneracies,
full nerve equivalence, and any further Kan/Segal/Rezk properties are distinct
completion tasks, not consequences of the current object decoder.


Current continuation. The isolated all-flags native construction now has
whole coefficients and variable-dimensional map action:

```
S⁻_K(E) = O(Σ_{R(K)} TotalOp_catd(E))
Step(H)(C) = S⁻_{T(C)}(H ∘ PathOut_C)
H₀ = LaxArrow_coeff,     Hₙ₊₁ = Step(Hₙ)
NS₀(C)=C,               NSₙ₊₁(C)=Hₙ(C).
```

It recovers the earlier arrow and triangle carriers and includes a whole
functor from genuine 3-cells to native 3-simplexes. The generic geometric
cone extension `D:S→PathOut_C(x) ↦ Join(1,S)→C` now computes vertices,
cross edges and the supplied cross-section's original α. Its action-derived
join-cell image still has a boundary conversion to resolve. The whole
parameterized successor and its inverse/index comparisons are the next
feasibility tasks. These audit candidates are not yet promoted production
or completed nerve equivalences; prepending and appending a join vertex
must not be identified without the actual comparison.


Profunctors, weighted universals, and duality
---------------------------------------------

A Cat-valued profunctor is represented as a directed family

```
Prof(A,B) = T(A) × B ⊢ Cat_cart.
```

The checked calculus contains representables `Hom(F ~,G —)`, endpoint
reindexing, shaped profunctor cells, a selected symbolic tensor `⊗`,
co-Yoneda maps, and covariant and contravariant internal homs with
evaluation/lambda cancellation. Weighted limits are expressed by
representability rather than by a separately copied cone calculus:

```
WeightedLimit_cov(F,W,L)
  = ProfComparison(
      Prof_imply_cov(Hom(~,F _),W(—,_)),
      Hom(~,L —)).
```

For an adjunction `S ⊣ R`, right-adjoint preservation of a selected weighted
limit is assembled from an inverse adjunction mate, reindexing of the input
comparison along `S`, and the mate at the proposed limit. Dually, if
`W : J ⇸ J′`, `F : J → A`, and `C : J′ → A` is a supplied `W`-weighted
colimit, then

```
W-Colim_A(F,C)
    ⇒
W-Colim_B(S ∘ F,S ∘ C)
```

for a left adjoint `S`. The proof is the right-adjoint limit theorem in
opposite categories:

```
W-colimit in A
  ↔ W^op-limit in A^op
  → S^op preserves that limit, since R^op ⊣ S^op
  → W^op-limit in B^op
  ↔ W-colimit in B.
```

Here `W^op` is the endpoint-swapping `Op_prof` construction, using product
symmetry on its base; it does not add a fibrewise total opposite.

The adjunction is retained as one indexed structured witness; unit, counit,
transpose, and mate operations are projections from that witness rather than
unrelated component data. For ordinary source and target, a supplied whole
Hom comparison now constructs whole η and ε with component/action and triangle
laws. One explicit constructor introduces Adjunction from that comparison;
seven scoped unif_rules preserve its canonical runtime heads. Its whole η/ε
agreement is derived, and a generic input law handles a comparison already
projected from another adjunction. The existing postcomposition lift remains
a separately declared operation used by the whole-family consumer.
The calculus also includes a primitive
directed-inductive join category with two inclusions and one internally
natural cross cell. General coend semantics, a complete profunctor
bicategory, and unrestricted weighted (co)limit existence are not claimed.


Monad computation in the triangular presentation
--------------------------------------------------

For a whole endofunctor `T : A ⊢ A`, an indexed witness

```
M : Monad_A(T)
```

has stable whole observations

```
η_M : id_A ⇒ T
μ_M : T ∘ T ⇒ T
```

and a whole extension functor

```
(-)*_{M,X,Y}
  : Hom_A(X,T(Y)) ⊢ Hom_A(T(X),T(Y)).
```

The whole extension retains another hom action. Its point observation sends
`f : X → T(Y)` to `f* : T(X) → T(Y)`. The standard semantic formula

```
f* = μ_Y ∘ T[f]
```

is a proof-time comparison rather than a runtime expansion of the stable
extension head. Ordinary ambient composition owns the monadic duals of
Došen's triangular reductions:

```
ηᶜ(g) ∘ f   ⇝ ηᶜ(g ∘ f)
g* ∘ ηᶜ(f)  ⇝ g ∘ f
g* ∘ f*     ⇝ (g* ∘ f)*
(η_X)*      ⇝ id_TX.
```

Here `η_X = ηᶜ(id_X)`. The first law is inherited from generic
transformation naturality. The accumulation orientation removes the top-level
cut between two extension-generated arrows and retains a single extension
whose internal cut has lower degree. The standard multiplication observation
uses the same triangular normal-form language at components:

```
μ_X ⇝ (id_TX)*.
```


Products, terminal objects, and indexed base change
----------------------------------------------------

A selected binary product begins with a whole functor, not with unrelated
objectwise choices:

```
P : C × C ⊢ C

κ₁ : P ⇒ pr₁
κ₂ : P ⇒ pr₂.
```

For `f : X → A` and `g : X → B`, pairing is itself the point of a whole
represented-family transformation

```
⟨-,-⟩_X
  : Hom_C(X,A) × Hom_C(X,B) ⊢ Hom_C(X,P(A,B)).
```

Consequently higher arrows between possible legs are mapped to higher arrows
between their pairings. Došen's antecedential projections

```
K₁ᵃ(h) = h ∘ κ₁
K₂ᵃ(h) = h ∘ κ₂
```

make the principal structural cuts visible:

```
K₁ᵃ(h) ∘ ⟨f,g⟩ ⇝ h ∘ f
K₂ᵃ(h) ∘ ⟨f,g⟩ ⇝ h ∘ g

⟨f,g⟩ ∘ k ⇝ ⟨f ∘ k,g ∘ k⟩
h ∘ Kᵢᵃ(f) ⇝ Kᵢᵃ(h ∘ f)
⟨κ₁,κ₂⟩ ⇝ id.
```

The generic whole-functor action is retained, rather than expanded as another
runtime normal form. It agrees at proof time with the triangular map:

```
P[f,g] ≐ ⟨K₁ᵃ(f),K₂ᵃ(g)⟩.
```

Here `≐` means proof-time agreement. The selected product calculus is distinct
from the always-available product *category* constructor and from the stronger
weighted-limit presentation; an explicit adapter can relate a supplied
weighted comparison without manufacturing one from beta and eta alone.

The empty product is a selected terminal object `t` with one whole canonical
arrow transformation

```
! : id_C ⇒ Const_t.
```

Its component and off-diagonal action compute through the terminal cut

```
!_B ∘ h ⇝ !_A.
```

Unrestricted uniqueness is not a variable-headed rewrite. Instead
`Hom_C(A,t)` is contractible, recentered at `!_A`, and every `f : A → t`
therefore has an internal path `f = !_A`. A thin cartesian package merely
pairs the already-selected binary and empty products; it introduces no second
set of operations or rules.

An isolated bounded audit does accept the exact variable-sided proof-time
terminal-uniqueness rule. That positive feasibility result is retained; no
global uniqueness unifier or terminal-identity runtime fold is installed.

The primary ordinary interface takes p:C→1 ⊣ t:1→C, or t⊣p, directly and
derives whole Hom contraction and diagram comparisons. The homological
development uses these whole-family comparisons
`Arr(h) ≅ J∘F` for `h:F⇒const_t` when t is terminal, and `Arr(h) ≅ I∘F`
for `h:const_t⇒F` when t is initial. Their derived IsoEvidence retains both
maps, identity endpoint observations and inverse laws. The former primitive
family normalizers are retired; ordinary diagram reconstruction and the
postcomposition/profile declarations remain explicit. Whole categorical
contraction specializes Ω-equivalence along
D→1, with a coherent family version along E→const₁ and retained whole inverse
data. Ordinary terminal/initial capabilities also have explicit guarded
adjunction presentations p⊣t and t⊣p. These are declared structural extensions;
their mate operations and ordinary uniqueness observations are derived.
A general higher replacement must specify the whole represented-Hom
contraction and its naturality profile. The full old ! package includes action
and cuts as well as object/core contractibility: invertible strict/pseudo
comparison data can supply the stronger contraction, while a lax reading can
retain noninvertible higher cells. The recorded review keeps that upgrade with
the deferred profile/duality qualification.

The same introduction/elimination discipline becomes indexed in slices. For
`u : X → Y`, postcomposition always gives

```
Σ_u : C/X ⊢ C/Y.
```

A chosen pullback structure supplies one opposite-variance whole family with
exact fibres `C/X` and action

```
u* : C/Y ⊢ C/X,

Σ_u ⊣ u*.
```

The unit and counit are actual whole transformations. Their off-diagonal
actions `γᶜ` and `φᵃ` satisfy the full rectangular reductions

```
φᵃ(h) ∘ Σ_u(γᶜ(k)) ⇝ h ∘ Σ_u(k)
u*(φᵃ(h)) ∘ γᶜ(k) ⇝ u*(h) ∘ k.
```

The associated mate functors act on whole hom-categories:

```
Hom_{C/Y}(Σ_u(a),g) ⇄ Hom_{C/X}(a,u*(g)).
```

Their point and whole composites cancel, while the stable computational
presentation remains proof-time comparable with the explicit unit/counit
formulas. A pullback cone is therefore already an object of the left-hand hom,
not a record storing two legs and a commuting-square proof. If
`g : Z → Y`, the selected slice object

```
u*(g) = (Q, π₁ : Q → X)
```

is the pullback object. The counit supplies `π₂ : Q → Z` and the retained
directed square

```
g ∘ π₂ ⇒ u ∘ π₁.
```

In a locally discrete category this recovers the usual strict equation.

A selected dependent-product structure supplies the third whole slice family
and the second adjunction:

```
Π_u : C/X ⊢ C/Y

Σ_u ⊣ u* ⊣ Π_u.
```

Its unit/counit transfors, both Došen rectangles, whole transpose and
untranspose, and the varying-endpoint hom comparison reuse the same generic
adjunction calculus. This is a computational foundation for local cartesian
closure, not yet a convention-sensitive LCCC package: derived slice
exponentials, Beck–Chevalley, Frobenius, pushout duality, and comparison with
independently selected weighted pullbacks remain later coherence layers.


An algebra engine beneath categorical programs
-----------------------------------------------

Which computations belong to the categorical calculus, and which need an
effective algebraic presentation? Emdash now has both layers. Its own
TypeScript engine implements exact integer/rational arithmetic, sparse
multivariate polynomials, Gröbner and membership computations, elimination
and saturation, polynomial-module syzygies, and bounded resolution
constructions. Coefficients, polynomial rings, monomial orders, module ranks,
and presentations remain explicit. A matrix over one parent is not silently
used over another.

A mathematical operation is separate from its algorithm and execution
engine. For example, a categorical program may request a kernel once, retain
its whole result, and use the same selected object and embedding in later
lifting operations. Primitive and derived operation roles record their
prerequisites. Explicit bindings lower these whole categorical operations to
typed algebra computation graphs, whose native and compiled results can be
compared without choosing new universal objects.

This takes inspiration from CAP/homalg: ring algorithms and constructive
categorical operations are separate reusable layers. The present compiler
performs explicit whole-operation lowering; it is not yet a general optimizer
or an automatic inliner for arbitrary categorical algorithms. CAP, homalg,
and Singular are useful design references or optional differential oracles,
not runtime prerequisites of the native computations.

The results are mathematical data, not merely answers or certificates. A
membership calculation retains coefficients and a remainder; a kernel
calculation retains a presentation and its structural maps; a bounded
homology calculation retains the actual degree objects, induced maps,
connecting windows, and factor witnesses. These data are needed by the next
computation even when no proof assistant is involved.

The proof assistant adds a typed realization of a particular formal question:

```
formal goal and selected computational presentation
  → typed operation and categorical/algebraic program
  → native whole result
  → observation, formal data, or explicit adoption.
```

Running a computation alone adds no theorem. Its data can be reified into
explicit emdash Core, its equations can be adopted with an explicit trust
decision, and a checked proof-plan route is available where useful. The
operation, coefficient bindings, exact goal, selected result and subsequent
interpretation stay connected. A changed target or different selection is
not accepted merely because a similar-looking calculation succeeded.

Large Gröbner or homology computations are explicit operations, not hidden
inside logical-framework conversion. This keeps ordinary categorical cuts
predictable while allowing algorithms, execution limits and implementations
to evolve. The integration is therefore computation-first: verification may
be useful, but proving the CAS correct is not a prerequisite for using it.


Presentations, universal operations, and whole homology
-------------------------------------------------------

The effective module representation is categorical. A presentation over `R`
is a relation map, and a raw morphism retains both generator and relation
matrices:

```
ρ_P : R^r_P → R^g_P

F : R^g_P → R^g_Q
W : R^r_P → R^r_Q
ρ_Q W = F ρ_P.
```

Two generator matrices induce the same quotient map when a coefficient
matrix `L` satisfies

```
ρ_Q L = F − G.
```

Relation preservation and equality of represented maps are different jobs.
The formal Freyd category forms its quotient Homs by groupoidifying the raw
agreement category and taking its set truncation. Presentations remain the
primary objects; element semantics can be derived representably. The native
solver supplies actual coefficient witnesses, whereas the formal interface
does not extract a chosen matrix witness from an arbitrary truncated
quotient path.

Generic preadditive and additive structure provides abelian Hom groups,
bilinear composition, biproducts and a zero object. Kernel and cokernel
interfaces now take whole adjunctions as primary; ordinary factor and
reconstruction records are derived views at the same selected objects.
Whole image/coimage comparisons and supplied normality support native
exactness and the kernel pullback arguments. These are not declarations that
selected image and kernel objects are literally identical.

The whole-functor interface organizes the same universal choices. In an
ordinary-category working profile, write `2` for the walking arrow and let

```
D_C = Functor_cat(2,C)
J(A) = (A → 0)
I(A) = (0 → A).
```

Whole universal structures provide

```
K : D_C ⊢ C             J ⊣ K
Q : D_C ⊢ C             Q ⊣ I.
```

The counit of the first adjunction supplies kernel embeddings; the unit of
the second supplies cokernel projections. Their mates supply lifts and
colifts. The native route takes K, Q and their adjunctions directly, without
requiring the former selected-kernel/cokernel presentation dictionaries.
For a parameter category B, an explicit ordinary structural lift gives
`(F∘−) ⊣ (G∘−)` from `F ⊣ G`; whole mates and their inverse cuts then apply
to transformations. Products and biproducts have corresponding ordinary
adjunction presentations at their original chosen functors. These structural
lifts are declared model obligations, not results inferred from matrix tests.

Use ℬ for the parameter category of a coherent family of zero-composition
diagrams, and distinguish its whole transformation χ from a single component:

```
U : ℬ ⊢ C
D : ℬ ⊢ D_C
χ : J ∘ U ⇒ D.
```

For b in ℬ, the component χ_b is itself a map of walking-arrow diagrams
`J(U(b)) ⇒ D(b)`. Let `η : id_C ⇒ K∘J` be the unit and write η_U for
its whiskering by U. The whole boundary and family homology are

```
K[χ] : K∘J∘U ⇒ K∘D
β_χ = K[χ] ∘ η_U : U ⇒ K∘D
H_χ = Q ∘ Arr(β_χ) : ℬ ⊢ C.
```

Here Arr is notation for the defined operation `transf_arrow_diagram_func`,
with implicit endpoint functors F,G:

```
Arr_{ℬ,C;F,G} : Transf(F,G) → Functor(ℬ,D_C)
Arr(θ)(b) = (F(b) ─θ_b→ G(b)).
```

It first introduces θ as a walking-arrow diagram in Functor_cat(ℬ,C),
then uses the existing whole axis-exchange operation `sym_func`. It returns
one whole functor ℬ→D_C; it is not a new primitive or a list of independently
assembled arrows and naturality squares. The displayed type is the operation
on supplied transformations, not a claimed equivalence of all higher arrow
categories. At a point this is the familiar construction

```
Z = Ker(d)
k : Z → source(d)
b : source(dNext) → Z,     k ∘ b = dNext
H = Coker(b).
```

But the family formula already has functoriality and higher Hom action;
there is no separate list of naturality squares to supply. The existing
generic cut remains the owner of

```
H[g] ∘ H[f] ⇝ H[g ∘ f].
```

The native source category is the existing internal comma construction

```
Z_C = (J ↓ id_D_C).
```

An object is `z=(A,d,ξ)` with `ξ : J(A) ⇒ d`. The two projections and
the tautological whole transformation are

```
U_Z : Z_C ⊢ C,       D_Z : Z_C ⊢ D_C
χ_Z : J∘U_Z ⇒ D_Z
U_Z(z)=A,           D_Z(z)=d,           (χ_Z)_z=ξ.
```

Thus the universal case is exactly the earlier family construction with
`ℬ=Z_C`, `U=U_Z`, `D=D_Z`, and `χ=χ_Z`. The last component law is a
native rewrite of `zero_arrow_cone_universal_transf`; ξ is not another
independent family-level input. In particular,

```
β_Z(z) = K[ξ] ∘ η_A : A → K(d)
H_C := H_{χ_Z} : Z_C ⊢ C.
```

The source component of ξ is the incoming arrow; its diagram naturality
expresses the zero composite with the differential of d. The category and
its maps reuse internal Hom/Sigma structure. The whole χ_Z assembly is
qualified for the ordinary target C. Operational universal records are
views at that same H_C object, not a second homology reached by an
object-equality cast.

Native exactness retains the canonical comparison Im(incoming)→Ker(outgoing)
and fixed-forward equivalence evidence, including its inverse data. The
general native snake has all four interior exactness results and retains
arbitrary outer input maps, without monic/epic restrictions. At whole-H
endpoints, a direct
connecting construction uses an epic cover of source cycles, lifting into
target cycles, and descent through the original boundary cokernel. The
five-term window

```
H_n(A) → H_n(B) → H_n(C) ─δ_n→ H_(n−1)(A) → H_(n−1)(B)
```

has all three adjacent-zero laws and all three interior exactness results.
Use a separate parameter category 𝒲 for a coherent window family. Its right
and shifted-left vertical columns are whole functors
`V_R,V_L⁻ : 𝒲 ⊢ Z_C`; the superscript minus labels the degree shift, not
an inverse. Connecting is an actual transformation

```
δ : H_C ∘ V_R ⇒ H_C ∘ V_L⁻.
```

Both sides now use the same global H_C. The window base 𝒲 need not be Z_C
or the earlier arbitrary family base ℬ.

Its component computes to the direct lifting/descent construction. Generic
transfor action supplies naturality and further action; the caller does not
prove an extra naturality square and then package a transformation.

Native finite certificates retain the original inputs, arrows and canonical
exactness data. The new snake–LES comparison checks their connecting-map
agreement and positive sign. Changes of H presentation use actual internal
diagram maps and their inverses followed by Q, so endpoint action is visible.
Ordinary equations and finite observation paths remain useful derived views.
The earlier ordinary finite-window iterator is a separate reference interface.
Its unproved symbolic zero-endpoint attachment is not a requirement of the
current native interface. Separately, a comparison between exactness data
extracted from the new native six-term package and their standalone native
presentations remains unqualified. The native construction, typed data access
and displayed certificates are qualified; this additional comparison is a
consumer-triggered follow-up, not a current completion requirement. These
constructions are not a general Došen-style decision procedure for homological
arrow expressions or a category of unbounded complexes.


A nonsplit calculation at the proof–CAS boundary
------------------------------------------------

Let `R = ℚ[x]` and `S = R/(x)`, viewed as an `R`-module. Take the two-degree
complexes

```
A : R ─x→ R
B : R ─x→ R
C : S ─0→ S,
```

with inclusion `i` given by multiplication by `x` and projection `p` given
by quotient. Each supported row is

```
0 → R ─x→ R → S → 0.
```

It is nonsplit: every `R`-linear map `S → R` has image annihilated by `x`,
hence is zero. No section of the quotient projection can be used. The
nontrivial homology sequence is

```
0 → H₁(C) ─δ₁→ H₀(A) ─H₀(i)→ H₀(B) ─H₀(p)→ H₀(C) → 0

0 → S ─id→ S ─0→ S ─id→ S → 0.
```

For a representative `r` of a class in `H₁(C)`, its middle differential is
`xr`, which lifts through the inclusion as `r`. Passing to target homology
therefore gives `δ₁(r̄) = r̄`. This is independent of changing a representative
by `xu`; it is not a choice of an `R`-linear section.

The actual returned matrices are

```
δ₁ = [1],       H₀(i) = [x],       H₀(p) = [1].
```

The middle matrix is zero in the target quotient, not as a raw matrix. The
composite after connecting retains the coefficient witness

```
ρ_target [1] = [x] = [x][1] − [0],     ρ_target = [x].
```

Even the selected `H₀(C)` retains one generator with relation columns
`[x,x]`: the original relation and the incoming boundary. It represents
`S`, but no smaller presentation is substituted behind the formal consumer.
The whole bounded result shares its selected homologies and maps across
neighboring windows rather than recomputing them at each occurrence.

The direct native formal connection separates computed equations from
supplied semantics. Equations justify individual raw maps and agreements.
Coefficient interpretation, the whole adjunction model and normality are
supplied contracts; row and complete-arrow interpretations bind the actual
formal H and connecting observations to the same computed results. The
frontend assembles the mechanical prerequisites and certificates. For an
introduced chain map `m`,
write `F_native` for its reified induced arrow. With `P_z` the reified
selected presentation and `Obs` the existing complete arrow-object
observation,

```
H_M[z] = P_z
Obs(H_M[m]) = Obs(F_native)
Obs(δ_M)   = Obs(δ_native).
```

An arrow observation includes its source, target and arrow together. These
are explicitly adopted semantic bindings, not runtime rules that make every
H expression invoke the CAS. The coherent model `M` is supplied, and its
normality enhancement is required for the connecting interpretation; a
finite list of matrix equations does not construct that model automatically.

The end-to-end native LES consumer certifies all six adjacent pairs and the
whole displayed diagram. The native snake has its own complete displayed
certificate. These constructors derive output exactness from the original
native theorems and existing interpretations, with no new output-exactness
assumption. Only the middle LES connecting window is nonzero. Both routes
preserve the selected objects, arrows and shared row evidence, without a new
kernel, homology or connecting selection or a legacy-model prerequisite.
The concrete whole model is still supplied; automation of the assembly is
not a closed derivation of every universal provider or every native algorithm.

Shared chain inputs and ordinary H records now have independent owners.
Superseded model/connecting wrappers are retired; useful matrix/provider
algorithms and the ordinary iterator remain separate references. The whole
classifier Γ and the corresponding H_family≅H_native∘Γ comparison are now
implemented for the recorded ordinary profile, retaining the original maps
and inverse data. Stronger unrestricted higher-target normalization is not
implied by that result.


From invertibility sieves to sheafification
-------------------------------------------

For a category `K`, a Cat-valued presheaf `P : T(K) ⊢ Cat_cart` assigns a
category of observations to every stage and a restriction functor to every
change of stage. A higher sieve may retain a category of witnesses over each
probe; an ordinary sieve is the subterminal case in which only the
proposition of membership remains.

Let `O : K^op ⊢ CommRing` be a presheaf of commutative rings, let `U : K`,
and let `s : O(U)`. For a probe `p : V → U`, define

```
D_U(s)(p) := Unit_{O(V)}(p^*s).
```

Ring maps preserve units, so membership restricts along every
`q : W → V`. The successful probes form an ordinary sieve on `U`. This is
the geometric organizing principle:

```
invertibility's sieve D_U(s), before invertibility's open.
```

The phrase “the open on which `s` is invertible” combines two statements:

1. invertibility is stable under change of stage, hence defines a sieve; and
2. that sieve is represented by one object over `U`.

The first holds on an arbitrary site. The second is additional geometry. In
the coherent/qcqs setting emphasized by Max Zeuner, a representing compact
open is precisely the largest compact open on which `s` is invertible. The
sieve formulation recovers that perspective when representability holds and
remains meaningful when no such representative has been selected.

For affine geometry, write `Aff = CommRing^op`. The generalized points of a
ring `R` at a test ring `S` are maps `h : R → S`, and

```
D_R(f)(S)
  = Σ(h : R → S), Unit_S(h(f)).
```

Given a localization by its universal property,

```
ι_f : R → R[1/f],
```

composition with `ι_f` and the contractible factorization property give, for
every test ring `S`,

```
Hom_CommRing(R[1/f],S) ≃ D_R(f)(S).
```

Thus localization represents the invertibility question pointwise without
requiring a fraction normal form. Unit algebra also gives

```
D_R(fg)(S) ≃ D_R(f)(S) ∩ D_R(g)(S).
```

A finite family `f₁,…,fₙ` with a certificate `Σᵢ aᵢfᵢ = 1`, together with
selected localizations, presents a finite family of basic charts. The least
Grothendieck topology accepting all such presentations is constructed as the
intersection of all accepting topologies. It satisfies maximality, pullback
stability, and local character, while retaining generator inclusion and
leastness. This universal construction does not assert a decision procedure
or an inductive syntax for coverhood.

For a fixed site `(K,J)`, a Cat-valued presheaf `P`, and a covering sieve `R`
on `U`, matching families and global sections are whole hom-categories:

```
Match_P(R) = Hom(R̂,P)
Sect_P(U)  = Hom(yU,P).
```

Restriction is precomposition with the inclusion `R̂ → yU`. A presheaf is
local at `R` when

```
Sect_P(U) → Match_P(R)
```

is an equivalence, and it is a sheaf when this holds for every covering
sieve. Sheafification is stronger: it must construct a local object from an
arbitrary presheaf, functorially and universally.

The direct cover completion `aP` is specified at the categorical-HIT boundary
by three whole operations:

```
return : P → aP

glue_q : Match_{aP}(R) → Sect_{aP}(U)

silent_q : glue_q ∘ restriction_q = id.
```

This is a categorical realization of the Pédrot-style free-sheaf pattern,
stated over actual covering questions rather than through a separate modal
surface theory. Glue is recursive because newly glued data may enter later
matching families. It is a functor, not only an object-level choice, and it
varies displayedly over the category of all eligible covering questions.
Whole naturality supplies pullback compatibility. The other inverse law for
restriction and glue is then derived; a recursor extends maps into local
targets; and categorical-HIT uniqueness yields

```
Hom(aP,Y) ≃ Hom(P,Y)
```

for every topology-local `Y`. Hence direct cover completion assembles the
fixed-site Cat-valued reflector

```
a : Psh_Cat(K) ⇄ Sh_Cat(K,J) : i,
                  a ⊣ i.
```

This construction is carried out directly in categorical semantics. Actual
presheaves, sieves, sites, matching families, and whole functors live in the
inner functorial type theory; TypeScript/emdash or Lambdapi/emdash supplies
the surrounding binders, conversion, rewriting, comparison, and unification.
No separate abstract modal type theory is required in order for this
categorical semantics to be computationally internal. A modal language may
still be useful as a concise interface; it is not a prerequisite for the
construction above.


Affine schemes, site-relative schemes, and the projective boundary
------------------------------------------------------------------

The affine construction now has a computational spine:

```
ring map
  → affine probe
  → invertibility sieve D(f)
  → localization R[1/f]
  → basic chart
  → generated big Zariski topology.
```

The current affine-scheme presentation then pairs this constructed spine with
two explicit capabilities: a supplied reflective commutative-ring-valued
structure sheaf wholly identified with the computing coordinate presheaf,
and supplied coordinate-localization locality on each `D(s)`. These
assumptions are visible because the constructed Cat-valued reflector has not
yet been lifted to commutative rings or proved left exact.

A general scheme presentation follows a global-first route. Begin with one
global reflective ringed object `X`, one covering sieve on `X`, and two
selected affine charts that constructively generate it. Whole restriction to
the actual slice, local-ring forcing, and affine-basis comparisons are
retained once. If a chart intersection is supplied as a product in the
slice, its object, overlap ring, and two restriction maps are derived from
the global presheaf rather than copied into an atlas record. The resulting
object is a binary, site-relative computational scheme presentation, not yet
an atlas-first gluing theorem or a representation-independent category of
schemes.

On a selected actual overlap of two affine-line charts, polynomial and
localization universal properties construct the Laurent coordinate changes

```
t ↦ u⁻¹,
u ↦ t⁻¹.
```

The supplied projective-line total packages one global site-relative scheme,
its actual chart intersection, and these whole Laurent comparisons. It does
not construct the global line from two charts. In particular, the active
artifact has no graded-ring interface, homogeneous localization, degree-zero
construction, `Proj`, general projective space `Pⁿ`, or non-affineness
theorem. The binary line is the smallest end-to-end test of the coordinate
machinery and the stated boundary for a future construction of

```
Pⁿ_A = Proj A[x₀,…,xₙ].
```


Finite affine computation and varying-ring Čech cochains
--------------------------------------------------------

The native affine layer realizes principal localization by adjoining an
inverse. For a presented algebra `R = k[x₁,…,x_m]/I`,

```
R[1/f] = k[x₁,…,x_m,t]/(I,tf−1).
```

Relation-checked algebra maps, presented tensor products and affine fibre
products reuse the same exact polynomial operations. A successful
unit-ideal calculation retains coefficients `Σᵢ aᵢfᵢ = 1` and the selected
basic-open charts, rather than only returning a cover Boolean.

The proof–CAS adapter reifies those coefficients and inverse equations,
explicitly binds the selected localization's universal semantics, and uses
the existing formal localization and cover constructors. Face-denominator
units and overlap factors are then derived formally from those same
localizations; the caller does not handwrite a new equation for every face.
This separates an effective presentation from its universal-property
interpretation without preventing ordinary affine computation.

For a presented `R`-module `M`, modules over its different localizations need
not share one scalar parent. The native varying-ring diagram retains
semilinear restriction maps and forms finite additive cochain groups

```
Cⁿ = ∏_(i₀<⋯<iₙ) M[1/(f_i₀⋯f_iₙ)].
```

Each component lives over its own actual localized ring. The differential
adds signed face images only after they land in the same target component:

```
(d s)_J = Σ_p (−1)^p res_(J,p)(s_(J without p)).
```

The two routes through every repeated face have equal composite images and
opposite signs, so the implementation retains their cancellations and
computes `d²(s)=0` on the supported degrees. The input is the existing face
diagram, not an additional collection of commuting-square witnesses.

This is finite cochain computation, not yet Čech cohomology. A localization
is not silently treated as a finitely presented module over the original
ring, and the final retained degree is not given an invented zero successor.
Connecting these heterogeneous cochains to a cohomology solver requires its
own justified effective representation; the fixed-ring bounded homology
engine is not applied merely because both constructions use differentials.

These qualifications are part of the result. Emdash currently demonstrates
that directed dependency, readable categorical binders, higher-inductive
normalization, monad and cartesian cut elimination, indexed
`Σ_u ⊣ u* ⊣ Π_u` structure, weighted universal constructions,
sieve-centered local geometry, a Cat-valued sheafification reflector, free
groupoidal realization, profiled Gray interchange, native cubical action,
variable-dimensional dependent-simplex recursion, and retained proof–CAS
computation inhabit one development architecture. Whole kernel/cokernel and
homology operations, generic snake/window exactness, nonsplit bounded
computations and finite affine cochains now test that connection. It does
not claim that every displayed variance, every groupoidal closure, every
coefficient category, or the representation-independent theory of schemes
has already been completed.


-------------------------------------------------------------------------------


SHORTER TECHNICAL APPENDIX
==========================

Book: https://doi.org/10.5281/zenodo.21544186
Code: https://github.com/hotdocx/emdash

Local development snapshot: 2026-10-28, after the native foundations
migration; local book 0.10.2-dev and overview 0.4.2-dev. The DOI names an
archived publication, not this unsent draft or a new release.

The current calculus uses strict ω-categories, strict public functors and
conventional lax transformations. `Hom_Cat(A,B)=Functor_cat(A,B)`. Admitted
families and ordinary Hom land in `Cat_cart`, whose Homs are Cartesian
mapping categories of strict functors and strict transformations. General
`FF : Functord(D,E)` remains lax across the base. The native migration and
local book/article revision are installed; the later Pi/Sigma frontend
adaptation and complete nerve equivalences remain open.
The notation ⊢ applies to strict functors in general, including diagrams
into a coefficient; unannotated → is also used for functors when its meaning
is clear. An explicit ambient category distinguishes ordinary Hom profiles.

Write T=`Op_cat` for reversal of dimension 1, R=`CoAbove2_cat` for reversal
of dimensions ≥2, O=`TotalOp_cat` for total reversal, and C₂=`CoAt2_cat`.
Fibrewise T changes the base K to C₂(K); fibrewise O changes it to R(K).
All four dualities leave objects unchanged and reverse different dimensions
of cells. Unadorned `^op` means T. The Cat:Cat convention and selected
structural contracts are not a global consistency theorem.

The dependent Hom starts with `E : K ⊢ Cat_cart` and retains the value
`homd_y(v,f)=Hom_{E[y]}(E[f](u),v)`. Here homd_y abbreviates the target
component `homd_id_tgt_func(E,x,u,y)`, with E,x,u fixed. Transport along q:y→z gives
`homd_y(v,f)→homd_z(E[q](v),qf)`. The old positive Π over Kᵒᵖ asked for the
reverse, which already fails for ordinary categories. In the fully ordinary
interpretation, define `Π⁻ (t : L), M[t] := (Π⁺ (t : L), (M[t])ᵒᵖ)ᵒᵖ`,
with opposite transport in the inner family. These negative sections recover
a corrected version of that simpler ladder. Higher bases also require the
correct mixed variance and transformation profiles. For fixed x and u:E[x], put

```
I_x = Hom_K(x,−)
P(I) = T(Functor_cat(I,T(Cat_cart)))
Hom_Q(A,B) = Cart(A,P(B))
S_E(x) = Transf_{K,Q}(ι∘E,ι∘I_x).
```

Here ι:Cat_cart→Q fixes category objects and sends F:A→B to the Q arrow
with value `ι(F)(a,b)=Hom_B(b,F(a))`. Q is also called **UProf**, the
profunctor coefficient universe, with kernel owner `Homd_coeff_cat`.
Its higher profiles are not identified with the later Prof_cat classifier.

The identity root and its direct projection ladder are

```
homd_id_int(E) : Hom_{Cart(K,Cat_cart)}(E,H_E),  H_E[x]=T(S_E(x))
  at x: T(E[x]) ⊢ S_E(x)
  at u: Obj(S_E(x))
  at y: E[y] ⊢ P(Hom_K(x,y))
  at v: an object of P(Hom_K(x,y))
        with presheaf view homd_id_(E,x,u,y,v) : T(Hom_K(x,y)) ⊢ Cat_cart
  at f: Hom_{E[y]}(E[f](u),v).
```

y remains internal to the Q-valued transformation. This replaces the former
`Π(Functor_catd(E,Presheaf_x))` type; no combined `(y,v,f)` base defines the
ladder. P(I) retains directed index action that Cartesian presheaves would
force to be trivial; it has the familiar presheaf view on objects. The outer
root component is the transpose of `T(E[x]) ⊢ S_E(x)`, keeping the root
over K. The ordinary negative-Π comparison above is not an identification
of the full higher classifiers. The public FF-relative interface is a defined
composite with leaf
`Hom_{E[y]}(E[f](u),FF[y](v))`, retaining FF's extracted comparison cells.
No equality proof is carried as an argument to this construction.

For `I=Hom_K(x,y)` and `H=homd_id_(E,x,u,y,v)`, the whole Sigma-Hom is

```
Hom_{Σ_K E}((x,u),(y,v)) = O(Σ_{O(I)} TotalOp_catd(H)).
```

Its objects remain pairs `(f,α:E[f](u)→v)`. Their composition is
`(q,β)∘(p,α)=(qp,β∘E[q][α])`. The pair description is not a replacement
for the higher negative-index total. Ordinary Pi remains transformation-backed;
the Sigma-section/displayed-functor bridge has only its declared forward
whole direction, not the former identification of all higher classifiers.

For a category `Z` and object `x : Z`, define the outgoing-arrow category

```
PathOut_Z(x) := x ↓ Z = Σ(y : Z), Hom_Z(x,y).
```

The reflexive object is `(x,id_x)`. For `p : x → y`, its canonical arrow is
`ρ_{x,y,p} = (p,id_p) : (x,id_x) → (y,p)`: the second component is an
identity in the transported Hom fibre. Thus, for

```
E : (x ↓ Z) ⊢ Cat_cart
u : E[(x,id_x)],
```

directed arrow induction has the compact form

```
Ind_x(E,u) : Π(a : x ↓ Z), E(a)

Ind_x(E,u)(y,p) = E[ρ_{x,y,p}](u).
```

Write `Rep_Z(x)[z] = Hom_Z(x,z)` for the represented family. For the motive
`E[(y,p)] := Rep_Z(y) ⊢ Rep_Z(x)` and reflexive datum the identity on
`Rep_Z(x)`, induction computes composition of `p : x → y` and `q : y → z`:

```
Ind_x(E,id)[(y,p)][z][q] ↝ q ∘ p.
```

The accepted TypeScript elaborator profile lets the corresponding operations be
authored with familiar bound variables—e.g. `λ^f x. (H x) (K x)` for given
functors `H,K` of suitable types. The marks `^f`, `^n`, `^fd`, `^nd` select
functorial, natural, displayed-functorial and displayed-natural binders.
Elaboration lowers them to explicit emdash Core. The Core
is checked by TypeScript/emdash; selected judgments are also emitted to the
authoritative Lambdapi/emdash backend for conformance. The later Pi/Sigma
native correction still needs its separately tracked frontend adaptation.

---

The first concrete directed higher inductive type (HIT) is opaque and
one-dimensional, rather than defined by its desired endomorphism type:

```
constant WalkingEnd : Cat

base : Obj(WalkingEnd)
loop : Hom_WalkingEnd(base,base).
```

Its whole code recursor targets the admitted coefficient `Cat_cart`, sending
`base` to the equality-local natural-number category `ℕ` and `loop` to its
successor functor `Succ`:

```
Code := rec_WalkingEnd(Cat_cart; ℕ,Succ)

Code[base] = ℕ
Code[loop] = Succ.
```

For `p : base → x`, define `encode_x(p)=Code[p](0) : Obj(Code[x])`. In the
other direction, powers of the generator satisfy

```
power(0)   = id_base
power(n+1) = loop ∘ power(n),
```

and, writing `Rep_base = Rep_WalkingEnd(base)`, a spiral coherence

```
Rep_base[loop] ∘ power ⇒ power ∘ Succ
```

feeds the contextual displayed eliminator. It returns a coherent decoder
from `Obj(Code[x])` to `Hom_WalkingEnd(base,x)`, equal to `power` at the base,
and a directed normalization cell inside that Hom:

```
p → decode_x(encode_x(p)).
```

One-dimensionality then gives

```
power(encode_base(p)) = p
encode_base(power(n)) = n

Hom_WalkingEnd(base,base) ≃ ℕ
    (underlying carriers).
```

The result is `ℕ`, not `ℤ`, because `loop` is directed and has no right
inverse.

For an object `x` of a category `B`, the next hom level gives the
Eckmann–Hilton calculation on 2-endomorphisms of `id_x`:

```
2End_B(x) = Hom_{Hom_B(x,x)}(id_x,id_x)

α,β : 2End_B(x)
β · α = β * α = α · β,
```

where `·` is vertical composition and `*` is horizontal composition.

---

The groupoidal return keeps the same computational distinction. In the
groupoidal universe `Grpd`, Circle has `base`, `loop : base = base`,
judgmental point and dependent-loop
computation, and a successor-localized universal cover with

```
Hom_Circle(base,base) ≃ ℤ.
```

Here the Circle Hom is its based path type, and `ℤ` is the Integer
classifier obtained by making successor invertible. WalkingEnd maps its
forward powers to the nonnegative Circle powers. For a groupoid `G`,
`Path(G)` is the category with objects `G` and Homs `(x = y)`. For a directed
category `C`, `Groupoidify(C)` freely realizes its arrows as paths. One unit

```
η_C : C → Path(Groupoidify(C))
```

gives, for every `G`, the target-side equivalence of whole mapping categories
(denoted `≃_ω`):

```
Hom_Grpd(Groupoidify(C),G)
  ≃_ω Functor(C,Path(G)).
```

The recursor computes on represented points and dependent first cells and
retains higher action. Source functoriality and the packaged adjunction remain
separate.

Public functors preserve identity and composition strictly; their extracted
compositor has canonical strict behavior. The redundant StrictFunctor
carrier is retired. For an ordinary conventional lax ε:F⇒G, the extracted
cell `G[p]∘ε[x] ⇒ ε[y]∘F[p]` can be nonidentity. Its identity-arrow unit law
does not make arbitrary naturality strict. Stronger transformation profiles
remain explicit. The chosen right Gray closure retains this lax higher data
and yields the nonidentity walking-square interchanger; a full monoidal
coherence theory is not asserted.

The whole cubical construction starts with

```
E : T(K₁) ⊢ Cart(K₂,Cat_cart)
Edge_E = Sigma_coeff(K₂) ∘ E
D_E = TotalOp_catd(Edge_E) : O(K₁) ⊢ Cat_cart
homdc_int(E) = homd_int(id_D_E)
TwoSided_E = O(Σ_{O(K₁)} D_E).
```

For `E=hom_int(id_C)`, this gives `LaxArrow(C)` with edge objects and
square arrows `(a,(b,α))`, `α:b∘u⇒v∘a`. The cell is genuine data, extracted
through the same Homd/Sigma classifier rather than a new square record.
Native cube levels iterate LaxArrow internally. In the current isolated audit,
whole native/geometric maps exist in both directions at every dimension;
both geometric zero inverses and the iterated-walking first round trip are
proved. The native walking second inverse, whole positive tensor-closure
cancellation and common-index comparison remain open. Diagram-object
readbacks are not substituted for those whole equalities.

---

Injective ordinal maps are represented by skip/keep vertex-selection codes
(`FaceCode`), with computing identity and composition. Let `1` be the terminal
category and `*` here denote directed join. Ordinal shapes and iterated
outgoing paths give a compact internal semisimplicial layer:

```
Delta[0] = 1,     Delta[n+1] = Delta[n] * 1
S_0(C) = C
S_{k+1} = PathOut_{S_k}(s_k).
```

At each stage choose `s_k : Obj(S_k)`, starting with `s_0=x₀` in `C`.
The inner dependent hom supplies a base arrow and comparison; the outer
`PathOut` retains the varying target edge. For the chosen next source
`e₀₁=(x₁,p₀₁)`, with `p₀₁ : x₀ → x₁`, a triangle has the nested form

```
t₀₁₂ = (e₀₂,q₀₁₂),
e₀₂  = (x₂,p₀₂),       p₀₂ : x₀ → x₂,
q₀₁₂ = (p₁₂,α₀₁₂),    p₁₂ : x₁ → x₂.
```

Here `α₀₁₂ : p₁₂ ∘ p₀₁ ⇒ p₀₂`.

Two whole projections return the target edge `e₀₂=(x₂,p₀₂)` and the base edge
`e₁₂=(x₂,p₁₂)`. For another triangle `t₀₁₃` sharing `e₀₁` and a volume
`Θ : t₀₁₂ → t₀₁₃`, their hom actions give faces
`023` and `123`; ordinary source and target give `012` and `013`. The boundary
therefore comes from nested functorial projections, not a separate record,
and the next internal action remains available.

One Nat recursion constructs the canonical ordinal dependent simplex at
variable `n`; arbitrary `H : Functor(Delta[n],C)` maps it into `C`, and the
existing nonempty `FaceCode` action exposes its faces while retaining higher
action. Dimensions zero through four are checked. The recursion is flagged:
`DependentSimplexObservation(C,n)` is the earlier object-package surface.
The new isolated all-flags construction additionally has internal Nat recursion
of whole native coefficients, variable-dimensional map action and a whole
3-cell filler functor. Its geometric successor begins with the constructed
cone `D:S→PathOut_C(x) ↦ Join(1,S)→C`; the supplied cross-section retains
its nonidentity α. Whole apex/diagram action, the actual join-cell image,
inverse laws and the simplicial index remain unfinished. Ordinary ordinal
functors alone do not classify arbitrary higher triangle cells.

The actual `SemiDeltaPlus_cat` index has injective maps and counts vertices,
so dimension n corresponds to n+1 there. Adding degeneracies gives a further
full-simplicial task; Kan/Segal/Rezk properties require their own hypotheses.
A Cat-valued nerve retains diagram transformations as well as simplex objects.

---

For categories `A,B`, Cat-valued profunctors are directed families

```
Prof(A,B) = T(A) × B ⊢ Cat_cart.
```

Emdash includes representables, endpoint reindexing, shaped cells, selected
tensor/co-Yoneda/internal-hom operations, and weighted universal comparisons.
Write `J ⇸ J′` for the profunctor type. For a weight `W : J ⇸ J′`,
`F : J ⊢ A`, a selected colimit family `C : J′ ⊢ A`, and adjoint functors
`S : A ⊢ B`, `R : B ⊢ A` with `S ⊣ R`,

```
W-Colim_A(F,C)
  ⇒ W-Colim_B(S ∘ F,S ∘ C).
```

This is obtained from right-adjoint preservation of weighted limits by
opposite normalization, rather than by duplicating the proof.

---

For an endofunctor `T : A ⊢ A`, a chosen monad structure supplies

```
η : id_A ⇒ T
μ : T ∘ T ⇒ T
```

with a whole extension functor sending `f : X → T(Y)` to
`f* : T(X) → T(Y)`. For `f : X → Y`, the consequential action
`ηᶜ(f) : X → T(Y)` is the off-diagonal unit action, with semantic value
`η_Y ∘ f`. Ordinary composition computes the following well-typed
Došen-oriented laws:

```
ηᶜ(g) ∘ f   ⇝ ηᶜ(g ∘ f)
g* ∘ ηᶜ(f)  ⇝ g ∘ f
g* ∘ f*     ⇝ (g* ∘ f)*
(η_X)*      ⇝ id_TX.
```

Here `η_X = ηᶜ(id_X)`. The semantic equation `f* = μ_Y ∘ T[f]` is
proof-time, so it does not erase the stable extension head. Standard
multiplication components use the same triangular language:

```
μ_X ⇝ (id_TX)*.
```

---

A selected binary product is a whole functor `P : C × C ⊢ C` with natural
projections `κ₁ : P ⇒ pr₁`, `κ₂ : P ⇒ pr₂`; here `pr₁,pr₂` project the two
coordinates. Pairing sends `f : X → A`, `g : X → B` to
`⟨f,g⟩ : X → P(A,B)` and retains whole Hom action. Write
`Kᵢᵃ(h) = h ∘ κᵢ` for the antecedential projection action. The cuts compute:

```
K₁ᵃ(h) ∘ ⟨f,g⟩ ⇝ h ∘ f
K₂ᵃ(h) ∘ ⟨f,g⟩ ⇝ h ∘ g
⟨f,g⟩ ∘ k ⇝ ⟨f ∘ k,g ∘ k⟩
⟨κ₁,κ₂⟩ ⇝ id.
```

For `f : A → A′`, `g : B → B′`, the whole action `P[f,g]` agrees at proof
time with `⟨K₁ᵃ(f),K₂ᵃ(g)⟩`; it is not expanded as a competing runtime form. A
selected terminal object `t : C` has, with `Const_t` the constant functor,

```
! : id_C ⇒ Const_t
!_B ∘ h ⇝ !_A,
```

while arbitrary uniqueness follows from contractibility of `Hom_C(A,t)`
rather than a variable-headed rule.

The slice `C/X` has arrows into `X` as objects. For `u : X → Y`,
postcomposition supplies `Σ_u : C/X ⊢ C/Y`, sending `a : W → X` to `u ∘ a`.
Chosen pullbacks and dependent products add whole functors

```
u*  : C/Y ⊢ C/X
Π_u : C/X ⊢ C/Y

Σ_u ⊣ u* ⊣ Π_u.
```

Both adjunctions retain whole unit/counit transfors and generic adjunction
cuts. For `a : W → X` and `g : Z → Y`, the first has inverse whole mates
between `Hom_{C/Y}(Σ_u(a),g)` and `Hom_{C/X}(a,u*(g))`. Its pullback object
is `u*(g)=(Q,π₁ : Q → X)`; the counit supplies `π₂ : Q → Z` and
`g ∘ π₂ ⇒ u ∘ π₁`. Thus a cone is already an object of the first Hom,
not a separately stored pair of legs and equation.
Beck–Chevalley, Frobenius, derived slice exponentials, and the final
convention-sensitive LCCC package remain later layers.

---

The same mathematics now has a focused native TypeScript algebra engine:
exact arithmetic, sparse polynomials, Gröbner/membership operations, syzygies,
presented modules, and bounded homological computation. Operations are
separate from algorithms and engines. CAP/homalg-inspired categorical roles
record prerequisites, and explicitly bound whole operations lower to typed
algebra computation graphs. This is not yet a general optimizing compiler,
and external CAS systems are optional references or oracles.

Results retain the data needed by later mathematics: coefficients, relations,
structural maps, selected universal objects and factor witnesses. The formal
interface binds a named goal to its selected computational presentation and
whole result. Execution may return ordinary data, reified formal terms or an
explicitly adopted claim; merely running the CAS adds no theorem. Heavy
algebraic algorithms remain explicit operations, not hidden conversion rules.

Over a commutative ring `R`, a presentation `P` has relation matrix
`ρ_P : R^r_P → R^g_P`, with finite relation and generator ranks. For a
target presentation `Q`, `F` is the generator map and `W` transports
relations. Parallel matrices `F,G` agree through a further witness `L`:

```
ρ_Q W = F ρ_P             — relation preservation
ρ_Q L = F − G             — agreement of quotient maps.
```

The Freyd category keeps presentations primary and obtains quotient Homs by
groupoidification and set truncation of raw agreements. Native algorithms
produce usable witnesses; the formal interface does not decode arbitrary
truncated paths into chosen matrices.

For an ordinary-target additive category `C` with selected zero object `0`,
write `2` for the walking arrow and put `D_C = Functor_cat(2,C)`.
Whole universal structures supply kernel and cokernel functors
`K,Q : D_C ⊢ C` and zero-arrow embeddings `J,I : C ⊢ D_C` with adjunctions

```
J(A) = (A → 0),       J ⊣ K
I(A) = (0 → A),       Q ⊣ I.
```

Let ℬ parameterize the diagrams, with `U : ℬ ⊢ C`, `D : ℬ ⊢ D_C`,
and the whole transformation `χ : J∘U ⇒ D`. Each component
`χ_b : J(U(b)) ⇒ D(b)` is a map of walking-arrow diagrams: its source
component is the incoming differential, and its diagram naturality gives
the zero composite. For the unit `η : id_C ⇒ K∘J`, whiskered by U,

```
β_χ = K[χ] ∘ η_U : U ⇒ K∘D
H_χ = Q ∘ Arr(β_χ) : ℬ ⊢ C.
```

Arr abbreviates the defined `transf_arrow_diagram_func`:
`Arr_{ℬ,C;F,G} : Transf(F,G) → Functor(ℬ,D_C)`. It forms a walking-arrow
diagram of the whole transformation in Functor_cat(ℬ,C), then exchanges
the two axes; `Arr(β_χ)(b)` is the arrow U(b)→K(D(b)).

For the universal case, let `Z_C=(J ↓ id_D_C)` and write its objects as
`z=(A,d,ξ : J(A) ⇒ d)`. Its whole projections U_Z,D_Z and canonical
transformation χ_Z satisfy

```
U_Z(z)=A,       D_Z(z)=d,       (χ_Z)_z=ξ.
```

Substitute `ℬ=Z_C` and `χ=χ_Z` in the family formula. Then
`β_Z(z)=K[ξ]∘η_A`, and `H_C:=H_{χ_Z} : Z_C ⊢ C` is the global native
homology functor. The component ξ is the evaluation of χ_Z at z, not
another whole transformation over Z_C. Internal Hom/Sigma owns the comma
maps; its canonical whole χ_Z uses the qualified ordinary target profile.
H_C retains its generic computation, higher action and selected objects.

Assume the native normality structure for these same adjunctions. Exactness
is fixed-forward equivalence of the canonical Im→Ker comparison. The general
native snake has four interior exactness results, without monic/epic
restrictions on its outer input maps. A degreewise
short exact sequence `0 → A_• ─i→ B_• ─p→ C_• → 0` gives the whole-H window

```
H_n(A) → H_n(B) → H_n(C) ─δ_n→ H_(n−1)(A) → H_(n−1)(B),
```

exact at its three interior objects. For a window family over a separate
base 𝒲, let `V_R,V_L⁻ : 𝒲 ⊢ Z_C` select the right and degree-shifted left
vertical complexes (the minus marks a shift, not an inverse). Connecting is
`δ : H_C∘V_R ⇒ H_C∘V_L⁻`; its component computes to the direct
lifting/descent construction. The native
snake–LES comparison retains the endpoints and positive connecting-map sign.
Actual categorical presentation maps act through whole K/Q/H; ordinary
equations remain derived observations. Finite displayed certificates retain
the original inputs and inverse-bearing exactness evidence. The earlier
ordinary reference iterator's symbolic zero-endpoint attachment is outside
current native requirements. A separate unqualified comparison concerns data
extracted from the new native six-term package versus their standalone native
presentations; it does not compare old and new homology formulations. Neither
is a current completion requirement. These interfaces do not constitute a
general homological normalization calculus.

For the concrete nonsplit example, set `R=ℚ[x]`, take `S=R/(x)` as an
R-module, and use the complexes in degrees one and zero

```
A : R ─x→ R,     B : R ─x→ R,     C : S ─0→ S.
```

Here `i` is multiplication by x and `p` is quotient projection. The rows
`0 → R ─x→ R → S → 0` admit no `R`-linear section. The groups H₁(A), H₁(B)
vanish; H₁(C), H₀(A), H₀(B), H₀(C) are each isomorphic to S. Nevertheless the
connecting map is nonzero: a representative `r` has middle differential
`xr`, lifts through the inclusion as `r`, and gives `δ₁(r̄)=r̄`. The retained
matrices are `[1]`, `[x]`, `[1]` for `δ₁`, `H₀(i)`, `H₀(p)`. The middle
map is quotient-zero, witnessed by the target relation `[x]`, while `H₀(C)`
retains its original relation columns `[x,x]` rather than substituting a
smaller presentation.

The formal consumer uses these same choices. A supplied coherent model `M`
provides the whole functor `H_M`. Let `z` be an original chain input in
`Z_C`, `P_z` its reified selected homology, `δ_M` the formal connecting
component and `δ_native` the reified computed map. The bindings are

```
H_M[z] = P_z
Obs(δ_M) = Obs(δ_native).
```

Here `Obs` is an object of the existing lax-arrow category retaining source,
target and arrow together. Computed equations and supplied coefficient/model,
normality and row/arrow interpretations remain distinct. These bindings are
not runtime CAS rewrites. Both native LES and snake displayed diagrams now
have derived exactness certificates, with no new output-exactness assumption
or legacy-model prerequisite. The frontend automates their assembly while
retaining every selected presentation. A closed construction of all supplied
model contracts and verification of every native algorithm remain separate
work. The ordinary postcomposition-adjunction and terminal-family DefIso
extensions remain explicit structural declarations. Whole categorical
contraction now uses the existing Ω-equivalence interface with retained inverse
data. Ordinary terminal/initial adjunction presentations are explicit guarded
extensions; a general higher terminality replacement remains future work.

Shared raw inputs and optional ordinary H records now have independent owners.
Superseded homology model/connecting wrappers have been retired from the active
library, while the native LES/snake and useful CAS/provider algorithms remain.
The actual categorical point comparisons retain their inverse data. The whole
input classifier Γ and H_family≅H_native∘Γ comparison are implemented for
the recorded ordinary profile, with the original chosen maps and inverses.
This does not qualify unrestricted higher-target normalization.

---

For local geometry, let `K` be a category of stages and
`O : K^op ⊢ CommRing` a presheaf of commutative rings. For `U : K`,
`s : O(U)` and `p : V → U`, write `p^*s = O[p](s)`. With `Unit` denoting
invertibility evidence, define the sieve

```
D_U(s)(p) := Unit_{O(V)}(p^*s).
```

It is stable under every refinement of `p`. Thus the primary object is
invertibility's sieve, not a previously chosen invertibility open. A compact
open may represent this sieve in a coherent/posetal setting, but
representability is an additional theorem.

For a commutative ring `R`, element `f` and test ring `S`, affine probes
are ring maps `h : R → S`, so

```
D_R(f)(S) = Σ(h : R → S), Unit_S(h(f)),

Hom_CommRing(R[1/f],S) ≃ D_R(f)(S)
```

for every supplied localization. For `f,g : R`, moreover,
`D_R(fg) ≃ D_R(f) ∩ D_R(g)` pointwise, while finite unit-ideal families
generate the big Zariski topology.

Now fix a site `(K,J)`, where J specifies covering sieves. For a covering
sieve `R` on `U`, write `R̂` for its presheaf extension and
`yU = Hom_K(−,U)` for the representable. For a Cat-valued presheaf P,
matching families and sections are whole presheaf mapping categories:

```
Match_P(R) = Hom(R̂,P)
Sect_P(U)  = Hom(yU,P).
```

Restriction is precomposition with `R̂ → yU`. Sheafhood says that this map
from sections to matching families is an equivalence for every covering
sieve. Direct cover completion constructs `aP` by a categorical HIT with,
for each such covering question,

```
return : P → aP
glue   : Match_{aP}(R) → Sect_{aP}(U)
silent : glue ∘ restriction = id,
```

followed by a recursor and whole uniqueness for every J-sheaf Y:

```
Hom(aP,Y) ≃ Hom(P,Y)

a : Psh_Cat(K) ⇄ Sh_Cat(K,J) : i,
                  a ⊣ i.
```

Here `Psh_Cat(K)` is the Cat-valued presheaf category, `Sh_Cat(K,J)` its
sheaf category, and `i` the inclusion.

The construction lives directly in ordinary categorical semantics—actual
presheaves, sieves, sites, and functors—made computationally internal by the
surrounding TypeScript or Lambdapi logical framework. It does not require a
separate modal type theory.

The affine layer connects `D(f)`, localization, intersections, finite covers,
the coordinate presheaf, and an assumption-explicit reflective structure
sheaf. A global-first binary scheme presentation retains one ringed object,
one covering sieve, two affine generators, local-ring behavior, and inherited
restrictions and overlaps. On a supplied projective-line presentation over
a base ring A, the two affine-line chart coordinates are t and u. Their
actual overlap makes both coordinates invertible and carries the changes

```
t ↦ u⁻¹,
u ↦ t⁻¹.
```

This is a checked site-relative/projective-line capability, not yet an
atlas-first gluing theorem. Graded rings, homogeneous localization, `Proj`,
general projective space `Pⁿ`, and non-affineness remain future work.

For an affine base ring R and element f, native computation also realizes
localization by adjoining an inverse, `R[1/f] = R[t]/(tf−1)`, and retains
relation-checked algebra maps,
tensor products, finite charts and overlap data. The proof–CAS cover adapter
reifies the unit-ideal coefficients and inverse equations, separately binds
the selected universal semantics, then derives face units and overlap
factors through the existing formal constructors.

Choose a finite basic-open cover `D(f₁),…,D(f_r)` and a presented R-module M.
Its degree-n Čech cochains are heterogeneous additive tuples. For `s : Cⁿ`
and an increasing target tuple J with n+2 entries, `res_(J,p)` restricts
from the face omitting position p, numbered from zero:

```
Cⁿ = ∏_(i₀<⋯<iₙ) M[1/(f_i₀⋯f_iₙ)]
(d s)_J = Σ_p (−1)^p res_(J,p)(s_(J without p)).
```

Each signed contribution lands in its actual target module before addition.
Repeated-face composites agree and their signs cancel, giving native `d²=0`
computations without new caller-supplied square witnesses. This does not
assume that all localizations are finitely presented over the original ring
or that a truncated diagram has an extra zero differential. Čech cohomology,
derived categories and spectral sequences remain further developments.
