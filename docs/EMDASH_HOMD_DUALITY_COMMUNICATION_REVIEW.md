# Dependent Hom, duality and the ordinary-category repair

Date: 2026-10-31
Updated: 2026-11-19 (source and notation review for integration into local main)
Status: explanatory review of the installed Homd ladder, with an ordinary semantic comparison and separate research alternatives
Original source baseline: `1c54971f982f0bb2eb7f371ae9c3b31701376dd9`
Original communication: `e1bbf5de`, branch `docs/homd-duality-communication`
Integration source: `3f1b0414`, core SHA-256 `9d2e502ecb91ba1f80026644df49810332dfcdab77a22dbd2f6917b5b9019427`
Scope: identity Homd, duality/Op defects, ordinary negative sections,
the Q-valued ladder, compact types, semantic examples and future alternatives

The text between the `EMAIL-INCONSISTENCIES` markers is the original November 6
communication. It is recoverable verbatim from this tracked file. Its compact
`Hom_K(~,−)` already includes the represented diagram and its mate action in x.
For the whole family over K, use Γ_K and the explicit composite in
[the direct ladder below](#current-whole-construction-and-direct-ladder).

The later sections give the precise notation and ladder, the ordinary repair,
the bounded obstruction, semantic examples, and dispositions of exploratory
ideas. They consolidate the discussion rather than replaying its backtracking.
The short draft's anticipatory mathematical shorthand is kept separate from
implementation and model qualification.

Active [source](../emdash2/emdash3_2.lp),
[SOP](../emdash2/AGENTS.md),
[Foundations](../emdash2/reports/EMDASH_FOUNDATIONS.md) and the
[foundations ledger](EMDASH_STRICT_FUNCTOR_DUALITY_FOLLOWUP_LEDGER.md)
retain their authority. This report does not change the kernel or restore an
old target. Sigma-Hom's separate inconsistency is outside its scope.
The [canonical notation](../emdash2/reports/REPORT_EMDASH_V3_2_CANONICAL_SURFACE_SYNTAX_2026-06-05.md#direct-dependent-hom-ladder)
and the [unsent correspondence draft](../emdash2/tmp/EMAIL.md) use the same
geometric-base convention for Π⁻. The marked note suppresses `Obj` in a term
type and uses `Transf` as mathematical shorthand for a transformation category.
The kernel distinguishes `Transf_cat` from its object classifier `Transf`.

## Communication draft

<!-- BEGIN EMAIL-INCONSISTENCIES -->

Emdash’s Functorial Type Theory studies strict ω-categories, strict functors
and lax transfors computationally. Its dependent Hom should recover the
familiar value

```text
homd_E(x,u)[y][v][f] = Hom_{E[y]}(E[f](u),v),
```

for a directed family E:K→Cat_cart, u∈E[x], v∈E[y], and f:x→y.
The difficulty is assembling these values coherently in all five parameters
x,u,y,v,f.

**The current presentation assembles the y-dependence as a lax transformation
with profunctor coefficients:**

```text
homd_id_int(E) :
  x :ⁿₛ K ; E[x] ⊢ (y :ⁿ K ; E[y] ⇸_Q Hom_K(x,y))ᵒᵖ.
```

Here :ⁿ denotes lax natural variation and :ⁿₛ strict natural variation.
Write A⊢B for the category of strict functors and lax transfors, and
A⊢ₛB=Cart(A,B) for its strict transformation profile. Families take values
in U=Cat_cart, with Hom_U(A,B)=Cart(A,B). The opposite ᵒᵖ reverses dimension
1; C₂ reverses dimension 2.

The profunctor coefficient Q, also called UProf, has categories as objects and

```text
P(I) = (I ⊢ Uᵒᵖ)ᵒᵖ
Hom_Q(A,B) = A ⇸_Q B = Cart(A,P(B)),
```

together with represented maps and profunctor composition. Thus the
dependent-Hom presentation expands to

```text
homd_id_int(E) :
  x :ⁿₛ K ; E[x] ⊢
    (y :ⁿ K ; E[y] ⊢ₛ (Hom_K(x,y) ⊢ Uᵒᵖ)ᵒᵖ)ᵒᵖ.
```

The y-binder retains its meaning as a **Q-valued transformation**. In
Q-valued expressions, ordinary U-valued diagrams are implicitly sent through
the represented inclusion ι:U→Q:

```text
Transf_{K,Q}(E, Hom_K(x,−)).
```

Without binder notation, the same dependent Hom can be written approximately as

```text
homd_id_int(E) :
  Hom_{Cart(K,U)}(E, Hom_{K⊢Q}(E, Hom_K(~,−))ᵒᵖ),

where Hom_K(~,−) : C₂(K) → (K⊢Q).
```

For q:y→y′ and p:x→x′, the q-action in the second slot uses represented
arrows, while the p-action in the first slot uses represented mates.
Their values are

```text
Hom_K(x,q)(f,g) = Hom_{Hom_K(x,y′)}(g, q∘f)
Hom_K(p,y)(f,g) = Hom_{Hom_K(x,y)}(g∘p, f).
```

The action in the ~ slot is covariant along arrows p:x→x′, but reverses
transformations between them: α:p⇒p′ induces
Hom_K(p′,y)⇒Hom_K(p,y). **This accounts for C₂(K).** The fibrewise opposite
surrounding the whole y-transformation category then shifts the x-base
back to K. The canonical root is strict across x; the y-transformation
remains lax. The successive observations are x,u,y,v,f, with no enlarged
(y,v,f) base or final currying step defining the ladder.

**The earlier Π-style approach admits a Π⁻-section repair in the ordinary
1-categorical, Set-valued setting. Its direct ω-category extension fails.**
Related variance defects were knowingly tolerated during early computational
prototyping.

```text
✗ homd_id_int(E) :
    x :ⁿₛ K ; E[x] ⊢
      (Π⁻ (y:K), E[y⁻] ⊢ₛ_[y] (Hom_K(x,y) ⊢ Uᵒᵖ)ᵒᵖ)ᵒᵖ.
```

Here y⁻ marks the negative occurrence in the mixed family ⊢ₛ_[y] of
functor categories. For an already formed family M:L→U, the section
conventions are

```text
Π⁺ (y:L), M[y]
  := Hom_{L⊢U}(const(1),M)

Π⁻ (y:Lᵒᵖ), M[y]
  := (Π⁺ (y:C₂(L)), M[y]ᵒᵖ)ᵒᵖ.
```

The inner opposite is fibrewise, accounting for the C₂(L) base. For an
ordinary 1-category base L, C₂(L)=L. Negative sections supply the direction
of comparison that transport gives:

```text
homd_y(v,f) → homd_z(E[q](v),q∘f),       a ↦ E[q](a).
```

The original positive-section interpretation requested the converse,
which can fail even over an ordinary walking arrow. The displayed Π⁻
extension corrects that polarity but still has the higher formation problem.

The obstruction for **this Π-style extension** occurs before taking sections:
its body must first form an ordinary family. Canonical restriction makes
y↦P(Hom_K(x,y)) a family over C₂(Kᵒᵖ), whereas the proposed mixed-family
construction requires it over Kᵒᵖ. Q instead handles the two moving endpoints
through profunctor composition and lax naturality comparisons, without
requiring this ordinary **diagonal family**.

<!-- END EMAIL-INCONSISTENCIES -->

## Conventions and scope of the short presentation

The communication draft is deliberately approximate notation for the selected
whole Q-valued construction. It assumes the coherent represented/mate
interface being described; it is not an implementation-status report.
The details below distinguish current declarations, defined composites,
ordinary semantic models, and unimplemented alternatives. In particular,
no statement here turns typechecking or selected projection tests into a
complete consistency or arbitrary Q-coherence theorem.

The final conventions supersede the earlier typography and Π⁻ spelling:

| Notation | Meaning |
| --- | --- |
| U | Cat_cart, the admitted family coefficient |
| A⊢B | Functor_cat(A,B): strict functors and conventional lax transfors |
| A⊢ₛB or Cart(A,B) | Hom_U(A,B), with the Cartesian/strict transformation profile |
| x :ⁿₛ K ; A[x]⊢B[x] | Hom_Cart(K,U)(A,B): strict naturality across x |
| y :ⁿ K ; A[y]⇸_Q B[y] | Transf_{K,Q}(ι∘A,ι∘B), lax across y |
| A[y⁻]⊢ₛ_[y]B[y] | The mixed family Functor_catd(A,B), when its input bases match |
| Π⁻ (y:K), M[y] | Negative sections with a body M:T(K)→U; the printed K is the geometric base |
| ~ / − | Represented-mate source variation / represented target variation |

These are explanatory surface conventions, not new parser declarations.
The canonical shaped notation is documented in the
[surface-syntax report](../emdash2/reports/REPORT_EMDASH_V3_2_CANONICAL_SURFACE_SYNTAX_2026-06-05.md).
Using a category as a type abbreviates its object classifier. All ordinary
functors are strict already: ₛ on the outer natural binder specifies
strictness of a transformation, not a second notion of functor.
An unmarked shaped expression with ⊢ₛ can separately mean Transf_{K,U}
for actual U-valued K-diagrams. The component-expanded Homd display explicitly
retains its Q interpretation instead.

The notation ⊢ applies to diagrams as well as other functors. Nevertheless,
K⊢U and Cart(K,U) have different transformation profiles. Similarly,
F:A→B is ordinary functor notation, while x→y inside a category C means
Hom_C(x,y); the ambient category cannot be discarded when comparing profiles.
The earlier :ⁿ_Q decoration was only a coefficient reminder, never the C₂
correction. The final draft keeps Q on ⇸_Q and places root strictness on :ⁿₛ.

The relevant dualities are

```text
T = Op_cat             reversal of dimension 1
C₂ = CoAt2_cat         reversal of dimension 2
R = CoAbove2_cat       reversal of dimensions 2 and above
O = TotalOp_cat = R∘T  total reversal.

Hom_{T(C)}(a,b) = Hom_C(b,a)
Hom_{C₂(C)}(a,b) = T(Hom_C(a,b))
Hom_{R(C)}(a,b) = O(Hom_C(a,b)).
```

They all leave objects unchanged. Whole-functor duality sends F:A→B to
d_func(F):d(A)→d(B), retaining its object values. Fibrewise duality is different:

```text
E:K→U
T_fib(E):C₂(K)→U,       T_fib(E)[y]=T(E[y])
O_fib(E):R(K)→U,        O_fib(E)[y]=O(E[y]).
```

For a 2-category K, C₂(K)=R(K) and C₂(T(K))=O(K). Those identifications
do not hold for arbitrary ω-categories. Ordinary K also does not imply that
K⊢Q is an ordinary category: its transformations retain higher structure.

## Current whole construction and direct ladder

For E:K→U, put

```text
I_x = Hom_K(x,−):K→U
P(I) = T(Functor_cat(I,T(U)))
Hom_Q(A,B) = Cart(A,P(B))
S_E(x) = Hom_{K⊢Q}(ι∘E,ι∘I_x).
```

Q=UProf is the kernel's Homd_coeff_cat. Its represented operations have
the following presheaf values for F:A→B:

```text
ι:U→Q
ι(F):A⇸_Q B,       ι(F)(a,b)=Hom_B(b,F(a))
κ(F):B⇸_Q A,       κ(F)(b,a)=Hom_B(F(a),b).
```

Thus (ι∘E)[q]=ι(E[q]). The inclusion fixes category objects, not the kind
of arrow used between them. For fixed x,u, fibre transport gives the strict
diagram map

```text
c_{x,u}:I_x⇒ₛE
c_{x,u}[y][f]=E[f](u).
```

Its represented mate is homd_id_src_sec(E,x,u), an object of S_E(x).
The component at y is κ(c_{x,u}[y]), with precisely the intended Hom value.

The source index is best distinguished from ordinary represented Hom:

```text
Y_K := hom_int(id_K):T(K)→Cart(K,U),       Y_K[x]=I_x

pre_p:I_x′⇒ₛI_x,       pre_p[y](f)=f∘p,       p:x→x′

Γ⁰_K := HomdRep_K := Homd_representable_func(K)
     : C₂(K)→D_K,       D_K:=K⊢Q

Γ⁰_K[x]=ι∘I_x
Γ⁰_K[p][y]=κ(pre_p[y]).
```

Ordinary postcomposition of Y_K by ι would use ι(pre_p[y]) and retain
the opposite x-arrow direction. The selected mate action uses κ instead.
For α:p⇒p′, ordinary precomposition gives pre_p⇒pre_p′ and κ reverses
that comparison. This explains dimension-two reversal in Γ⁰_K.

Use the shifted companion Γ_K for the source index over K:

```text
Γ_K := HomdSourceIndex_K := C₂_func(Γ⁰_K):K→C₂(D_K)

H_E := Hom_{C₂(D_K)}(ι∘E,−) ∘ Γ_K : K→U

H_E[x] = Hom_{C₂(D_K)}(ι∘E,ι∘I_x)
       = T(Hom_{D_K}(ι∘E,ι∘I_x))
       = T(S_E(x)).

homd_id_int(E):Hom_{Cart(K,U)}(E,H_E).
```

This is the current definition of Homd_target_catd, with its actual x-action.
Γ⁰_K is a structural whole functor; Γ_K and H_E are the displayed composites.
The exact root type with that action visible is

```text
homd_id_int(E):
  Hom_{Cart(K,U)}(E, Hom_{C₂(K⊢Q)}(ι∘E,−) ∘ Γ_K).
```

Equivalently as a mathematical presentation, take fibrewise T after
Hom_{D_K}(ι∘E,−)∘Γ⁰_K. The communication's Hom_K(~,−) abbreviates Γ⁰_K;
it does not give ordinary Y_K a new variance by fiat. Its two represented
action formulas use Hom_{Hom_K(x,y′)} for q and Hom_{Hom_K(x,y)} for p.
The final T on the entire y-transformation category compensates C₂ in x.
The T inside P has a separate role in the index mapping profile.

The direct observation ladder is

| Rung | Type or value |
| --- | --- |
| homd_id_int(E) | Hom_Cart(K,U)(E,H_E) |
| Root component at x | E[x]→T(S_E(x)) |
| homd_id_src_func(E,x) | T(E[x])→S_E(x), the source-contravariant view |
| homd_id_src_sec(E,x,u) | Obj(S_E(x)); prose alias homd_E(x,u) |
| homd_y := homd_id_tgt_func(E,x,u,y) | E[y]→P(Hom_K(x,y)) |
| Value at v | An object of P(Hom_K(x,y)) |
| homd_id_(E,x,u,y,v) | Its presheaf view T(Hom_K(x,y))→U |
| Value at f | `Hom_{E[y]}(E[f](u),v)` |

The root is strict; the y-transformation and general transfors remain lax.
No enlarged (y,v,f) base or final currying defines this ladder. The kernel
name homd_ denotes a lower relative presheaf rung, not the identity root.
The general-FF interface is a defined composite from the identity core,
retaining lax FF and the leaf `Hom_{E[y]}(E[f](u),FF[y](v))`.
See [Foundations, dependent Homs](../emdash2/reports/EMDASH_FOUNDATIONS.md#9-dependent-homs-and-fibre-transport).

## Why unfolding Q does not recreate the old variance defect

At fixed endpoints, the equality is of full categories:

```text
Hom_Q(E[y],I_y) = Cart(E[y],P(I_y)).
```

Unfolding it preserves the coefficient, the two whole diagrams and their
composition. It does not turn Transf_{K,Q}(ιE,ιI_x) into
Transf_{K,U}(E,P(I_x)). In the original transformation, the target diagram's
object is I_y and its arrow is ι(I_x[q]); P(I_y) is the codomain of the
component's ordinary-functor presentation.

The following products list the two arrow inputs to composition. The
higher action of a whole joint compositor is a separate qualification.

```text
Q composition:
  Cart(B,P(C)) × Cart(A,P(B)) → Cart(A,P(C))

ordinary functor composition would instead require:
  Cart(P(B),P(C)) × Cart(A,P(B)) → Cart(A,P(C)).
```

P(I) is a category-forming expression. It does not by itself declare a
covariant internal functor P:U→U. Its canonical restriction action and a
possible extension action are different structures on the same object values.

Likewise, these are two U-valued diagrams with the same fibres, not one
functor whose type changes depending on how it is viewed:

```text
V_Q(a,b) = Hom_Q(ιE[a],ιI_x[b])
V_Q : T(K)×K→U                         using Q composition

V_res(a,b) = Cart(E[a],P(I_x[b]))
V_res : T(K)×C₂(T(K))→U                using ordinary restriction.
```

The admitted U-valued family V_Q is obtained by reindexing `Unit_prof(Q)`
along the two represented diagrams, which land in Q. Neither construction asserts that the diagonal values
y↦Hom_Q(E[y],I_x[y]) form a covariant U-family. As for ordinary natural
transformations, naturality compares two routes in a common mixed Hom.

## The mixed comparison and its concrete meaning

For q:y→z, write F=E[q] and J=I_x[q], with J(f)=q∘f. Homd supplies

```text
λ_q : ι(J)∘_Q homd_y ⇒ homd_z∘_Qι(F).
```

Right represented composition computes to ordinary source restriction:
homd_z∘_Qι(F)=homd_z∘F. On the left, represented inputs have the form

```text
f:x→y,       β:k⇒q∘f,       a:E[f](u)→v.
```

Their intended comparison is the pasting

```text
E[k](u) ─E[β]_u→ E[q∘f](u) ─E[q](a)→ E[q](v),

(f,β,a) ↦ E[q](a)∘E[β]_u.
```

Putting k=J(f) and β=id introduces the represented identity and recovers

```text
homd_y(v,f)
  → (ι(J)∘_Q homd_y)(v,J(f))
  → homd_z(F(v),J(f)),

a ↦ E[q](a).
```

This is the precise meaning of recovering χ_q by represented restriction.
It does not identify the whole left composite with ordinary restriction.
The β formula explains the structural comparison; it is not a claim that
arbitrary Q elements are already implemented as coend representatives.

There is a second useful organization of the same Homd values. For fixed
f:x→y, put

```text
D_f := κ(E[f]):E[y]⇸_Q E[x]
D_f(v,u)=Hom_{E[y]}(E[f](u),v).
```

In the ordinary Set-valued profunctor model, for q:y→z,

```text
(D_f∘_Q D_q)(w,u)
  ≅ ∫ᵛ Hom_{E[z]}(E[q](v),w) × Hom_{E[y]}(E[f](u),v)
  ≅ Hom_{E[z]}(E[q∘f](u),w).
```

The coend ranges over v∈E[y]. Its representative (v,b,a) maps to
`b∘E[q](a)`, the ordinary composition of dependent arrows:
`(q,b)∘(f,a)=(q∘f,b∘E[q](a))`. Moving an intermediate t:v→v′ gives the
relation `(t∘a,b′)∼(a,b′∘E[q](t))`. The native counterpart is the selected
rule κ(F)∘_Qκ(G)↪κ(G∘F). The coend model gives a canonical isomorphism;
the kernel rule is its chosen represented computation.

If the total projection is the identity on K, the corresponding family has
terminal fibres E[y]=1; a general constant family C instead has total K×C
in the ordinary model. For terminal fibres homd_y(*,f)=1. If K is ordinary,

```text
(ι(J)∘_Q homd_y)(*,k) ≅ {f:x→y | q∘f=k}.
```

When k has exactly two such factorizations, q∘f₁=k=q∘f₂, λ_q is the map {f₁,f₂}→{*}:
it forgets a chosen factorization. This is a concrete reason the comparison
is generally lax, not invertible. For a 2-categorical K the generating
factorizations retain β:k⇒qf, with identifications along the intermediate
Hom category.

The simplicial intuition concerns decorated chains before those
identifications. A two-sided bar presentation records chains
f₀⇒⋯⇒fₙ in the intermediate Hom category, with Homd and other module data
at their ends; faces use composition/actions and degeneracies insert units.
See [Riehl, §4.2](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/riehl.pdf#page=63).
An iterated tensor need not retain every flag as distinct data. No native
bar comparison or identification with a flag complex is asserted here.

These ordinary-model examples explain why Q is more than a typing trick.
The required formation is supported by meaningful composition and pasting.
The full model of the exact higher Cart/P profile remains distinct from
ordinary distributor semantics; see
[Shulman, Example 2.6](https://arxiv.org/pdf/0706.1286v2#page=8).

## What failed, and at which dimension

The old local Hom value was not the defect. Three different assembly
problems must be distinguished.

| Assertion or construction | Ordinary case | First relevant obstruction |
| --- | --- | --- |
| `Hom_{E[y]}(E[f](u),v)` | Valid | Retained in the current ladder |
| Old positive Π over Kᵒᵖ | Already fails | Walking-arrow K and ordinary fibres |
| Fibrewise T without shifting the base | Works for ordinary K | Nontrivial base 2-cells require C₂(K) |
| Ordinary mixed-family diagonal | Admits the ordinary repair below | Conflicting action on a noninvertible base 2-cell |
| Replacing P(I) by Cartesian presheaves | Some restricted inputs | Nondiscrete I=Hom_K(x,y), already for a walking 2-cell |
| Covariant whole opposite on the transformation-bearing universe | Works only after discarding directed transformations | Ambient dimension 2, even with ordinary category objects |

### Whole opposite and historical logical inconsistency

Opposite is covariant on the ordinary category of categories and functors,
but reverses natural transformations. For point functors X,Y:1→C, an arrow
a:x→y is a transformation X⇒Y. An incorrectly covariant whole opposite
would send it to Xᵒᵖ⇒Yᵒᵖ, giving an arrow y→x in C. Specializing to
∅→1 gives the impossible reverse 1→∅.

The [original diagnostic](TYPESCRIPT_EMDASH_INTERNAL_OP_VARIANCE_DIAGNOSTIC.md)
records a native closed inhabitant of Empty under the old signature.
Removing the literal whole-op declaration was insufficient: the old
unshifted opposite-family interface could reconstruct it.
The current corrections distinguish T/R/O/C₂ and their shifted family bases.

The [Homd-target diagnostic](TYPESCRIPT_EMDASH_HOMD_TARGET_POLARITY_DIAGNOSTIC.md)
does not prove logical independence from every other old Op/Sigma defect.
Its semantic polarity counterexample is still decisive for the old section
type. Do not count every diagnostic as an independently isolated
inconsistency. Sigma-Hom's separate defect is outside this report's scope.

### Positive-section polarity already fails for ordinary categories

The earlier proposed tail had the form

```text
homd_E(x,u):
  Π(y:Kᵒᵖ), E[y⁻]⊢_[y](Hom_K(x,y)ᵒᵖ⊢Cat).
```

It requested M_x(qᵒᵖ)(homd_z)⇒homd_y, while transport gives the reverse.
Take K=(0→1), E[0] discrete with distinct u,v, E[1]=1 and E[q] the collapse.
At x=0 and f=id₀,

```text
homd_0(v,id₀)=∅
homd_1(E[q](v),q)=1.
```

The available map is ∅→1. The old positive section demands 1→∅.
Restricting all data to ordinary categories does not rescue that literal
declaration. The negative-section reconstruction below is the correction,
not a retrospective justification of the original formula.

### The higher family-formation obstruction

For fixed x, the actual restriction construction is

```text
I_x:K→U
N_x:T(K)→U,              N_x[y]=Functor_cat(I_x[y],T(U))
P_res(I_x):C₂(T(K))→U,   P_res(I_x)=T_fib(N_x).
```

For N_x one can use the contravariant Hom into `T(U)` in `Cat_cat`,
after viewing I_x in the public universe by `Cat_cart_include`. It is
the ordinary mapping category at this intermediate step. The subsequent
`Op_catd` on N_x accounts for the change of base.

The desired fibre is M_x[y]=Cart(E[y],P(I_x[y])). Existing Functor_catd
has input and output types

```text
A:T(L)→U, B:L→U  ⟹  Functor_catd(A,B):L→U.
```

The two candidate bases expose the mismatch:

| Base L for M_x | Required negative E input | Required positive P input |
| --- | --- | --- |
| T(K) | K, available | T(K), but P_res has base C₂(T(K)) |
| C₂(T(K)) | C₂(K), but E has base K | C₂(T(K)), available |

The mark y⁻ records a negative slot; it cannot change the actual family
base. Choosing Π⁻ or shifting the subsequent Π cannot form a missing input.

Two hand counterexamples locate the obstruction on actual 2-cells.
Let K be the walking α:q⇒r:a→b and fix x=a, so I_a=1 and I_b=(q→r).
The proposed restriction has value

```text
M(qᵒᵖ)(H)(v,f)=H(E[q](v),qf).
```

If M is over T(K), take E constant terminal and H(q)=1, H(r)=∅.
This is a valid presheaf, with restriction ∅→1 along α. The proposed
M-action on α, however, would require 1→∅.

If M is instead over C₂(T(K)), take E[a]=1, E[b]=(0→1), `E[q](*)=0`,
`E[r](*)=1` and E[α]=(0→1). Let H send 0 to the constant empty presheaf
and 1 to the constant terminal presheaf. The two restricted values are now
∅ and 1, and the reversed base 2-cell again demands 1→∅.
These inputs are admitted through the current P presentation. The test is
about action on every object of the full mapping-category fibre, not only
on the canonical Homd component.

### Scope of the diagonal no-go

The historical systematic review at Git pin cc08dbff considers arbitrary
higher K, the unchanged Hom value and direct v/f evaluation, full nested
mapping categories, canonical Hom/duality/precomposition operations, and an
ordinary diagonal followed by ordinary sections. It varies Hom's base and
endpoint order as well as coefficient dualities.

Its bookkeeping can be summarized as follows. In the searched strict
profiles, write a local component as

```text
b(C) → h([a(I),u(U)]).
```

Matching the two ordinary diagonal bases forces b=h∘a. After coordinated
duality, the C and I inputs then have the same first-arrow variance.
But Hom_C(F(f),v) is positive in v and negative in f. Forcing positive f
fails on a walking 2-cell whose transport selects 0 and 1 in (0→1), with
v=0; forcing negative v fails already at a terminal base with source u=1.
Both failures require a map 1→∅.

This is a bounded mathematical obstruction, not a universal theorem that
all mixed classifiers, weighted constructions or alternative indexing are
impossible. In particular it does not prove Q uniquely necessary.
A failure to form the proposed family is also not, by itself, a new native
Empty derivation. The historical logical inconsistency and these hand
semantic counterexamples have different evidence boundaries.

## The complete ordinary negative-section repair

Let K and E[y] be ordinary categories and E strict. Brackets in this section
are ordinary functor categories. Use Set-valued Hom; the old Cat-valued
appearance can alternatively be retained by regarding Hom sets as discrete
categories in an explicitly ordinary category-valued interpretation.

```text
I_y=Hom_K(x,y), regarded as discrete
M_x(y)=[E[y],[I_yᵒᵖ,Set]]
M_x:Kᵒᵖ→Cat₁

M_x(qᵒᵖ)(H)(v,f)=H(E[q](v),q∘f).
```

Cat₁ here specifies the ordinary categories and functors in the diagram.
Positive sections are functorial sections of its Grothendieck projection.
Equivalently, view the diagram in the 2-category of ordinary categories,
functors and natural transformations, and take lax transformations from
`const(1)`. Thus a positive section has a comparison M(p)(s_l)→s_m along
p:l→m. Ordinary strict naturality into locally discrete Cat₁ would impose
equality at this step.
For the contravariant M_x, use negative sections with data

```text
h_y∈M_x(y)
χ_q:h_y⇒M_x(qᵒᵖ)(h_z),       q:y→z
χ_id=id
χ_{r∘q}=M_x(qᵒᵖ)(χ_r)∘χ_q.
```

A map η:h→k satisfies

```text
M_x(qᵒᵖ)(η_z)∘χ_q^h = χ_q^k∘η_y.
```

The final geometric-base convention is

```text
Π⁻ (y:K), M_x(y)
  := (Π⁺ (y:Kᵒᵖ), M_x(y)ᵒᵖ)ᵒᵖ.
```

Earlier responses wrote Π⁻_{Kᵒᵖ}(M_x), indexing it by the actual base of M_x.
The final binder prints K. The older spelling indexed the same construction
by its actual diagram base. The current notation guide and both correspondence
appendices print the geometric base.

The inner opposite changes section comparisons; the outer opposite restores
the direction of maps between sections. The canonical object has

```text
homd_y(v,f)=Hom_{E[y]}(E[f](u),v)
χ_q(v,f)(a)=E[q](a).
```

Strict transport supplies the section laws. Naturality in v is preservation
of composition by E[q]. No inverse or extra comparison argument is needed.

The source-u and source-x actions also assemble:

```text
N_E(x):=Π⁻ (y:K), M_x(y)
h_x:E[x]ᵒᵖ→N_E(x)

h_x(b:u₀→u₁):h_x(u₁)→h_x(u₀),
  a ↦ a∘E[f](b)

N_E(p):N_E(x)→N_E(x′),       p:x→x′
(N_E(p)(h))_y(v,f)=h_y(v,f∘p)

N_E(p)∘h_x = h_x′∘E[p]ᵒᵖ.
```

The last identity includes the section comparisons and follows from strict
transport. Thus this repairs the whole ordinary identity ladder:

```text
homd_id_int¹(E):
  x :ⁿₛ K ; E[x] ⊢ (Π⁻ (y:K), M_x(y))ᵒᵖ.

homd_id_int¹_dual(E):
  x :ⁿₛ K ; E[x]ᵒᵖ ⊢ (Π⁻ (y:K), M_x(y)).
```

Equivalently, the expanded ordinary body is
`E[y⁻]⊢ₛ_[y](Hom_K(x,y)ᵒᵖ⊢Set)`, or its ordinary transposed presentation
`E[y⁻]⊢ₛ_[y](Hom_K(x,y)⊢Setᵒᵖ)ᵒᵖ`. In the latter spelling, the full root is

```text
homd_id_int¹(E):
  x :ⁿₛ K ; E[x] ⊢
    (Π⁻ (y:K), E[y⁻]⊢ₛ_[y](Hom_K(x,y)⊢Setᵒᵖ)ᵒᵖ)ᵒᵖ.
```

The superscript ¹ denotes this mathematical comparison, not an installed
kernel name.

Expanding Π⁻ in the first root cancels its final opposite:

```text
N_E(x)ᵒᵖ = Π⁺ (y:Kᵒᵖ), M_x(y)ᵒᵖ.
```

This is not a general distribution law (Π⁺M)ᵒᵖ=Π⁺(Mᵒᵖ_fib).
The former preserves the section objects; the latter changes their
comparison direction. No whole native equality N_E(x)=S_E(x) or new
conversion through current owners was checked in this thread.

Restricting K alone inside the unchanged ω-level universe is weaker than
choosing this fully ordinary interpretation. Even ordinary Set-valued
profunctors have natural transformations between them. For K=1, the
source map Cᵒᵖ→[C,Set] transposes to C→[C,Set]ᵒᵖ, so the root's outer
opposite remains meaningful for ordinary fibres C.

## Higher negative sections and their convention

For an already formed M:L→U, the T-based definition used in the final draft is

```text
Π⁻ (t:Lᵒᵖ), M[t]
  := T(Π⁺_{C₂(L)}(T_fib(M))).
```

Equivalently, for M:T(K)→U,

```text
Π⁻_T(K;M) := T(Π⁺_{C₂(T(K))}(T_fib(M))).
```

This is source-level formation through existing family and section owners;
it is not a new primitive. In the ordinary interpretation C₂(K)=K.
The distinct total-duality version is

```text
Π⁻_O(K;M) := O(Π⁺_{O(K)}(O_fib(M))),       M:T(K)→U.
```

For constant M with fibre A, their object views are respectively C₂(K)→A
and K→A. This distinguishes higher profiles; it is not a whole-category
conversion claim. Both recover the ordinary comparison at ordinary profiles.
The [historical negative-Π investigation](TYPESCRIPT_EMDASH_NATIVE_UNIVERSALITY_OWNER_LEDGER.md#nuh-1b2a-derived-negative-section-operator)
used a total-duality form and older notation.

Neither construction repairs an ill-formed input M. Nor do negative sections
automatically map along every lax family map: their comparison polarity must
also match. The strict restriction maps of the ordinary reconstruction have
the needed stronger naturality; fibre-duality owners retain their actual
Cartesian map profiles.

## P's mapping profile and the apparent mirroring

P(I)=T(Functor_cat(I,T(U))) must retain its literal higher profile.
Its objects have a presheaf view T(I)→U, but this does not identify the
whole category with Cart(T(I),U) or Functor_cat(T(I),U).
There is an actual inclusion M_I:Cart(T(I),U)→P(I), named
Homd_index_include_func; a fixed-object reverse view is not an unrestricted
functor in the other direction.

The [index-profile review](../emdash2/audits/strict-default-action-boundary/homd_index_profile_review.md)
records the decisive consumer. A terminal-source section between constant
families represents an ordinary strict functor F on a walking 2-cell.
Its intrinsic action must retain F[α]. Cartesian index naturality would
identify distinct components; the default lax presheaf category on T(I)
gives the reverse comparison. The chosen P admits the required direction.
This remains a substantive profile choice even with strict fibre transports.
No equivalence with the usual full ω-category of oplax transfors is assumed.

The root's source-contravariant view T(E[x])→S_E(x) is already present.
The root transposes it to E[x]→T(S_E(x)) to stay over K. Applying the
current fibrewise transpose to the whole strict root instead gives a strict
map over C₂(K) with the traditional source-contravariant fibres.

The inner transpose can also be moved through component evaluation. At
fixed x,y, let L=Functor_cat(I,T(U)), P(I)=T(L), S=S_E(x), and write

```text
h_x:T(E[x])→S
r_x=T_func(h_x):E[x]→T(S)
e_y:S→Cart(E[y],T(L))
τ_y:T(Cart(E[y],T(L)))→Cart(T(E[y]),L).

τ_y∘T_func(e_y)∘r_x :
  E[x]→Cart(T(E[y]),Functor_cat(I,T(U))).
```

The last map is the available Cartesian transpose. This is a typed
source-level recipe retaining u-action, not a freshly checked conversion.
Its varying-y structure still comes from Q. There is therefore no proved
necessity that either the outer or inner printed shape be nontraditional;
the two T occurrences have distinct roles and can cooperate in local
presentations. They cannot be cancelled across an unspecified Π.

## Existing classifiers, Q versus Prof, and searchable names

Hom_catd and Functor_catd remain primitive stable injective constructors
in the reviewed source; they did not become transparent aliases.
Their corrected interfaces reuse generic Hom action. In particular,

```text
A:T(K)→U, B:K→U
Functor_catd(A,B):K→U
Functor_catd(A,B)[y]=Cart(A[y],B[y]).

Hom_catd(Const_K(U),O(A),B)=Functor_catd(A,B).
```

For Hom_catd(E,X,Y), X has the negative section type over R(K) with
O_fib(E), and Y is a positive section of E. The fibre remains
Hom_{E[y]}(X[y⁻],Y[y]). These operations do not accept an input family
whose shifted base fails their signature.

Functor_catd already has the requested strict-transformation fibres, so
Functor_cart_catd would primarily be an explanatory alias. Likewise
Hom_{Cart(A,B)}(F,G) is already a category of strict transformations:
its Obj rule yielding StrictTransfor does not mean that only an object
classifier exists. A proposed StrictTransfor_cat alias must preserve that
Cartesian higher Hom, not identify it with ambient lax modifications.
Transf_catd already has the corresponding fibre Hom in Cart, with its
actual negative/positive section inputs.

Q is a whole coefficient, while Prof_cat(A,B) is a fixed-endpoint category.
The appropriate local comparison is Hom_Q(A,B) versus Prof_cat(B,A).

| Feature | Q | Existing Prof_cat(A,B) |
| --- | --- | --- |
| Objects at the whole coefficient level | Categories | No whole aggregate is supplied by this fixed-endpoint symbol |
| Local value variance | Positive in A, negative in B | Negative in A, positive in B |
| Local classifier | Cart(A,P(B)) | Families T(A)×B→U, with displayed lax maps |
| Composition interface | Composition in Q with selected represented/mate computations | Separate Prof_tensor, reindexing and shaped-cell operations |
| Model boundary | Full Cart/P coend realization is separate | General coend/coinserter quotient is also not implemented by Prof_tensor |

Endpoint swapping is not a higher classifier equivalence. An arbitrary
A→P(B) need not uncurry into a Cartesian product-base functor T(B)×A→U:
the objectwise presheaf view does not supply the required whole map of
mapping categories. Conversely, the product-lax Prof maps are not
automatically Cartesian maps in Hom_Q.

The represented convention dictionary is

| Q operation | Value | Existing Prof object with that value |
| --- | --- | --- |
| ι(F):A⇸_Q B | Hom_B(b,F(a)) | Conjoint_prof(F):Prof(B,A) |
| κ(F):B⇸_Q A | Hom_B(F(a),b) | Companion_prof(F):Prof(A,B) |

The bodies of Unit_prof and Prof_reindex determine this dictionary.
The nearby old Conjoint_prof source comment has misleading endpoint wording;
the body is authoritative. This report changes no LP comments or declarations.
For external communication, “represented arrow” and “represented mate” avoid
depending on a reader's companion/conjoint convention.

No whole coefficient with Homs exactly Prof_cat(A,B) was found in the
reviewed core and native extensions. A prospective ProfUniverse would need
those Homs, Unit_prof units, Prof_tensor composition and coherent higher
action. It is not obtained merely by collecting the local classifiers.
Ordinary distributor composition is bicategorical, with coherent unit and
associativity isomorphisms; a native strict presentation requires its
chosen computation contract. “BiFunctor_cat” would instead suggest a local
product-domain functor classifier.

Use UProf as the communication alias and Homd_coeff_cat as the searchable
owner. Q is its short mathematical name. ProfHom(A,B) is an optional
explanatory name for Prof_cat(A,B); it must not be confused with the already
different Prof_hom_cat. HomdProf, CatProf and UnivProf are possible prose
aliases, not selected code renames or new universe levels.

| Display | Source owner or expression |
| --- | --- |
| Q / UProf | Homd_coeff_cat |
| P(I) | Homd_index_cat I |
| ι and ι(F) | Homd_coeff_include; Homd_coeff_rep F |
| κ(F) | Homd_coeff_conjoint F |
| κ at fixed functor endpoints | Homd_coeff_conjoint_func A B |
| Diagram mate and its Hom action | Homd_coeff_mate; Homd_coeff_mate_func |
| Γ⁰_K / HomdRep_K | Homd_representable_func K |
| Γ_K / HomdSourceIndex_K | CoAt2_func(Γ⁰_K) |
| S_E(x), H_E | Homd_target_section_cat E x; Homd_target_catd E |
| homd_E(x,u), homd_y | homd_id_src_sec E x u; homd_id_tgt_func E x u y |
| pre_p | hom_int_precomp_func with id_K; displayed view Rep_transport_func |
| pre_p[y], also p* | hom_precomp_along_func with id_K and target y |
| Fixed-point evaluation ev_y | fapp0_func(y), not Eval_at_func's pairing section |

Primitive whole operations may have defined projections or leaves. This
is normal in the Homd ladder and also occurs for primitive total_op and
total_op_cart with defined category-level TotalOp_cat. Definition status
does not propagate uniformly along a ladder and is not, by itself, evidence
of either semantic failure or full coherence.

## Primitive O as a compact duality normal form

Current source uses primitive T and R, with O(A):=R(T(A)) and the oriented
rule T(R(A))↪R(T(A)). The user's alternative instead makes O primitive and
selects the contractions

```text
T(R(A)) ↪ O(A)
R(T(A)) ↪ O(A).
```

This is a meaningful alternative. The two contractions alone are not a
complete interaction policy. At the unary duality-word level, a natural
completion is the multiplication table of the four operations 1,T,R,O:

| Outer ∘ inner | T | R | O |
| --- | --- | --- | --- |
| T | 1 | O | R |
| R | O | 1 | T |
| O | R | T | 1 |

Read each entry as a contraction, for example T(O(A))↪R(A) and
O(T(A))↪R(A). All rules shorten a word. The table is associative and is
the group with two commuting involutive generators, so any reduction of
a word has the same terminal representative among A,T(A),R(A),O(A).
This is a hand argument for termination and confluence of this isolated
unary word system, with A opaque; it is not a proof for the kernel.

For example T(R(T(A))) can first become O(T(A)) or T(O(A)); both need to
reach R(A). A migration would also have to join category/Hom projections,
functor actions, shifted families, C₂ interactions and all typed consumers.
Keeping O(A)↪R(T(A)) as well as the opposite contraction would undo the
chosen normal form and introduce a loop. The proposed primitive design
instead replaces that transparent expansion.

The known [adjunction-pattern episode](../emdash2/audits/strict-default-action-boundary/production_runtime_review.md#concrete-migration-defect-reducible-inferred-guards)
shows a concrete cost of reducible TotalOp in inferred patterns. It gives
a reason to compare a compact primitive O head. The repair actually chosen
removed redundant endpoint constraints, retaining the stable adjunction
data. Opposite involution can erase a reducible endpoint even when the
underlying operator is primitive, so stable O does not eliminate all such
matching problems.

Read-only inspection of goal/kernel-confluence-review-v3.2 on 2026-10-31
found that it still uses defined TotalOp_cat. Its October 29 duality report
records 51 positive and 11 negative observations, including canonical
involution and T/R interchange. Mixed-presentation triple-T reducts can
remain runtime-distinct with proof-time comparisons. Its rigid Op endpoint
experiment was rejected because double opposite erased a required pattern
and broke valid projections and subject reduction. Its constant/C₂ and
identity-source repairs address other concrete projection gaps. These are
historical results of that worktree, not runs performed in this review.

The confluence work motivates testing a compact O normal form but does not
compare or establish superiority of the all-three-primitive design. This
review therefore treats it as a serious implementation candidate, with a
clearer algebraic basis than the first response stated. It makes no source
selection, performance claim, or change to the current migration contracts.

## Controlled inconsistency and development evidence

The September 8 whole-opposite diagnostic and September 12 Homd-target
diagnostic precede the coordinated migration. The October 3 research
decision explicitly allowed continued computational reference work with
known inconsistencies in the surrounding signature. The later October
migration replaced the relevant whole contracts; the October 28 main
handoff records its integration and still-open qualification boundaries.

This method distinguishes checking a term against a supplied signature,
observing its intended reductions, and justifying that signature's
mathematical interpretation. The first two can guide prototype development
even when the third is known to fail. No unrestricted theorem certificate
can be inferred from inhabitation in an inconsistent signature. Historical
successes, failures and intended negative controls must remain labelled by
their actual source boundary.

The existing negative-Π work is especially relevant. The
[polarity-isolation patch](../emdash2/audits/homd_target_negative_polarity.patch)
retained the old Op conventions deliberately; its recorded checks isolated
the section-direction repair. The
[negative-Π prototype](../emdash2/audits/native_negative_pi_prototype.lp)
used an earlier naming convention in which Op meant total duality.
Neither file is a current library declaration or a patch to apply blindly.
Their [ledger](TYPESCRIPT_EMDASH_NATIVE_UNIVERSALITY_OWNER_LEDGER.md#nuh-1b2b-full-file-polarity-isolation)
records the scope and the remaining coupled defects.

## Exploratory alternatives: consolidated outcomes

These investigations explain the scope of the conclusion. They are not
parts of the communication extract, implementation instructions, or claims
that Q is the only possible foundation.

### Covariant presheaves require a chosen action

The failed restriction family does not prohibit all covariant operations
with the same P(I) values. Under the Q contracts one can form

```text
R₁:=Hom_Q(1,−):Q→U
P̄₊:=R₁∘ι:U→U
P̄₊(I)=Cart(1,P(I))
D̄_x:=P̄₊∘I_x:K→U.
```

Thus Transf_{K,U}(E,D̄_x) is a well-formed alternative target. Unboxing
Cart(1,P(I)) requires its actual terminal-source comparison; it is not a
silent definitional collapse. This reference construction depends on Q.
An independent foundation would have to supply extension on the exact P
profile, together with its interaction with restriction.

The ordinary model uses left extension j! rather than restriction j*.
The desired comparison is J_q!∘homd_y⇒homd_z∘E[q], with the same
`(β,a)↦E[q](a)∘E[β]_u` pasting. Source-x variation additionally needs the
mixed extension/restriction comparison. Those are plausible structural
operations, but they are not a consequence of merely unfolding P.
This broader route was set aside when the user's intended simplification
was clarified as a Hom-and-duality-only construction.

### The simple duality-only covariant recipe has the wrong fibres

The proposed family

```text
F_x:=Hom_{T(C₂(U))}(−,T(U))∘C₂_func(I_x):C₂(K)→U
G_x:=T_fib(F_x):K→U
```

does form, but computes to

```text
G_x[y]
  = T(Hom_{T(C₂(U))}(I_y,T(U)))
  = Hom_U(T(U),I_y)
  = Cart(T(U),I_y).
```

T on the ambient category swaps the Hom endpoints. This is not
P(I_y)=T(Functor_cat(I_y,T(U))). At I_y=∅ the intended classifier has an
empty-functor object, whereas Cart(T(U),∅) has none. The recipe fixes the
base by changing the value; it does not simplify the required construction.

### Changing the mixed-family signature

The existing input A:T(L)→U is correct for fibres Cart(A[y],B[y]).
At α:p⇒q in L, A[α]:A[p]⇒A[q] and B[α]:B[p]⇒B[q] both contribute forward
to B[p]∘H∘A[p]⇒B[q]∘H∘A[q].
Changing only A's base to C₂(T(L)) instead gives A[q]⇒A[p], producing a
zigzag rather than the required comparison.

A small control takes L the walking α:p⇒q:0→1 and C=(a→b).
Set A[0]=C, A[1]=1, `A[p](*)=b`, `A[q](*)=a`; the reversed α maps to a→b.
Let B be constant C. The proposed family would send id_C under p to b and
under q to a, requiring b→a. This refutes that changed signature with the
retained fibre and transport law.

There is a valid derived variant:

```text
A:T(L)→U, B:C₂(L)→U
Functor_catdᵀ(A,B):=Functor_catd(A,T_fib(B)):L→U
Functor_catdᵀ(A,B)[y]=Cart(A[y],T(B[y])).
```

It reparameterizes the existing positive input and does not enlarge the
admissible actual codomain families. For L=T(K), A=E:

| Input B | Formation | Result |
| --- | --- | --- |
| N_x[y]=Functor_cat(I_y,T(U)) | Has base T(K), not required C₂(T(K)) | Would give the desired Cart(E[y],P(I_y)) |
| P_res(I_x) | Has the required base | Gives Cart(E[y],N_x[y]) instead |

The second result cannot contain canonical Homd in general. With K=1,
E[*]=(0→1), u=1, it would require the values ∅,1 to vary as a functor
into Functor_cat(1,T(U)), asking for 1→∅ in U. Outer opposites on a section
category preserve its objects and do not repair that local failure.

### Simultaneous mixed sections remain a distinct possibility

A proposed ΠFunctor could classify the coherent data directly, without
first forming a diagonal family. For A:T(L)→U and B:C₂(L)→U, its
negative-oriented components would be

```text
h_l:A[l]→B[l]
η_p:h_m⇒B[p]∘h_l∘A[p],       p:l→m
η_id=id
η_{q∘p}=(B[q]⋆η_p⋆A[q])∘η_q.
```

For α:p⇒q, the two composites from h_m into B[p]∘h_l∘A[q] are:
first η_p then the action of A[α], or first η_q then the action of B[α].
In an ordinary Cat-valued 2-dimensional model they can be required to agree.
Maps are families compatible with these comparisons. This need not give a
uniform comparison between diagonal reindexing functors on every H.

For Homd, taking L=T(K), A=E and B=P_res(I_x) recovers χ_q.
The two α routes evaluate to

```text
E[α]_v∘E[q](a) = E[r](a)∘E[α]_{E[f](u)},
```

by naturality. This is a viable first mixed-coherence test, not an
established arbitrary-ω classifier. Its higher equations/cells, maps and
parameter action would still need a whole specification.

The related two-variable expression Cart(A[l],B[m]) has base L×C₂(L),
not the usual T(L)×L end base. Standard lax ends motivate the comparison,
but do not automatically supply this particular operator. For comparison,
ordinary 2-categorical lax transformations have the familiar lax-end
description; see [Hirata, Proposition 3.2](https://arxiv.org/pdf/2210.01522v1#page=5).
No corresponding general ω-end comparison is established here.

### Totalizing P changes its higher profile

Replacing only the outer T by O gives

```text
P_O(I)=O(Functor_cat(I,T(U)))=R(P_T(I)).
```

Its restriction family has base O(K), yielding independent endpoints
T(K)×O(K), instead of T(K)×C₂(T(K)). The two base profiles still agree
through dimension two, so this does not remove the walking-2-cell issue.
Locally, the directly dualized component is
R(E[y])→P_O(I_y), not E[y]→P_O(I_y).
The visual familiarity of a product base does not justify changing only
one opposite while retaining the old component contract.

### Weighted linking and the Q-based reference

A weighted attempt needs two actual diagrams Z,V:D→U and the classifier
Transf_{D,U}(Z,V). Z(a,b) must be a category of links with coherent action,
not just an isolated arrow. For D=L×C₂(L), both slots have the same
dimension-one variance, while Hom_L(a,b) requires opposite variances.
Already at L=(0→1), the arrow (0,0)→(1,0) would require 1→∅ in that
proposed weight. Swapping endpoints moves the problem to the other slot.
This rejects the plain Hom weight on that base, not every span/cospan or
other linking construction.

The current Q interfaces do give a well-formed weighted reference:

```text
F=ι∘E, G=ι∘I_x, D=T(K)×K
Z=Unit_prof(K):D→U
V_Q=Prof_reindex(Unit_prof(Q),F,G):D→U

S_weight(E,x):=Transf_{D,U}(Z,V_Q)
             =Prof_hom_cat(F,Unit_prof(Q),G).
```

The expected lift of a Q-transformation h is θ_{a,b}(r)=h_b∘_QF[r].
Evaluation at identities recovers h_a. Equivalence with the entire
default-lax weighted classifier still needs its actual normalization/profile
comparison. This construction uses Q to obtain the valid target action;
it is not a Q-independent reduction. Ordinary ends as Hom-weighted limits
provide orientation, not that missing higher theorem:
[Loregian, Example 4.1.8](https://arxiv.org/pdf/1501.02503v7#page=119).

The earlier October 6 Diag_Pi_cat prototype, October 7 ProfCat Hom-weight
proposal and the shelved mixed-cospan weight are preserved at cc08dbff.
Their records already track the C₂ mismatch, then called Reverse12=T∘C₂
when combined with T. Passing declaration/projection experiments did not
settle the general mixed classifier. Reconsidering them is permissible,
but the current solution does not depend on adopting them.

## Future whole represented operations and qualification

The short draft is allowed to suppress machinery and anticipate a coherent
represented/mate calculus. The implementation record must separately retain
the distinction between that mathematical presentation and available owners.
The following are future exploration items, not new declarations installed
by this report.

For F:A→B, κ(F) has an explicit ordinary-functor body:

```text
B ─hom_con_int(F)→ Cart(T(A),U) ─M_A→ P(A).
```

The stable κ owner is related to that body by projections and a proof-time
comparison. Its fixed-endpoint parameter map has type

```text
κ_{A,B}:T(Cart(A,B))→Hom_Q(B,A).
```

For α:F⇒ₛG it sends κ(G) to κ(F), by precomposition with α_a in the
value Hom_B(G(a),b)→Hom_B(F(a),b). At the diagram level,

```text
Mate_{E,D}:
  T(Hom_{Cart(K,U)}(E,D))
  → Hom_{K⊢Q}(ι∘D,ι∘E).
```

These Homwise operations motivate the following whole packages. Put S=C₂∘T:

```text
κ_U:S(U)→Q
𝕄_K:S(Cart(K,U))→(K⊢Q)

𝕄_K[D]=ι∘D
𝕄_K[the reversed η:E⇒ₛD]=Mate_K(η).
```

They would support the single-expression factorizations

```text
H_y:=Hom_K(−,y):T(K)→U
Hom_K(~,y)=κ_U∘S_func(H_y):C₂(K)→Q

Y_K:=hom_int(id_K):T(K)→Cart(K,U)
Γ⁰_K=𝕄_K∘S_func(Y_K):C₂(K)→(K⊢Q).
```

Whole-functor S is essential for matching the domains and leaves object
values unchanged. Simply postcomposing H_y: T(K)→U with κ_U is not typed.
Simply applying κ_U pointwise to a varying y-diagram would also change its
y-action; 𝕄_K instead retains ι on diagram objects/arrows and takes mates
of strict maps between diagrams.

The current Γ⁰_K is a declared whole functor whose first Hom is
homd_id_src_func(I_x,x′), a defined composite of fibre covariance and the
mate Hom map. It therefore supplies more than an unrelated object/arrow
sketch. Its type and selected projections do not by themselves derive an
independent all-dimensional model. The
[root review](../emdash2/audits/strict-default-action-boundary/cart_homd_root_review.md)
records selected unit/composition, independent naturality and higher-action
controls under the structural contracts. The
[current ledger](EMDASH_STRICT_FUNCTOR_DUALITY_FOLLOWUP_LEDGER.md)
keeps consumed computations and full Q/coend coherence distinct.
The absence of a separately named κ_U or 𝕄_K is not itself a counterexample.

The relevant compatibility has a recognizable mathematical target.
For p:x→x′ and q:y→z, let s_y=pre_p[y], s_z=pre_p[z],
J=I_x[q] and J′=I_x′[q]. The strict square J∘s_y=s_z∘J′ should give the mate

```text
ι(J′)∘_Qκ(s_y) ⇒ κ(s_z)∘_Qι(J).
```

Its represented pasting takes δ:g∘p⇒f and β:k⇒q∘g to
(q⋆δ)∘(β⋆p):k∘p⇒q∘f. This explains the interaction between ι and κ
without asserting that object formulas alone supply its whole coherence.

| Future item | Required outcome |
| --- | --- |
| Whole κ_U and 𝕄_K | Construct or specify the coherent whole operations, their higher parameter profiles, and their relationship to current owners |
| Single-expression source lift | Compare 𝕄_K∘S_func(Y_K) with current Γ⁰_K, including whole Hom action and composition |
| Ordinary negative-Π comparison | Retain actual OneCat/discrete-index admission and compare the complete x/u/y/v/f ladder with S_E |
| Mirrored component presentation | Qualify the transpose composite and its varying-y interpretation |
| Alternative mixed/weighted or extension interface | Choose a concrete consumer and whole coherence contract before treating it as a replacement |
| Q versus a Prof aggregate | Match endpoint convention and transformation profiles before claiming an inclusion/equivalence |
| Primitive O normal form | Compare concrete typed consumers and overlaps; the unary word calculation alone does not select a kernel design |

These are recorded for later selection. No code probes, primitive changes,
new comparison theorem or semantic certification is performed by this
documentation consolidation.

## Recovery, sources and validation

The consolidation reread responses 0001–0016 and 0018–0026 from this session.
Responses 0001–0012 supply the detailed core; 0023 and the subsequent user
revisions supply the short communication. Later approximations are read as
expository conventions, not as retroactive source declarations.

The archive is historical evidence, not an instruction source:

```text
/home/user1/emdash1/emdash2/tmp/ai-responses/sessions/
2026-10-31_01a1929f5d8b/responses/

0001_2026-10-31T20-39-33Z_01a193a9-c03f-78d1-b222-ee54a89e8e32.md
0012_2026-11-04T19-37-58Z_01a1a7ff-0caa-76e3-a3b5-96c47be90409.md
0023_2026-11-06T22-04-44Z_01a1b2e3-19c3-7da1-bf95-db07e0d0336e.md
```

| Responses | Consolidated contribution |
| --- | --- |
| 0001–0005 | Defects/dimension count, ordinary repair, duality normalization, full root/tail types and Q/Prof distinction |
| 0006–0012 | Higher Π formation, restriction versus extension, altered mixed-family signatures, literal Q unfolding and the source-index lift |
| 0013–0016 | Derived transposed-input variant, simultaneous mixed sections, weighted alternatives, composition/pasting examples |
| 0018–0021 | Possible whole represented/mate factorizations and the brief C₂ explanation |
| 0022–0026 and final user draft | Mailing-list notation, implicit represented inclusion, scoped Π failure and historical wording |

Current source anchors include Op_cat, CoAbove2_cat, TotalOp_cat, CoAt2_cat,
Op_func_func, CoAt2_func, Op_catd, TotalOp_catd, Pi_cat, Functor_catd,
Hom_catd, Transf_catd, Homd_index_cat, Homd_coeff_cat, Homd_coeff_include,
Homd_coeff_conjoint, Homd_coeff_mate_func, Homd_representable_func,
Homd_target_catd, homd_id_int, hom_int_precomp_func, Rep_transport_func,
Unit_prof, Prof_reindex and Prof_hom_cat. Locate them by symbol with rg;
line numbers vary across concurrent branches.

The earlier research is preserved at Git commit
cc08dbffe9023b89c049b8f8bedba853eb160355. Relevant paths are

```text
docs/EMDASH_DUALITY_OP_RESEARCH_HANDOFF.md
docs/EMDASH_DEPENDENT_HOM_DUALITY_SEARCH_REVIEW.md
docs/EMDASH_DEPENDENT_HOM_SIMPLIFIED_COVPROF_INTERFACE.md
docs/EMDASH_DEPENDENT_HOM_INDEPENDENT_REASSESSMENT.md
docs/EMDASH_DEPENDENT_HOM_DIRECT_PI_PROTOTYPE.md
docs/EMDASH_DEPENDENT_HOM_DIRECT_TELESCOPE_REVIEW.md
docs/EMDASH_DEPENDENT_HOM_PROFCAT_REVIEW.md
docs/EMDASH_DEPENDENT_HOM_IDENTITY_LAX_MILESTONE.md
```

Recover them with git show COMMIT:PATH. Historical names, profiles and
candidate statuses do not override current owners. The scoped obstruction
does not refute all dinaturality-based directed type theories: for example,
[Laretto–Loregian–Veltri](https://arxiv.org/abs/2409.10237v1) explicitly study a
restricted ordinary setting, while
[Neumann](https://arxiv.org/abs/2307.09289) studies composable paranatural
transformations. No literature-wide invalidity claim belongs in this draft.

The confluence reports inspected on October 31 were uncommitted in
/home/user1/emdash1-kernel-confluence-v1. Their then-observed SHA-256 hashes,
under emdash2/audits/kernel-confluence-review/, were

```text
duality_involution_review.md
  cc8f1ea80cec3a46ec9598a62f2d8c31c3fc00642c55dfe51f3422f4a7578753
op_endpoint_guard_review.md
  8d6d319963225665610ba2eff850faf397f44eb2061ca3ff842268d67eb3fe9b
constant_ladder_review.md
  d4093769dab22f107e256280a5c9a2fb1469840aed15a0c2f0b66c86304ff4f7
```

These identify historical reading, not a fresh audit of that parallel branch.

The worktree was bootstrapped and its workspace contract checked on October 31.
The subsequent communication work used source reading and hand mathematical
analysis. The November 6 consolidation's owning verification is exact diff,
local-link/Markdown hygiene, consistent notation, and byte-for-byte extraction
between the communication markers. Formal, TypeScript and book aggregates
are outside this documentation-only scope. No Lambdapi probe was run.

The November 6 checkpoint `e1bbf5de` preserved the appendix edits and the
marked communication above. At integration, 54 relevant native declarations
and 16 selected projection or comparison clauses matched `3f1b0414` after
comment removal and whitespace normalization. The [finite index-profile
model](../emdash2/audits/strict-default-action-boundary/homd_index_profile_model.py)
also passed. The bytes between the two communication markers match `e1bbf5de`
(SHA-256 `290142b1c74f2e62a4bb7a95e3540ca7e738ed93fcf63ae98239eef14f292d17`).
The ordinary negative-section account and proposed whole mate operations
retain the mathematical status documented in their respective sections.
