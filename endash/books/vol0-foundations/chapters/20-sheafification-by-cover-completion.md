<a id="chapter-20"></a>

# 20. Sheafification By Cover Completion

Suppose several observations on $U$ agree wherever one refines
another. Can we add a global section realizing them without changing
the maps into a sheaf? The first part asks for a constructor. The
second part constrains every use of that constructor.

We work with a small strict category $K$. Use its local core
$\mathcal K$, which retains the objects, arrows and composition of
$K$ and uses paths between parallel arrows for the next cells.
Replacing a directed Hom by its path presentation here is a choice
of site. No invertibility of a directed comparison in $K$ follows.
Let $J$ specify covers and their stability under pullback as in
Section 19.2. We can in particular use the corresponding data of
a Grothendieck topology.

## 20.1 From A Condition To A Construction

Let $P:\mathcal K^{\mathrm{op}}\to\mathsf{Grpd}(0)$ be a
presheaf of small types. Write $p^*s$ for restriction of a section
along $p:V\to U$. A matching family $m$ of a presheaf $X$ on a sieve
$R$ assigns a section $m_p:X(V)$ to each $p\in R$. It comes with
paths $q^*m_p=m_{p\circ q}$ for further restrictions. The subscript
suppresses a proof of membership. Two such proofs agree since
membership is a proposition.

Write $\rho_{R,X}:X(U)\to\operatorname{Match}_X(R)$ for
$s\mapsto(p\mapsto p^*s)$. The sheaf condition asks for an inverse
with both laws whenever $R$ covers. Our construction produces a
presheaf $aP$ whose values are **sets**, with a map
$\eta_P:P\to aP$. Even when the input has higher paths, the output
has this explicit bound.

Return inserts an old section. Glue amalgamates a matching family
in $aP$ itself. Put $g_R(m)=\operatorname{glue}(R,m,1_U)$, with
the cover witness understood. The silent path says

$$
g_R(\rho_{R,aP}(s))=s.
\tag{20.1}
$$

This return/glue/silent pattern is conceptually adapted from
Pierre-Marie Pédrot's computational account of free sheaves in
[*Pursuing Shtuck*](#ref-pedrot-shtuck). A branching computation
that just reads back a section can be removed. The formula already
supplies one inverse law. To recover the other we have to change
the covering question.

## 20.2 One Glue Operation Over All Questions

The last argument of glue deserves attention. For $m$ on a
covering sieve $R$ of $U$, let $\alpha:V\to U$ be **any** arrow.
The term $\operatorname{glue}(R,m,\alpha)$ belongs to $aP(V)$.
We need no proof that $\alpha$ belongs to $R$. Restriction along
$\beta:W\to V$ computes by composition,

$$
\beta^*\operatorname{glue}(R,m,\alpha)
\equiv\operatorname{glue}(R,m,\alpha\circ\beta).
\tag{20.2}
$$

This computation retains the original sieve. To move the sieve
itself, take its pullback $\alpha^*R$. Stability gives the new
cover witness. Each member $p$ of the pullback gives a member
$\alpha\circ p$ of $R$, so $(\alpha^*m)_p=m_{\alpha\circ p}$.
The pullback path compares two ways to obtain a section over $V$,

$$
\operatorname{glue}(R,m,\alpha)=g_{\alpha^*R}(\alpha^*m).
\tag{20.3}
$$

<!-- evidence:DIRECT-COVER-COMPLETION-HIT -->

> **Formal status — checked.** `DIRECT-COVER-COMPLETION-HIT`.
> The signature admits return, glue, the set bound and paths
> for (20.1) and (20.3). Formula (20.2) is a computation.
> The locality proof below uses all three. These are rules
> of a higher inductive construction. Verifying their use
> does not construct a model of the rules.

## 20.3 Why The Completion Is Local

Fix $p:V\to U$ **in** $R$. By closure, $p\circ q$ belongs
to $R$ for every $q$ into $V$. Thus $p^*R$ is maximal at
every probe. In fact we can work with that very pullback without
identifying two packages of sieve data. At any member $q$,

$$
(p^*m)_q=m_{p\circ q}=q^*m_p
              =\rho_{p^*R,aP}(m_p)_q .
$$

Function extensionality compares the assignments. Sethood of
$aP$ makes their compatibility proofs proposition-valued, so
the two matching families agree. We can now calculate

$$
\begin{aligned}
(\rho_{R,aP}(g_R(m)))_p
 &\equiv\operatorname{glue}(R,m,p)\\
 &=g_{p^*R}(p^*m)\\
 &=g_{p^*R}(\rho_{p^*R,aP}(m_p))\\
 &=m_p .
\end{aligned}
\tag{20.4}
$$

Again the result assembles into equality of matching families.
The first step used restriction, the second pullback, the third
the matching law, and the last silent cancellation.

**Theorem 20.1 (locality of cover completion).** Under the site
hypotheses above, $aP$ is a set-valued sheaf. Glue at an identity
is a quasi-inverse to restriction on every designated cover.

<!-- evidence:DIRECT-COVER-COMPLETION-LOCALITY -->

> **Formal status — checked.** `DIRECT-COVER-COMPLETION-LOCALITY`.
> `Sheaf.member_pullback_is_maximal` is the sieve calculation.
> `Sheaf.sheafify_locality_pointwise` checks (20.4).
> `Sheaf.sheafify_is_sheaf` combines it with (20.1).

## 20.4 The Recursor

Take a set-valued sheaf $Y$ and a presheaf map $h:P\to Y$.
A map here consists of functions on sections and paths witnessing
commutation with restriction. The sheaf structure supplies an
amalgamation function $b_R$ in $Y$ for each cover. Recursion
extends $h$ to $\bar h:aP\to Y$ by the rules

$$
\begin{aligned}
\bar h_U(\eta_{P,U}(x))&\equiv h_U(x),\\
\bar h_V(\operatorname{glue}(R,m,\alpha))
 &\equiv\alpha^* b_R(\bar h m).
\end{aligned}
\tag{20.5}
$$

To build $\bar h m$, apply the recursor to each $m_p$. The
matching equation for the result first uses naturality of the
recursive map along $q$, then its action on $q^*m_p=m_{p\circ q}$.
This explains why a family of functions with no naturality paths
would be insufficient input. The last restriction in (20.5) is
the action of $Y$ on the original $\alpha$.

**Theorem 20.2 (free local completion).** For such $Y$, restriction
along the unit and extension by recursion give inverse data

$$
\operatorname{PshHom}(aP,Y)\simeq_{\mathrm i}
\operatorname{PshHom}(P,Y).
\tag{20.6}
$$

The first computation in (20.5) gives agreement after
precomposition. The uniqueness principle compares two maps from
$aP$ agreeing on returns. Apply it to a given map and the extension
of its restriction. The target set condition again lets us retain
the naturality fields in the equality of maps.

<!-- evidence:DIRECT-COVER-COMPLETION-UNIVERSALITY -->

> **Formal status — checked.** `DIRECT-COVER-COMPLETION-UNIVERSALITY`.
> `Sheaf.sheafify_universal_equiv` gives (20.6) on `Sheaf.PshHom`
> with both the set and sheaf hypotheses on $Y$. The recursor and
> its uniqueness principle are part of the trusted signature.

## 20.5 From The Universal Property To A Reflector

For $f:P\to Q$, extend $\eta_Q f$ to $aP\to aQ$. For an identity,
this map and the identity of $aP$ agree after restriction along
$\eta_P$. For a composite, either way of extending restricts to
the given composite followed by the unit. Uniqueness therefore
gives the two functor laws.

**Theorem 20.3 (reflection into set-valued sheaves).** On a fixed
site as above the target of the unit is local and maps to every
set-valued sheaf are classified by (20.6). In particular applying
completion twice gives the same sections up to equivalence.

Take $Y=aP$ in (20.6), with input presheaf $aP$. The identity
extends to a retraction $a(aP)\to aP$ of the second unit.
Precompose the other composite by that unit. It agrees with the
unit itself, so uniqueness gives the other inverse law.

<!-- evidence:CAT-VALUED-SHEAFIFICATION-REFLECTOR -->
<!-- evidence:SHEAFIFY-IDEMPOTENT-CCC -->

> **Formal status — formal consequence.** The reflector description
> uses Theorems 20.1–20.2. The checked results under
> `CAT-VALUED-SHEAFIFICATION-REFLECTOR` and `SHEAFIFY-IDEMPOTENT-CCC`
> give the mapping property and pointwise inverse data for
> idempotence, the terminal object and binary products
> (`Sheaf.sheafify_idempotent_equiv`, `Sheaf.sheafify_preserves_terminal`,
> `Sheaf.sheafify_preserves_binary_prod`). The historical label
> refers to the broader question discussed in Chapter 19.

## 20.6 Categorical Semantics As An Executable Language

Consider the exponential $Y^X$ for arbitrary $X$ and a set-valued
sheaf $Y$. A section at $U$ evaluates at every $f:V\to U$ and
$x:X(V)$ to give an element of $Y(V)$. Restricting along $q:W\to V$
must agree with evaluating at $f\circ q$ and $q^*x$. To glue
such sections, pull the original cover back along $f$ and evaluate
the given family on restrictions of $x$. Amalgamate in $Y$.
Uniqueness in $Y$ gives compatibility with $q$.

> **Formal status — checked.** `Sheaf.psh_exp_is_sheaf` uses the
> set and sheaf hypotheses on $Y$. It does not require $X$ to be
> a sheaf. At higher targets, the paths in this presentation could
> themselves carry data requiring further compatibility.

The empty presheaf illustrates why the site matters. If the empty
sieve covers $U$, there is one matching family to amalgamate on it.
By locality the completed empty presheaf has contractible value
there. Conversely, under the library's nondegeneracy hypothesis, a
section of the completed empty presheaf would give an element of the
empty type.

> **Formal status — checked.** The two cases are
> `Sheaf.degenerate_empty_cover_collapses_to_unit` and
> `Sheaf.non_degenerate_empty_sheafify_consistent`.

## 20.7 What Has And Has Not Been Completed

The computation on a glued section separates three issues. The
presheaf action composes arrows. A path compares two different
presentations of a pullback. The inverse laws compare matching
families using sethood. This last step explains the scope of the
result. A corresponding result for category-valued presheaves
would need to compare transformations of matching families and
their higher cells. Section 29.11 shows why the choice of
transformation changes even a representable mapping problem.

Preservation of terminal objects and binary products leaves
preservation of equalizers open here. Change of site and comparison
with the classical plus construction also require further arguments.
A sheaf of rings needs operations compatible with restriction and
proofs of the ring equations. The next chapter takes up the algebra
of such examples, beginning with the universal properties behind
the invertibility sieve of Chapter 18.
