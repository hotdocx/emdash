<a id="chapter-17"></a>

# Chapter 17. Truncated Spheres, Loop Probes And Classifier Obstructions

A bound on the dimension of a type says when its iterated path types
become propositions. What can it tell us about the group of loops?
Start with two points, suspend once and truncate to a 1-type.
The answer distinguishes truncating paths from imposing an equation
on the generator.

We then compare two obstructions to classification. For orientation
see @hct[15.10], @hct[thm:full-no-classifier], @hct[A.1],
@hct[A.2] and @hct[A.3]. In each calculation the hypotheses specify
exactly what information a code would recover.

## 17.1 Suspensions And The Order Of A Loop

Let $S^0$ be the two-point type, pointed at false. Set

$$
X_r=\lVert\Sigma^r S^0\rVert_r.
$$

The index of `Trunc` counts from propositions. Thus $X_r$ uses
the index $r+1$. The operations `Spectra.iterSuspPointed` and
`Realizability.iterSuspBool` give the underlying pointed sequence.
`Realizability.TruncatedSphere` and
`Realizability.truncatedSphere_isTrunc` construct the type and
prove the bound uniformly in $r$ (@vol0[chapter-7]).

At $r=1$, first map the Circle into the suspension of the two
points, then apply truncation. For the reverse map, use the
inverse of `Realizability.circleEquivSuspS0`. We may extend it
over the truncation since the Circle is a 1-type. One inverse
law holds on the points of the suspension by the original
comparison. The other follows by truncation induction into an
equality of elements of $X_1$. This yields
`Realizability.circle_equiv_first_sphere`.

Write $i$ for the resulting map from the Circle and $r$ for its
retraction. To read back a loop $p$ at $i(x)$ use the path
$h_x:r(i(x))=x$ at **both** ends. The loop

$$
 h_x^{-1}\cdot\operatorname{ap}_r(p)\cdot h_x
$$

is based at $x$, with concatenation here in traversal order.
On $\operatorname{ap}_i(q)$ it recovers $q$ by path induction.
Let $t$ be the image of the generating loop. Then $t\cdot t$
reads back to a loop of winding number two, whereas reflexivity
reads back to winding number zero. The winding calculation is
the one from @vol0[chapter-26].

> **Formal status — checked.** `Realizability.readDoubleTurn`
> computes the winding number by a path. The contradiction in
> `Realizability.sphereTurn_square_ne_refl` uses the distinct
> integer codes. `Realizability.first_sphere_not_exponent_two`
> refutes a square law for every loop at every point.

Consequently $X_1$ cannot be a delooping of the group of order
two. Every element of that group squares to the identity.
A proof of the truncation bound would be valid for either
space. It does not determine which group we have.

If $D$ is a set, any loop at $d:D$ equals reflexivity. For any
probe $D\to\mathsf{Circle}$ its image is therefore trivial
(`Realizability.discrete_probe_loop_trivial`). The Circle itself
separates the generator from reflexivity
(`Realizability.circle_probe_separates_loop`, @hct[A.1]).
This distinction between free inversion and truncation also
appears in @vol0[chapter-27].

<!-- evidence:VOL3-CH17-KC2-TOWER-AND-PROBES -->

## 17.2 Two Precise Obstructions

Write $L(Q)=\sum_{q:Q}\lVert q=q\rVert_0$. Suppose Boolean
predicates on $L(Q)$ admit an encoding into $L(Q)$ with a decoder
that recovers each value at every input. If two codes agree,
applying the decoder and using function extensionality identifies
the predicates. Thus the code is injective. The localized
obstruction assumes `Realizability.NoBoolPowersetInjection`
for this particular $L(Q)$ and reaches a contradiction.

The second argument has no cardinality premise. Given a small
type $Q$ and $E:Q\to\mathcal U$, suppose every family
$F:Q\to\mathcal U$ admits some $q$ with $E(q)\simeq F(q)$.
Set $F(q)=(E(q)\to\mathbf 0)$. Either direction of the
equivalence can now be used at the same $q$. If
$a:P\to\neg P$ and $b:\neg P\to P$, put
$n(p)=a(p)(p)$. Then $n(b(n))$ is a contradiction.
Each $F(q)$ is a proposition, so even restricting to such
families and asking only for both implications is impossible.

> **Formal status — checked.** `Realizability.classifier_obstruction_localized`
> uses the retraction and anti-injection hypothesis.
> `Realizability.classifier_obstruction_unconditional`
> and `Realizability.prop_classifier_obstruction_unconditional`
> use `Realizability.no_biImp_neg`. To apply either argument
> to a proposed categorical classifier, one must extract the
> relevant coding hypothesis from its universal property.

<!-- evidence:VOL3-CH17-NO-CLASSIFIER-THEOREMS -->

```en
import Realizability.ClassifierObstruction

namespace Vol3.Ch17

theorem sphere_trunc_and_probe_separation :
    Prod
      (forall (r : Nat), IsTruncFromProp (Nat.succ r) (Realizability.TruncatedSphere r))
      ((congrArg (fun (z : Circle) => z) Circle.loop = (rfl : Circle.base = Circle.base)) -> Empty) :=
  (Realizability.truncatedSphere_isTrunc, Realizability.circle_probe_separates_loop)

theorem circleAtOne : Circle ≃ᵢ Realizability.TruncatedSphere 1 :=
  Realizability.circle_equiv_first_sphere

theorem doubleTurn :
    (Realizability.sphereTurn ∙ Realizability.sphereTurn) = rfl -> Empty :=
  Realizability.sphereTurn_square_ne_refl

end Vol3.Ch17
```
