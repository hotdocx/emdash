<a id="chapter-8"></a>

# Chapter 8. Algebras, Modules, Relative Tensor Products, and Barr–Beck Monadicity

In *Higher Algebra* Chapters 3 and 4, Lurie develops commutative algebra objects
`CAlg(C)` (@ha[3.2.4.7] / @kerodon[01BN]), associative algebras and module
categories `LMod_A(C)` / `RMod_A(C)` / `BMod_{A,B}(C)` with the **relative tensor
product** $M \otimes_A N$ (@ha[4.4.2.8] / @kerodon[01BA]), and the
**Barr–Beck–Lurie monadicity theorem** together with **Beck–Chevalley** base
change (@ha[4.7.3.5] / @kerodon[01C5] / @stacks[09V6]).

In this chapter we informalize `HigherAlgebra.AlgebrasModules` and
`HigherAlgebra.BarrBeck` (`0` axioms), building on Volume 0's monad and
adjunction calculus (@vol0[chapter-12]), commutative algebra (@vol0[chapter-21]),
and HoTT `Pushout` / `Trunc0` colimits (@vol0[chapter-30]).

> **Alignment Box 8.1 — Multi-Source Synthesis: `Alg`/`CAlg`, $M \otimes_A N$, & Barr–Beck (@ha[3.2.4.7], @ha[4.4.2.8], @ha[4.7.3.5] / @kerodon[01BN] / @kerodon[01C5] / @stacks[09V6] / @cisinski[6.4] / @mathlib[CategoryTheory.Monad.Monadicity]).**
>
> - **Classical Operadic & Simplicial Approach (*Higher Algebra* Ch. 3–4, [Stacks](#ref-stacks) `09V6`, [Mathlib](#ref-mathlib)):**
>   Commutative algebra coproducts are constructed via $\mathrm{Fin}_*$-operadic
>   pushouts, relative tensor products via geometric realization of simplicial
>   Bar objects, and Barr–Beck monadicity via $U$-split $\Delta^{\mathrm{op}}$-colimits.
> - **Synthetic `endash` Formulation (`HigherAlgebra.AlgebrasModules`, `HigherAlgebra.BarrBeck`, `0` axioms):**
>   1. `AssocAlg` and `CommAlg` formalize associative and commutative algebras;
>      `tensorCommAlg` uses middle-four interchange (`commAlg_middle_four`) to
>      prove the exact universal coproduct equivalence
>      `commAlg_tensor_coproduct_universal_equiv`
>      ($\mathrm{Hom}_{\mathrm{CAlg}}(A \otimes B, C) \simeq \mathrm{Hom}_{\mathrm{CAlg}}(A, C) \times \mathrm{Hom}_{\mathrm{CAlg}}(B, C)$);
>   2. `LMod`, `RMod`, `BMod`, `FreeLMod` (`free_lmod_adjunction_equiv`), and
>      `RelTensorSet` construct $M \otimes_A N$ directly from `Pushout` + `Trunc0`,
>      proving `relTensor_universal_equiv` ($A$-balanced bilinear maps) and the
>      scalar extension–restriction adjunction `scalar_ext_res_adjunction_equiv`
>      ($S \otimes_R - \dashv \mathrm{Res}^S_R$);
>   3. `EilenbergMooreCat1` and `SplitCoequalizer1` establish absolute split
>      coequalizer universality (`splitCoeq_desc_fac`, `splitCoeq_desc_uniq`),
>      the canonical $U$-split presentation `emAlg_canonical_split_coequalizer`
>      of every $T$-algebra, conservative counit reflection
>      `barr_beck_reflect_counit_iso`, and the **Beck–Chevalley** mate
>      transformation `beck_chevalley_mate` (`beck_chevalley_adjunct_recover`).
> - **Anti-Collapse Soundness Controls (`NC-15b` Part 2):**
>   - `Mat2F2AssocAlg` ($M_2(\mathbb{F}_2)$) inhabits `AssocAlg` while
>     `mat2F2_not_commutative` proves $E_{12} E_{21} \neq E_{21} E_{12}$, refuting
>     `CommAlg` collapse; and
>   - `constUnitPoset_not_conservative` proves $\mathrm{Const}_{\mathbf{1}} : (0 \to 1) \to \mathbf{1}$
>     sends a non-isomorphism to $\mathrm{id}_*$, refuting `IsConservative1`!

## 8.1 Associative Algebras, Commutative Algebras, and Tensor Coproducts

In `HigherAlgebra.AlgebrasModules`, `AssocAlg` packages a set-level additive
Abelian group carrier with associative bilinear multiplication and two-sided unit,
and `CommAlg` refines `AssocAlg` by commutativity $a b = b a$ (@stacks[00CR],
@mathlib[Algebra.Category.CommAlgCat]). Given $A, B : \mathrm{CommAlg}$,
multiplication on $A \otimes B$ requires the **middle-four interchange**
$(a_1 \otimes b_1)(a_2 \otimes b_2) = (a_1 a_2) \otimes (b_1 b_2)$ (`commAlg_middle_four`),
which holds precisely because $B$ and the target $C$ commute! Theorem
`commAlg_tensor_coproduct_universal_equiv` (@ha[3.2.4.7], @kerodon[01BN]) proves:

$$
\mathrm{CommAlgHom}(A \otimes B,\, C)
\;\simeq\;
\mathrm{CommAlgHom}(A, C) \times \mathrm{CommAlgHom}(B, C).
$$

Conversely, the concrete $2 \times 2$ matrix ring $M_2(\mathbb{F}_2)$
(`Mat2F2AssocAlg`) satisfies all `AssocAlg` laws by decidable `Bool` exhaustion
while `mat2F2_not_commutative` refutes commutativity (`NC-15b` Part 2a).
<!-- evidence:VOL1-CH8-ASSOC-COMM-ALG-COPRODUCT -->

## 8.2 Modules, Relative Tensor Product $M \otimes_A N$, and Change of Scalars

For an associative algebra $A$, `LMod A`, `RMod A`, and `BMod A B` formalize
left, right, and bimodules (`regularBMod` equips $A$ with its canonical
$(A, A)$-bimodule structure), and `free_lmod_adjunction_equiv` proves the free
module adjunction $\mathrm{LModHom}(A \otimes X, M) \simeq (X \to M)$.

Given $M : \mathrm{RMod}(A)$ and $N : \mathrm{LMod}(A)$, `RelTensorSet A M N`
constructs the **relative tensor product** $M \otimes_A N$ (@ha[4.4.2.8],
@kerodon[01BA], @stacks[00CV]) as the `Trunc0` set-coequalizer (`Pushout`)
identifying $(m \cdot a, n) = (m, a \cdot n)$ (`relTensor_balanced`):

1. **Universal Property (`relTensor_universal_equiv`):** maps $(M \otimes_A N) \to Z$
   into any 0-type $Z$ correspond bijectively to $A$-balanced maps
   $\beta : M \times N \to Z$ satisfying $\beta(m \cdot a, n) = \beta(m, a \cdot n)$;
2. **Extension $\dashv$ Restriction of Scalars (`scalar_ext_res_adjunction_equiv`):**
   along any algebra morphism $\phi : R \to S$, base-changing $M : \mathrm{LMod}(R)$
   to $S \otimes_R M$ is left adjoint to restriction $\mathrm{Res}^S_R(N)$:

$$
\mathrm{LMod}_S(S \otimes_R M,\, N)
\;\simeq\;
\mathrm{LMod}_R\bigl(M,\, \mathrm{Res}^S_R(N)\bigr).
$$
<!-- evidence:VOL1-CH8-MODULES-RELATIVE-TENSOR-SCALARS -->

## 8.3 Split Coequalizers And The Beck–Chevalley Transformation

The question here is which parts of a monadicity argument already
work for a split fork. The following calculations take the monad,
the adjunctions and the indicated invertibility hypotheses as
inputs. Deducing an equivalence of higher categories of algebras
for arbitrary weak endpoints would require more than these results.

Let $T = (T, \eta, \mu)$ be a monad on $\mathcal{C}$ (`Monad1`, @vol0[chapter-12])
with Eilenberg–Moore category $\mathrm{Alg}_T(\mathcal{C})$ (`EilenbergMooreCat1`).
In `HigherAlgebra.BarrBeck` (@ha[4.7.3.5], @kerodon[01C5], @stacks[09V6],
@cisinski[6.4], @mathlib[CategoryTheory.Monad.Monadicity]):

- **Absolute Split Coequalizers (`SplitCoequalizer1`):** every split fork
  $X_1 \rightrightarrows X_0 \xrightarrow{e} Q$ with sections $s, t$ automatically
  satisfies existence (`splitCoeq_desc_fac`) and uniqueness (`splitCoeq_desc_uniq`)
  of mediating morphisms—and is preserved by *every* functor;
- **Canonical Barr–Beck Presentation (`emAlg_canonical_split_coequalizer`):**
  for every $(A, \alpha) \in \mathrm{Alg}_T(\mathcal{C})$, the underlying fork
  $U(T^2 A \underset{T\alpha}{\overset{\mu_A}{\rightrightarrows}} TA \xrightarrow{\alpha} A)$
  carries an explicit splitting via $\eta_A$ and $\eta_{TA}$;
- **Conservative Reflection (`barr_beck_reflect_counit_iso`):** when $U : \mathcal{D} \to \mathcal{C}$
  is conservative and $U(\varepsilon_D)$ is invertible on reconstructed split
  coequalizers, $\varepsilon_D$ is itself an isomorphism in $\mathcal{D}$
  (whereas non-conservative `constUnitPoset` fails `IsConservative1` in
  `constUnitPoset_not_conservative`, `NC-15b` Part 2b);
- **Beck–Chevalley Mate (`beck_chevalley_mate` & `beck_chevalley_adjunct_recover`):**
  for any commuting square equipped with left adjoints $L_1 \dashv R_1$ and
  $L_2 \dashv R_2$, the canonical mate $L_2 u^* \Rightarrow v^* L_1$ recovers
  the transposed counit composite.
<!-- evidence:VOL1-CH8-BARR-BECK-AND-BECK-CHEVALLEY -->

### What remains visible after forgetting coherence?

Take a groupoid presentation with object type and arrow types that may
themselves have higher paths. A tensor is a functor from the product.
It preserves composition of pairs of arrows. The associator and both
unitors are natural transformations, as is the binary comparison of a
monoidal map. An icon has a naturality square for every source arrow.

These laws rule out two tempting examples. On the one-object presentation
with Boolean arrows composed by XOR, AND takes the pairs $(1,0)$ and
$(0,1)$ to zero, yet takes their composite to one.
`andCannotBeTensor` derives a contradiction from such a tensor. The
identity map and the zero map agree on the object. Naturality at the
nonzero arrow alone rules out an icon (`identityZeroNoIcon`).

The split spine presentation carries the same monoidal data, with chosen
coordinates for $X_n$ at every $n$. Each normalized level is a product
of groupoid presentations. A map stores a whole family of functors
and a path from the coordinatewise action. An icon carries the corresponding
family of natural transformations. Path induction gives the inverse laws
for these two mapping types (`mapEquiv` and `iconEquiv`). Composition is
checked on the monoidal laws, on arrows with their endpoints at every
arity (`splitEdgeComp`) and on components of transformations
(`spineVertical`). The comparison concerns split spines. Extending it
to arbitrary coherent simplicial diagrams remains open.

For the constant functor $C_2 \to BC_2$, the binary comparisons
$c_0(x,y)=0$ and $c_1(x,y)=xy$ have the same underlying map. At $(1,1)$
the coboundary of a normalized 1-cochain vanishes, whereas $c_1(1,1)=1$.
The unit equation supplies the normalization. Both presentations detect
the obstruction (`c2ToBC2_h2_not_monoidally_equiv` and
`c2ToBC2Segal_h2_not_equiv`). One dimension higher, the associator
$\omega(x,y,z)=xyz$ satisfies the pentagon (`dwOmega3_pentagon`).
Any trivialization over the identity would give a forbidden 2-cochain
(`dwAssociator_no_id_trivialization`).

One can check that agreement persists at every level. A map on spines
acts coordinate by coordinate. Transporting it along the two chosen spine
equivalences gives the map on level $n$. The inverse law for the target
equivalence gives the commuting square. For the two cocycle choices the
level functions agree by reflexivity, even though their multiplication
comparisons differ.

```en
import HigherAlgebra.AssociativeHigherAlgebraComparison

namespace SpineMap
open HigherAlgebra

def level {X Y : ReducedAssocSegalGroupoid}
    (F : ReducedAssocSegalMap X Y) (n : Nat) (x : @ReducedAssocSegalGroupoid.Xn X n) :
    @ReducedAssocSegalGroupoid.Xn Y n := onLevels X Y F n x

theorem commutes {X Y : ReducedAssocSegalGroupoid}
    (F : ReducedAssocSegalMap X Y) (n : Nat) (x : @ReducedAssocSegalGroupoid.Xn X n) :
    let u := @ReducedAssocSegalGroupoid.segalSpineEquiv X n
    let v := @ReducedAssocSegalGroupoid.segalSpineEquiv Y n
    v.fst (@level X Y F n x) = @GMap.obj
      (spine (@ReducedAssocSegalGroupoid.X1 X) n)
      (spine (@ReducedAssocSegalGroupoid.X1 Y) n) (F.snd.fst n) (u.fst x) :=
  levelCommutes X Y F n x

theorem sameLevels (n : Nat)
    (x : @ReducedAssocSegalGroupoid.Xn c2DiscSegal n) :
    @level c2DiscSegal bc2Segal c2ToBC2TrivialSegalMap n x =
    @level c2DiscSegal bc2Segal c2ToBC2TwistedSegalMap n x := rfl

end SpineMap
#print axioms SpineMap.commutes
#print axioms SpineMap.sameLevels
```

List concatenation satisfies the pentagon and triangle for any space $X$.
Based path induction constructs its functorial action and the naturality
of the constraints. The fold into a monoidal presentation also carries a
whole arrow action and a natural binary comparison (`listTensorator`).
Singleton lists and head with a default exhibit the circle as a retract
of its list space, so `listCircle_not_isSet` rules out set truncation
of the carrier. For set-valued monoids the full homomorphism equivalence is
`freeList_setMonoidHom_universal_equiv`. The construction
`trunc0ListMonoidObj` recovers the set-level monoid on truncation.

### Changing a cell in the algebra

Fix an endofunctor h of B. Composition gives left multiplication by h
in the strict endomorphism category. Apply it over a generic movement
and keep the result as a transformation. A modification m between two
parallel transformations gives a square with identity sides. Evaluating
the square at x yields the action of h on m[x]. The endpoints by
themselves do not determine this result.

For lists of points in a space, take a lawful monoidal map with its
actual tensorator. Its two endpoints form a section over the walking
arrow. The forward comparison of dependent Hom, evaluated on an
identity, gives back the tensorator. One can also vary a letter in the
input of the product. In the circle example the empty left word and
the identity monoidal map expose the original letter. Reading its
head distinguishes a loop from reflexivity.

```en
import HigherAlgebra.DirectedEndomorphismAction
import HigherAlgebra.UntruncatedWordAction
namespace TensorObservation

def multiply (B : StrictCat 0) (h : Obj (AlgebraAction.End B)) :=
  edgeAction ((AlgebraAction.product B).map0 h)

theorem keepLoop (p : Circle.base = Circle.base) :
  HigherAlgebra.readLetter p = p :=
  HigherAlgebra.letterBeta p

end TensorObservation
#print axioms AlgebraAction.tensorOverBeta
#print axioms HigherAlgebra.recoveredTensorBeta
#print axioms HigherAlgebra.changingLetter
```

The first example uses strict exchange. The second uses the paths
and law data of the monoidal presentation. The existence of an
operation on objects alone would not justify the tensorator or its
coherence.

### The space of extensions of a word map

Fix a generator map $f:X \to Y$, a unit $e$ and a multiplication $m$ on
$Y$. An extension is a function $g$ on words together with the paths
$e=g([])$ and $m(f(x),g(t))=g(x::t)$. It is important to compare the
paths too. List induction first gives a path from the fold to $g$ on
each word. Function extensionality assembles these paths. The two recursion
equations then identify the transported witnesses with the given ones.
Thus every fibre over $f$ is contractible, without a set assumption on $Y$.

```en
namespace WordExtension
open HigherAlgebra
open HigherCategory

def Laws {X Y : Type} (e : Y) (k : X -> Y -> Y)
    (g : List X -> Y) : Type :=
  Prod (e = g ([] : List X))
    (forall (x : X) (t : List X), k x (g t) = g (x :: t))

def Extension {X Y : Type} (e : Y) (k : X -> Y -> Y) : Type :=
  Sigma (g : List X -> Y), Laws e k g

def fold {X Y : Type} (e : Y) (k : X -> Y -> Y) (t : List X) : Y :=
  cc3ListRec (fun (_ : List X) => Y) e
    (fun (x : X) (_ : List X) (a : Y) => k x a) t

def center {X Y : Type} (e : Y) (k : X -> Y -> Y) : Extension e k :=
  (fold e k, (rfl, fun (x : X) (t : List X) => rfl))

def atWord {X Y : Type} {f g : List X -> Y}
    (p : f = g) (t : List X) : f t = g t :=
  (Spectra.__funextEquiv (List X) Y f g).fst p t

theorem extensionPath {X Y : Type} (e : Y) (k : X -> Y -> Y)
    (g : List X -> Y) (p : fold e k = g) :
    forall (w : Laws e k g),
      atWord p ([] : List X) = w.fst ->
      (forall (x : X) (t : List X),
        atWord p (x :: t) =
          Eq.trans (congrArg (k x) (atWord p t)) (w.snd x t)) ->
      center e k = (g, w) :=
  Eq.rec (List X -> Y) (fold e k)
    (fun (h : List X -> Y) (q : fold e k = h) =>
      forall (w : Laws e k h),
        atWord q ([] : List X) = w.fst ->
        (forall (x : X) (t : List X),
          atWord q (x :: t) =
            Eq.trans (congrArg (k x) (atWord q t)) (w.snd x t)) ->
        center e k = (h, w))
    (fun (w : Laws e k (fold e k)) (hn : (rfl : e = e) = w.fst)
      (hc : forall (x : X) (t : List X),
        (rfl : k x (fold e k t) = k x (fold e k t)) =
          Eq.trans rfl (w.snd x t)) =>
      let unitLaws := (center e k).snd
      let c : unitLaws.snd = w.snd := by
        funext x t
        exact Eq.trans (hc x t) (ks5_path_trans_refl_left (w.snd x t))
      congrArg (fun (u : Laws e k (fold e k)) =>
        ((fold e k, u) : Extension e k)) (cc3_prod_eq unitLaws w hn c))
    g p

theorem uniqueExtension {X Y : Type} (e : Y) (k : X -> Y -> Y)
    (v : Extension e k) : center e k = v :=
  let h : forall (t : List X), fold e k t = v.fst t :=
    cc3ListRec (fun (t : List X) => fold e k t = v.fst t)
      v.snd.fst
      (fun (x : X) (t : List X) (ih : fold e k t = v.fst t) =>
        Eq.trans (congrArg (k x) ih) (v.snd.snd x t))
  let p := (Spectra.__funextEquiv (List X) Y (fold e k) v.fst).snd.fst h
  extensionPath e k v.fst p v.snd rfl (fun (x : X) (t : List X) => rfl)

end WordExtension
```

Projection to the generators is therefore an equivalence. When $e$ is a
right unit, the actual function on words recovers the generators as well.
For a singleton, the cons law identifies $g([x])$ with $m(f(x),g([]))$.
Substituting the empty-word equation and applying the right unit law gives
$f(x)$. The map in `restrictEquiv` evaluates on singleton lists.

```en
namespace WordExtension
open HigherAlgebra
open HigherCategory

def WordMap (X Y : Type) (e : Y) (m : Y -> Y -> Y) : Type :=
  Sigma (f : X -> Y), Extension e (fun (x : X) => m (f x))

def wordMapEquiv (X Y : Type) (e : Y) (m : Y -> Y -> Y) :
    WordMap X Y e m ≃ᵢ (X -> Y) :=
  ((fun (w : WordMap X Y e m) => w.fst),
    ((fun (f : X -> Y) =>
        (f, center e (fun (x : X) => m (f x)))),
      ((fun (w : WordMap X Y e m) =>
          let k := fun (x : X) => m (w.fst x)
          congrArg (fun (u : Extension e k) =>
            ((w.fst, u) : WordMap X Y e m)) (uniqueExtension e k w.snd)),
        fun (_ : X -> Y) => rfl)))

def singletonMap {X Y : Type} {e : Y} {m : Y -> Y -> Y}
    (w : WordMap X Y e m) (x : X) : Y :=
  w.snd.fst (x :: ([] : List X))

theorem recover (X Y : Type) (e : Y) (m : Y -> Y -> Y)
    (right : forall (y : Y), m y e = y) (w : WordMap X Y e m) :
    w.fst = @singletonMap X Y e m w := by
  funext x
  exact Eq.trans (Eq.symm (right (w.fst x)))
    (Eq.trans (congrArg (m (w.fst x)) w.snd.snd.fst)
      (w.snd.snd.snd x ([] : List X)))

def restrictEquiv (X Y : Type) (e : Y) (m : Y -> Y -> Y)
    (right : forall (y : Y), m y e = y) :
    WordMap X Y e m ≃ᵢ (X -> Y) :=
  let q := wordMapEquiv X Y e m
  let h := recover X Y e m right
  (@singletonMap X Y e m, (q.snd.fst,
    ((fun (w : WordMap X Y e m) =>
      Eq.trans (congrArg q.snd.fst (Eq.symm (h w))) (q.snd.snd.fst w)),
     fun (f : X -> Y) => Eq.symm (h (q.snd.fst f)))))

end WordExtension
#print axioms WordExtension.restrictEquiv
```

In the pointed monoidal presentation, the inverse is the usual fold.
The comparison on concatenation comes from `freeListExtend_mulIso2` by
transport along the uniqueness path. The last examples show that a
singleton has no right inverse and maps on a single generator into lists
of circles still carry higher paths. Identifying this recursive presentation
with the mapping space of arbitrary higher operads remains a separate
comparison problem.

```en
namespace WordExtension
open HigherAlgebra
open HigherCategory

def toMonoid (X : Type) (M : PointedOneObjGroupoidMonoid) : Type :=
  WordMap X (@GroupoidCore1.GObj (@PointedOneObjGroupoidMonoid.G M))
    (@PointedOneObjGroupoidMonoid.unit1 M)
    (@PointedOneObjGroupoidMonoid.mul1 M)

def universal (X : Type) (M : PointedOneObjGroupoidMonoid) :
    toMonoid X M ≃ᵢ
      (X -> @GroupoidCore1.GObj (@PointedOneObjGroupoidMonoid.G M)) :=
  wordMapEquiv X (@GroupoidCore1.GObj (@PointedOneObjGroupoidMonoid.G M))
    (@PointedOneObjGroupoidMonoid.unit1 M)
    (@PointedOneObjGroupoidMonoid.mul1 M)

theorem extend_beta (X : Type) (M : PointedOneObjGroupoidMonoid)
    (f : X -> @GroupoidCore1.GObj (@PointedOneObjGroupoidMonoid.G M)) :
    ((universal X M).snd.fst f).snd.fst = freeListExtend X M f := rfl

def multiplicative (X : Type) (M : PointedOneObjGroupoidMonoid)
    (w : toMonoid X M) (s t : List X) :
    @GroupoidCore1.GHom (@PointedOneObjGroupoidMonoid.G M)
      (@PointedOneObjGroupoidMonoid.mul1 M (w.snd.fst s) (w.snd.fst t))
      (w.snd.fst (cc3ListAppend X s t)) :=
  let q := universal X M
  Eq.rec (toMonoid X M) (q.snd.fst w.fst)
    (fun (v : toMonoid X M) (_ : q.snd.fst w.fst = v) =>
      @GroupoidCore1.GHom (@PointedOneObjGroupoidMonoid.G M)
        (@PointedOneObjGroupoidMonoid.mul1 M (v.snd.fst s) (v.snd.fst t))
        (v.snd.fst (cc3ListAppend X s t)))
    (freeListExtend_mulIso2 X M w.fst s t)
    w (q.snd.snd.fst w)

theorem noRightInverse (X : Type) (x : X) (t : List X)
    (p : cc3ListAppend X (x :: ([] : List X)) t = ([] : List X)) :
    Empty :=
  let test := cc3ListRec (fun (_ : List X) => Bool) false
    (fun (_ : X) (_ : List X) (_ : Bool) => true)
  let bad : true = false := congrArg test p
  Eq.rec Bool true
    (fun (b : Bool) (_ : true = b) =>
      Bool.rec (fun (_ : Bool) => Type) Empty Unit b)
    tt false bad

theorem higherPaths
    (s : IsSetGrpd (toMonoid Unit (freeListSpaceE1Monoid Circle))) :
    Empty :=
  let q := universal Unit (freeListSpaceE1Monoid Circle)
  listCircle_not_isSet
    (retract_isSet s
      (fun (t : List Circle) => q.snd.fst (fun (_ : Unit) => t))
      (fun (w : toMonoid Unit (freeListSpaceE1Monoid Circle)) => q.fst w tt)
      (fun (_ : List Circle) => rfl))

end WordExtension

#print axioms WordExtension.universal
#print axioms WordExtension.higherPaths
#print axioms WordExtension.multiplicative
#print axioms WordExtension.noRightInverse
```

## 8.4 Verified Literate `.en` Session

```en
import HigherAlgebra.AlgebrasModules
import HigherAlgebra.BarrBeck

#check HigherAlgebra.commAlg_tensor_coproduct_universal_equiv
#check HigherAlgebra.relTensor_universal_equiv
#check HigherAlgebra.scalar_ext_res_adjunction_equiv
#check HigherAlgebra.emAlg_canonical_split_coequalizer
#check HigherAlgebra.barr_beck_reflect_counit_iso
#check HigherAlgebra.beck_chevalley_mate
#print axioms HigherAlgebra.barr_beck_reflect_counit_iso
```

Attempting to promote the non-commutative matrix algebra $M_2(\mathbb{F}_2)$ to
`CommAlg` by reflexivity fails closed in the kernel (`NC-15b` Part 2a):

```en invalid
-- NC-15b Part 2a: M_2(F_2) multiplication is NOT commutative!
def badMat2Comm : HigherAlgebra.CommAlg :=
  HigherAlgebra.CommAlg.mk HigherAlgebra.Mat2F2AssocAlg (fun X Y => rfl)
```
