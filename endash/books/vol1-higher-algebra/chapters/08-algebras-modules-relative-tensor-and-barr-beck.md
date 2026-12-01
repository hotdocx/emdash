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

## 8.3 Barr–Beck Monadicity and the Beck–Chevalley Transformation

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
  the transposed counit composite cleanly.
<!-- evidence:VOL1-CH8-BARR-BECK-AND-BECK-CHEVALLEY -->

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
