<a id="chapter-8"></a>

# Chapter 8. Azumaya Algebras, Matrix Progenerators, and Brauer Triviality on Schemes

Grothendieck's cohomological theory of the **Brauer group $\mathrm{Br}(X)$** (*Dix exposés* & *SGA 4*, [Grothendieck SGA 4](#ref-sga), @sga[4.IV.4]; @stacks[074E] / @mathlib[Algebra.Azumaya.Basic]) classifies **Azumaya $\mathcal{O}_X$-algebras**—locally free finite-rank $\mathcal{O}_X$-algebras $\mathcal{A}$ that become matrix algebras $M_n(\mathcal{O}_U)$ `fppf`/étale-locally, equivalently whose enveloping sandwich morphism $\mathcal{A} \otimes_{\mathcal{O}_X} \mathcal{A}^{\mathrm{op}} \to \mathcal{E}\mathrm{nd}_{\mathcal{O}_X}(\mathcal{A})$ is an isomorphism—modulo **Morita equivalence** ($\mathcal{A} \sim \mathcal{E}\mathrm{nd}_{\mathcal{O}_X}(\mathcal{E})$ for vector bundles $\mathcal{E}$ of everywhere positive rank, @vol1[chapter-15], @ha[4.8.4.1]).

In this chapter (`HigherAlgebra.MoritaAzumaya`, `0` axioms), we interpret Volume I Chapter 15's constructive matrix progenerators geometrically over $\mathrm{Spec}(R)$, establishing **triviality of $[M_2(\mathcal{O}_X)] = 1 \in \mathrm{Br}(X)$**, **sheafified center & trace descent**, and `NC-19b` (Part 2) separating global Morita equivalence from disconnected étale covers $\mathrm{Spec}(R) \sqcup \mathrm{Spec}(R) = \mathrm{Spec}(R \times R)$.

> **Alignment Box 8.1 — Eight-Source Synthesis: Azumaya Separability & Brauer Triviality (@sga[4.IV.4] / @ega[I.9.4] / @stacks[074D], @stacks[074E] / @ha[4.8.4.1], @ha[5.3.3.1] / @symmetry[2.24] / @mathlib[Algebra.Azumaya.Basic]).**
>
> - **Classical Étale $\mathrm{PGL}_n$-Gerbe Formulation ([Grothendieck SGA 4](#ref-sga), @stacks[074E]):**
>   Defines $\mathrm{Br}_{\mathrm{Az}}(X)$ via étale locally trivial $\mathrm{PGL}_n$-torsors ($1 \to \mathbb{G}_m \to \mathrm{GL}_n \to \mathrm{PGL}_n \to 1$) and identifies trivial Brauer classes with endomorphism algebras $\mathcal{E}\mathrm{nd}_{\mathcal{O}_X}(\mathcal{E})$.
> - **Constructive Functorial Realization in `endash` (`HigherAlgebra.MoritaAzumaya`, `0` axioms):**
>   1. **Split Azumaya Model $\mathcal{E}\mathrm{nd}_{\mathcal{O}_{\mathrm{Spec}\,R}}(\mathcal{O}^{\oplus 2}) \cong M_2(R)$ (`Mat2AssocRing1`, `morita_unit_equiv`, `morita_counit_equiv`):**
>      Constructs $\mathrm{QCoh}(\mathrm{Spec}\,R) \simeq \mathrm{Mod}_R \simeq \mathrm{Mod}_{M_2(R)}$ via the rank-2 vector bundle progenerator $\mathcal{E} = \mathcal{O}_{\mathrm{Spec}\,R}^{\oplus 2}$ (@vol2[chapter-2]) and proves $Z(M_2(R)) \simeq \Gamma(\mathrm{Spec}\,R, \mathcal{O}) = R$ (`mat2_center_equiv_base`);
>   2. **Enveloping Sandwich Isomorphism & Reduced Trace (`azumaya_mat2_sandwich_equiv`, `mat2_hh0_morita_invariance_equiv`):**
>      Proves $M_2(R) \otimes_R M_2(R)^{\mathrm{op}} \xrightarrow{\sim} \mathrm{End}_R(M_2(R))$ over *every* `SetCommRing1` (arbitrary characteristic, including char $2$!) and proves reduced trace induces $HH_0(M_2(R)) \xrightarrow{\sim} R$;
>   3. **Disconnected Cover Non-Morita Guard (`NC-19b` Part 2, `f2Prod_not_morita_equiv_f2`):**
>      Although $\mathrm{Spec}(\mathbb{F}_2 \times \mathbb{F}_2) \to \mathrm{Spec}(\mathbb{F}_2)$ is a finite étale cover (@vol2[chapter-6], `f2Etale_dEtale_at_f2`) and faithfully flat (@vol2[chapter-7]), $\mathbb{F}_2 \times \mathbb{F}_2$ is **not** Morita equivalent to $\mathbb{F}_2$ because $|H^0(\mathrm{Spec}(\mathbb{F}_2 \times \mathbb{F}_2), \mathcal{O})| = 4 \neq 2 = |H^0(\mathrm{Spec}(\mathbb{F}_2), \mathcal{O})|$!

## 8.1 Split Azumaya Sheaves $\mathcal{E}\mathrm{nd}(\mathcal{O}^{\oplus 2})$ and $\mathrm{QCoh}$ Morita Descent

<!-- evidence:VOL2-CH8-MATRIX-MORITA-AND-CENTER -->

Combining Chapter 1's affine equivalence $\mathrm{QCoh}(\mathrm{Spec}\,R) \simeq \mathrm{Mod}_R$ (@vol2[chapter-1], @ega[I.1.4] / @stacks[01I9]) with Chapter 2's vector-bundle / dualizability correspondence (@vol2[chapter-2], @ega[I.9.4] / @stacks[0B8N]), the rank-2 trivial bundle $\mathcal{E} = \mathcal{O}^{\oplus 2}$ has endomorphism algebra $M_2(R)$ (`Mat2AssocRing1 R`). By `morita_unit_equiv`, `morita_counit_equiv`, and `morita_hom_equiv` (@sga[4.IV.4] / @stacks[074D] / @ha[4.8.4.1]), tensoring with $\mathcal{E}$ identifies quasi-coherent $\mathcal{O}_{\mathrm{Spec}\,R}$-modules with left $M_2(\mathcal{O}_{\mathrm{Spec}\,R})$-modules, while `mat2_center_equiv_base` recovers global functions $R \simeq Z(M_2(R))$ from the center of the non-commutative endomorphism sheaf.

## 8.2 Enveloping Separability $M_2(R) \otimes_R M_2(R)^{\mathrm{op}} \simeq \mathrm{End}_R(M_2(R))$ and `NC-19b` Separation

<!-- evidence:VOL2-CH8-AZUMAYA-SEPARABILITY-AND-BRAUER -->

<!-- evidence:VOL2-CH8-NC19B2-ETALE-COVER-NONMORITA -->

A finite locally free $R$-algebra $A$ is **Azumaya** (@stacks[074E]) iff $A$ is faithful and $A \otimes_R A^{\mathrm{op}} \to \mathrm{End}_R(A)$ is an isomorphism of $R$-modules. For $A = M_2(R)$ (free of rank $4$ over $R$), `Mat2TensorOpCar R` has rank $16$ over $R$, and `azumaya_mat2_sandwich_equiv` proves that the sandwich evaluation $A \otimes B^{\mathrm{op}} \mapsto (X \mapsto A X B)$ is an isomorphism over *every* commutative ring $R$—confirming $[M_2(R)] = 1 \in \mathrm{Br}(\mathrm{Spec}\,R)$ alongside $HH_0(M_2(R)) \simeq R$ (`mat2_hh0_morita_invariance_equiv`, @ha[5.3.3.1] / @stacks[09PF]).

By contrast, for the disconnected étale cover $X' = \mathrm{Spec}(\mathbb{F}_2 \times \mathbb{F}_2) \to X = \mathrm{Spec}(\mathbb{F}_2)$, any Morita equivalence $\mathrm{Mod}_{\mathbb{F}_2 \times \mathbb{F}_2} \simeq \mathrm{Mod}_{\mathbb{F}_2}$ would induce an equivalence on centers $\Gamma(X', \mathcal{O}_{X'}) \simeq \Gamma(X, \mathcal{O}_X)$, which `f2Prod_not_morita_equiv_f2` refutes via Pigeonhole ($4 \neq 2$, @symmetry[2.24]).

```en
import HigherAlgebra.MoritaAzumaya

open AlgebraicGeometry
open HigherAlgebra

-- Azumaya separability M_2(R) ⊗_R M_2(R)^{op} ≃ End_R(M_2(R)) ([M_2(R)] = 1 in Br(Spec R))
-- vs. NC-19b refutation of Morita equivalence between Spec(F_2 × F_2) and Spec(F_2):
def live_spec_brauer_trivial (R : SetCommRing1) :
    Mat2TensorOpCar (scrRing R) ≃ᵢ
      RModHom1 (scrRing R) (Mat2RMod1 (scrRing R)) (Mat2RMod1 (scrRing R)) :=
  azumaya_mat2_sandwich_equiv R

theorem live_etale_cover_not_morita :
    (RingCenter1 (crRing F4F2ProdCommRing1) ≃ᵢ RingCenter1 F2AssocRing) -> Empty :=
  f2Prod_not_morita_equiv_f2
```
