<a id="chapter-7"></a>

# Chapter 7. Constructive Cayley–Hamilton / Nakayama, Flat Modules, and Faithfully Flat `fppf` Descent

Classical commutative algebra frequently invokes Zorn's lemma to construct maximal ideals before proving Nakayama's lemma, module flatness properties, or Grothendieck's faithfully flat descent (`SGA 1`, Exposé VIII). Yet every one of those pillars has a sharper, purely equational core! In this chapter (`AlgebraicGeometry.FlatnessFppfDescent`, `0` axioms), we prove the **constructive determinant-trick Cayley–Hamilton / Nakayama lemma**, formalize **functorial module flatness** (`IsFlatMod1`) and **faithfully flat modules** (`IsFaithfullyFlatMod1`), and prove **faithfully flat (`fppf`) Amitsur cosimplicial descent** via Volume I's split-coequalizer Barr–Beck monadicity (@vol1[chapter-8], @ha[4.7.3.5])—deferring the `0`-axiom dictionary to classical prime ideals and stalks $A_{\mathfrak{p}}$ to [Appendix B](#appendix-b).

> **Alignment Box 7.1 — Eight-Source Synthesis: Constructive Nakayama, Flatness, & `fppf` Amitsur Descent (@sga[1.VIII.1] / @ega[I.0.7], @ega[0.6.1] / @stacks[00DV], @stacks[00H9], @stacks[023M] / @ha[4.7.3.5] / @mathlib[RingTheory.Nakayama], @mathlib[Module.Flat]).**
>
> - **Classical Maximal-Ideal Nakayama & Cohomological Čech Descent ([Grothendieck SGA 1](#ref-sga), [Hartshorne 1977](#ref-hartshorne)):**
>   Uses Zorn's lemma to pick $\mathfrak{m} \supseteq \mathrm{Ann}(M)$ when $M \neq 0$, and reduces faithfully flat descent to $A \to B$ via faithfully flat base change to $B \to B \otimes_A B$.
> - **Choice-Free Constructive Realization in `endash` (`AlgebraicGeometry.FlatnessFppfDescent`, `0` axioms):**
>   1. **Determinant-Trick Nakayama (`nakayama_det_trick_rank1`, `nakayama_det_trick_rank2`, `nakayama_jacobson_vanish_rank2`):**
>      Given generators $m_k = \sum_j a_{kj} m_j$ with $a_{kj} \in I$, Cramer's cofactor expansion of $\det(\mathrm{id} - A) = 1 + \delta$ ($\delta \in I$) constructively annihilates every $x \in M$: $(1 + \delta) \cdot x = 0$. Whenever $I \subseteq \mathrm{Jac}(R)$ (`IsInJacobson1 : ∀ i ∈ I, 1 + i ∈ R^×`), inverting $1 + \delta$ forces $M = 0$ with **zero prime or maximal ideals**!
>   2. **Universal Tensor Witnesses & Flatness (`TensorProductWitness1`, `IsFlatMod1`, `fgProjective_isFlat`, `flat_torsionFree_regular`):**
>      Characterizes $M \otimes_R N$ universally via bilinear maps (`tensorWitness_unique_equiv`), proves $R$, $R^n$, direct sums, and retracts (**all finitely generated projective modules!**) are flat, and proves flat modules have zero $r$-torsion for every regular element $r \in R$.
>   3. **Amitsur Cosimplicial Descent & Barr–Beck (`amitsur_cosimplicial_descent_equiv`, `fppf_barr_beck_descent_iso`):**
>      Proves that split/retracted cosimplicial Amitsur cofaces $d^0, d^1 : B \otimes_A M \rightrightarrows B \otimes_A B \otimes_A M$ contract onto $M \xrightarrow{\sim} \mathrm{Eq}(d^0, d^1)$, descending along conservative faithfully flat pullback via Barr–Beck (@ha[4.7.3.5]).
> - **Non-Flat Torsion & Non-Jacobson Idempotent Guards (`NC-19b` Part 1a–b):**
>   Proves $\mathbb{Z}/2\mathbb{Z}$ is **not flat** over $\mathbb{Z}$ (`z2_not_flat_over_Z` via $2\mathbb{Z} \hookrightarrow \mathbb{Z}$) and proves idempotent ideals $e R = e^2 R \neq 0$ in $\mathbb{F}_2 \times \mathbb{F}_2$ refute naive Nakayama without `IsInJacobson1` (`nakayama_fails_without_jacobson_f2Prod`).

## 7.1 The Constructive Determinant Trick and Jacobson Nakayama Lemma

<!-- evidence:VOL2-CH7-DETERMINANT-TRICK-NAKAYAMA -->

Let $I : \mathrm{Ideal1}\,R$ be an ideal of a set-truncated commutative ring $R$ (@ega[I.0.7] / @stacks[00DV] / @mathlib[RingTheory.Nakayama]). We say $I$ lies in the **Jacobson radical** (`IsInJacobson1 R I`) when $1 + i \in R^\times$ for every $i \in I$. If $M$ is spanned by $(m_1, m_2)$ with $m_1 = a_{11} m_1 + a_{12} m_2$ and $m_2 = a_{21} m_1 + a_{22} m_2$ ($a_{ij} \in I$), setting

$$
\Delta \;:=\; (1 - a_{11})(1 - a_{22}) - a_{12} a_{21} \;=\; 1 + \underbrace{(-a_{11} - a_{22} + a_{11} a_{22} - a_{12} a_{21})}_{\delta \in I}
$$

(`nakayamaDelta2_mem`, `nakayamaDet2_expand`) yields $\Delta \cdot m_1 = \Delta \cdot m_2 = 0$ (`nakayama_cramer_annihilate`, `nakayama_det_trick_rank2`). Under `IsInJacobson1 R I`, $1 + \delta \in R^\times$, whence $x = 0$ for every $x \in M$ (`nakayama_jacobson_vanish_rank2`).

## 7.2 Flat Modules, Faithfully Flat `fppf` Amitsur Descent, and `NC-19b` Refutations

<!-- evidence:VOL2-CH7-FLAT-MODULES-PROJECTIVE-TORSIONFREE -->

<!-- evidence:VOL2-CH7-FAITHFULLY-FLAT-AMITSUR-DESCENT -->

<!-- evidence:VOL2-CH7-NC19B1-Z2-NONFLAT-AND-NONJACOBSON -->

A module $M$ is **flat** (`IsFlatMod1 R M`, @ega[0.6.1] / @stacks[00H9]) when $M \otimes_R - $ preserves injective $R$-linear maps across `TensorProductWitness1`. Constructive direct-sum and retract closure (`directSum_isFlat_of_witness`, `retract_flat_of_witness`) prove that $R^n$ (`freePow_isFlat`) and every finitely generated projective module (`fgProjective_isFlat`, @stacks[00HC]) are flat, and `flat_torsionFree_regular` (@stacks[00HK]) shows that if $\cdot r : R \hookrightarrow R$ is injective and $M$ is flat, then $r \cdot m = 0 \implies m = 0$. Specializing to $2 : \mathbb{Z} \hookrightarrow \mathbb{Z}$ (`int_mul2_injective`) immediately proves **$\mathbb{Z}/2\mathbb{Z}$ is not flat over $\mathbb{Z}$** (`z2_not_flat_over_Z`, `NC-19b` Part 1a, strengthening @vol1[chapter-10]'s `z2_not_dualizable_over_Z`!).

For an $A$-algebra $\varphi : A \to B$, the **Amitsur cosimplicial equalizer** (@sga[1.VIII.1] / @stacks[023M]):

$$
0 \;\longrightarrow\; M \;\xrightarrow{\;\eta_M\;}\; B \otimes_A M \;\underset{d^1}{\overset{d^0}{\rightrightarrows}}\; B \otimes_A (B \otimes_A M),
\qquad
d^0(b \otimes m) = 1 \otimes (b \otimes m),\quad d^1(b \otimes m) = b \otimes (1 \otimes m),
$$

admits a canonical contracting homotopy whenever $A \to B$ admits an $A$-linear retraction—which is *always* satisfied after faithfully flat base change $B \to B \otimes_A B$ via multiplication $\mu : B \otimes_A B \to B$! Combining `amitsur_cosimplicial_descent_equiv` with Volume I's Barr–Beck monadicity theorem (`fppf_barr_beck_descent_iso`, @vol1[chapter-8], @ha[4.7.3.5]), Chapter 1's unstraightened cloven Grothendieck fibration $\pi_{\mathrm{QCoh}} : \mathrm{QCoh}_{\mathrm{fib}} \to \mathrm{Aff}$ (`qcohPullbackPseudoFunctor`, `qcohFibClovenFibration`, @stacks[023T], @vol0[chapter-16]), and Kernel `v2.6.0`–`v2.7.0`'s native `StrictCat 1` scalar extension–restriction adjunction and first-class `PseudoFun` (`CategoryTheory.qcohNativeAdjunction`, `CategoryTheory.qcohNativePullbackPseudo`, `HigherCategory.QCohNativePseudoFun : LocallyFunctorialPseudoFun (Op AffSchemeCat) (CatNatural 1)` over `HigherCategory.AffSchemeCat` and `HigherCategory.RModCat`) establishes `0`-axiom `fppf` and pseudofunctorial chart module descent.

```en
import AlgebraicGeometry.FlatnessFppfDescent

open HigherAlgebra
open AlgebraicGeometry

-- Every f.g. projective R-module is flat (Stacks 00HC), whereas Z/2Z is provably NOT flat over Z,
-- and idempotent ideals in F_2 × F_2 refute Nakayama without the Jacobson hypothesis (NC-19b Part 1):
theorem live_fgProj_is_flat
    (R : SetCommRing1)
    (P : RMod1 (scrRing R))
    (hp : FGProjectiveDatum1 (scrRing R) P) :
    IsFlatMod1 R P :=
  fgProjective_isFlat R P hp

theorem live_z2_not_flat :
    IsFlatMod1 IntSetCommRing1 Z2ModOnZ -> Empty :=
  z2_not_flat_over_Z

theorem live_non_jacobson_counterexample :
    Prod
      ((true, false) = crMul F2ProdCommRing1 (true, false) (true, false))
      (IsInJacobson1 F2ProdSetRing1 f2IdempIdeal -> Empty) :=
  (nakayama_fails_without_jacobson_f2Prod.fst, nakayama_fails_without_jacobson_f2Prod.snd.snd)
```
