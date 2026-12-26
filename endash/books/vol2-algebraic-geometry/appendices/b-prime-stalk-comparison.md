<a id="appendix-b"></a>
<a id="appendix-prime-stalks"></a>

# Appendix B. Comparison with Classical Prime Spectra, Stalks $M_{\mathfrak{p}}$, and Spatiality

Throughout Chapters [1](#chapter-1)–[10](#chapter-10), Volume II develops schemes, quasi-coherent sheaves, $\mathrm{Pic}(\mathbb{P}^1_R) \simeq \mathbb{Z}$, Serre duality, synthetic tangent bundles $TX = X^{\mathbb{D}}$, Nakayama's lemma, faithfully flat `fppf` descent, Azumaya separability, $K_0(\mathbb{P}^1_R) \simeq \mathbb{Z} \oplus \mathbb{Z}$, and algebraic de Rham cohomology **entirely without prime-ideal stalks or `Classical.choice` / Zorn's lemma** (`printAxioms === []`). Nevertheless, relating functor-of-points and Zariski-locale geometry ([Grothendieck–Dieudonné 1960–1967](#ref-ega), @ega[I.1.1], @ega[I.1.2]; [Stacks](#ref-stacks), @stacks[00E0], @stacks[01I7], @stacks[01HR], @stacks[00CM]; [Cherubini et al. 2025](#ref-cherubini-synthetic)) to classical locally ringed spaces $(\lvert\mathrm{Spec}\,A\rvert, \mathcal{O}_{\mathrm{Spec}\,A})$ is essential for reading traditional algebraic geometry literature.

In `AlgebraicGeometry.FlatnessFppfDescent` (§4, `0` axioms), we formalize the exact **choice-free algebraic dictionary** connecting `SpecPts`, `ZariskiOpenPts`, prime ideals, prime filters, and localizations $A_{\mathfrak{p}}$, and delineate the precise logical boundary where Krull's theorem / Zorn's lemma enters!

---

## B.1 Choice-Free Prime-Ideal, Prime-Filter, and Stalk-Localization Dictionary

<!-- evidence:VOL2-APPB-PRIME-STALK-LOCALIZATION-BRIDGE -->

<!-- evidence:VOL2-APPB-NC19B1C-REDUCIBLE-IDEAL-NOT-PRIME -->

Even in purely constructive univalent foundations (`0` excluded middle, `0` choice), every concrete prime ideal $\mathfrak{p} \subset A$ or integral-domain point $\varphi : A \to K$ induces canonical functor-of-points and Zariski-open incidence data:

| Classical Prime-Stalk Concept | Constructive `endash` Formulation (`FlatnessFppfDescent.en`) | Verified `0`-Axiom Theorem |
| --- | --- | --- |
| Prime ideal $\mathfrak{p} \subsetneq A$ vs. Tierney–Joyal prime filter $F = A \setminus \mathfrak{p}$ | `PrimeIdeal1 A` (`1 ∉ p`, `a ∉ p → b ∉ p → ab ∉ p`) & `PrimeFilter1 A` (`1 ∈ F`, `0 ∉ F`, `f ∈ F ∧ g ∈ F ↔ fg ∈ F`) | `primeIdeal_complement_isPrimeFilter` ($\mathfrak{p} \mapsto A \setminus \mathfrak{p}$ is a multiplicative prime filter!) |
| Kernel $\ker(\varphi)$ of a field / domain point $\varphi \in (\mathrm{Spec}\,A)(K)$ | `IsIntegralDomain1 K` + `kerIdeal A K phi` | `ker_domain_point_isPrime` & `ker_f2_point_isPrime` ($\varphi \in (\mathrm{Spec}\,A)(K) \implies \ker(\varphi) : \mathrm{PrimeIdeal1}\,A$) |
| Stalk point $\iota_{\mathfrak{p}} : A \to A_{\mathfrak{p}}$ lying in basic open $D(f)$ iff $f \notin \mathfrak{p}$ | `StalkLocalization1 A P Ap iotaP` (`∀ f, CrIsUnit A_p (ι_p f) ≃ (f ∉ p)`) | **`stalk_point_in_zariskiOpen_iff`** ($\bigl(\sum_{x : D(f)(A_{\mathfrak{p}})} x.1 = \iota_{\mathfrak{p}}\bigr) \simeq (f \notin \mathfrak{p})$!) |
| Non-emptiness of $D(f)$ vs. nilpotence $\sqrt{(0)}$ (`Stacks 00CM`) | `LocFracEqZero R f a` ($\exists n,\; f^n a = 0$) | **`loc_one_eq_zero_iff_nilpotent`** ($1 = 0 \text{ in } A_f \iff \exists n : \mathbb{N},\; f^n = 0$) & `nilpotent_zariskiOpen_empty` ($f^n = 0 \implies D(f)(R) \to \mathrm{Empty}$ on $0_R \neq 1_R$) |
| Non-primality of reducible ideals (`NC-19b` Part 1c) | `f2ProdZeroIdeal` in $\mathbb{F}_2 \times \mathbb{F}_2$ | **`zeroIdeal_f2Prod_not_prime`** ($(1,0) \notin (0)$ and $(0,1) \notin (0)$, yet $(1,0)(0,1) = (0,0) \in (0)$!) |

---

## B.2 Where Classical Spatiality (Krull / Zorn) Sits Relative to Internal Functorial Geometry

Why does `endash` formulate Zariski covers via principal sieves $D_U(f) : \mathrm{Sheaf.Sieve}$ (@vol0[chapter-20], @vol2[chapter-1]), Nakayama via the determinant trick (`nakayama_det_trick_rank2`, @vol2[chapter-7]), and flatness via universal tensor witnesses (`IsFlatMod1`) rather than quantifying over *"for all prime ideals $\mathfrak{p} \in \mathrm{Spec}(A)$"*?

1. **The Constructive Forward Direction (`0` Axioms)**:
   Whenever $1 = \sum_{i=1}^k g_i f_i$ in $A$ (so $\{D(f_i)\}$ is an algebraic Zariski cover of $\mathrm{Spec}\,A$) and $\mathfrak{p}$ is *any* prime ideal (or $F$ any prime filter), at least one $f_i$ cannot lie in $\mathfrak{p}$ if $\mathfrak{p}$ is constructively anti-prime ($a + b \in F \implies a \in F \vee b \in F$). Even with the weaker classical negative formulation `PrimeIdeal1` (`ab ∈ p`, `a ∉ p`, `b ∉ p -> Empty`), `stalk_point_in_zariskiOpen_iff` proves $\iota_{\mathfrak{p}} \in D(f)(A_{\mathfrak{p}}) \iff f \notin \mathfrak{p}$, and `loc_one_eq_zero_iff_nilpotent` proves $1 = 0 \text{ in } A_f \iff f \text{ is nilpotent}$ with **zero choice**.
2. **The Classical Spatiality Converse (Krull's Theorem / Boolean Prime Ideal Theorem)**:
   The *converse* implication—that if $f$ is **not** nilpotent ($1 \neq 0$ in $A_f$), then there *exists* a prime ideal $\mathfrak{p} \subseteq A$ with $f \notin \mathfrak{p}$ ($\bigcap_{\mathfrak{p}} \mathfrak{p} = \sqrt{(0)}$, i.e. the Zariski locale has enough classical points!)—is equivalent over ZF to the **Boolean Prime Ideal Theorem (`BPI`)**, a non-constructive consequence of Zorn's lemma that fails in general Grothendieck $(\infty,1)$-topoi!
3. **Internal Universality Advantage**:
   Because every theorem in Volumes 0, I, and II avoids `BPI` and `Classical.choice`, every `checked` theorem in `endash` holds **internally in any Grothendieck / $(\infty,1)$-topos** (and computes concrete witnesses by NbE!), while instantaneously specializing to classical prime-stalk points $(A_{\mathfrak{p}}, M_{\mathfrak{p}})$ whenever a prime ideal $\mathfrak{p}$ or residue field $A \to \kappa(\mathfrak{p})$ is given (`ker_domain_point_isPrime`, `stalk_point_in_zariskiOpen_iff`).

```en
import AlgebraicGeometry.FlatnessFppfDescent

open HigherAlgebra
open AlgebraicGeometry

-- 0-axiom Classical Prime-Stalk Dictionary (Appendix B):
--   1. Every F_2-valued point φ ∈ Spec(A)(F_2) has a prime kernel ideal ker(φ);
--   2. A stalk localization ι_p : A -> A_p factors through D(f)(A_p) iff f ∉ p;
--   3. 1 = 0 in A_f iff f is nilpotent (∃ n, f^n = 0);
--   4. Reducible zero ideal (0) ⊂ F_2 × F_2 fails PrimeIdeal1 (NC-19b Part 1c)!
def live_f2_point_kernel_prime
    (A : SetCommRing1)
    (phi : SpecPts A F2SetCommRing1) :
    PrimeIdeal1 A :=
  ker_f2_point_isPrime A phi

def live_loc_collapse_iff_nilpotent
    (R : SetCommRing1)
    (f : scrCar R) :
    LocFracEqZero (scrRing R) f (crOne (scrRing R)) ≃ᵢ
      Sigma (n : Nat), crPow (scrRing R) f n = crZero (scrRing R) :=
  loc_one_eq_zero_iff_nilpotent R f
```
