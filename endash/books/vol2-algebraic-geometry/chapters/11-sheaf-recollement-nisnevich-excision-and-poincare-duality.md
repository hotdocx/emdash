<a id="chapter-11"></a>

# Chapter 11. Sheaf Recollement, Nisnevich / Zariski Excision, and Poincaré Duality

Chapters 1, 3, and 7 developed Zariski and faithfully flat (`fppf`) descent (@vol2[chapter-1], @vol2[chapter-7]) together with algebraic Serre duality on $\mathbb{P}^1_R$ (@vol2[chapter-3]). In Grothendieck's *SGA 4* ([Grothendieck SGA 4](#ref-sga), @sga[4.IV.9.5], @sga[4.XVII.5], @sga[4.XVIII.3]) and Freitag–Kiehl's exposition of étale cohomology and the Weil conjectures ([Freitag–Kiehl 1988](#ref-freitag-kiehl), @weil[FK.I.8], @weil[thm_fk111_proper_base_change], @weil[FK.II.1]), these geometric phenomena are unified by the six operations of @vol1[chapter-18]: decomposing a scheme $X$ into a dense open $j : U \hookrightarrow X$ and closed complement $i : Z \hookrightarrow X$ induces an **open–closed recollement** and localization exact sequence, Nisnevich/Zariski elementary distinguished squares induce Mayer–Vietoris excision, and smooth proper morphisms satisfy **Verdier / Poincaré duality**.

> **Alignment Box 11.1 — Nine-Source Synthesis: Geometric Six-Functors, Recollement, Excision, & Poincaré Duality (@sga[4.XVII.5] / @weil[thm_fk111_proper_base_change] / @stacks[095T], @sga[4.IV.9.5] / @weil[FK.I.8] / @ha[A.8.1], @sga[4.XVIII.3] / @weil[FK.II.1] / @stacks[0A9P]).**
>
> - **Classical Point-Set Sheaf Skyscrapers vs. Constructive Trait & Excision Formalism:**
>   On $\mathrm{Spec}(V) = \{\eta, s\}$ for a discrete valuation ring (trait), a sheaf of $R$-modules is completely determined by global sections $F(X)$, generic-fiber sections $F(U)$, and restriction $\rho : F(X) \to F(U)$.
> - **Synthetic Realization in `endash` (`HigherAlgebra.SixFunctorsRecollement`, `0` axioms):**
>   1. **Trait Open–Closed Six-Functors (`SierpinskiSheaf`, `sierpJShriek`, `sierpILowerStar`, `sierp_iStar_jShriek_eq_zero`):**
>      Extension by zero $j_!(N) = (0, N, 0)$ satisfies $i^*(j_! N) = 0$ judgmentally and sits in the exact localization sequence $0 \to j_! j^* \mathcal{F} \to \mathcal{F} \to i_* i^* \mathcal{F} \to 0$ (`sierp_localization_comp_zero_on_X`, `sierp_localization_exact_iso_on_U`);
>   2. **Nisnevich / Zariski Mayer–Vietoris Excision (`cdExcision_kernel_equiv`):**
>      Identifies the Mayer–Vietoris difference kernel $\ker(\mathrm{res}_U - \mathrm{res}_V : \mathcal{F}(U) \oplus \mathcal{F}(V) \to \mathcal{F}(W))$ constructively with the sheaf gluing fiber product $\mathcal{F}(U) \times_{\mathcal{F}(W)} \mathcal{F}(V)$ (@stacks[0AH5] / @ha[6.1.3.9]);
>   3. **Verdier Intertwining & Poincaré Betti Symmetry (`verdier_intertwines_shriek_star_hom_equiv`, `poincare_curve_euler_formula`):**
>      Proves $\mathbb{D}_Y(f_! \mathcal{F}) \cong f_* \mathbb{D}_X(\mathcal{F})$ from the Projection Formula and derives $\chi(C) = 2 b_0 - b_1$ on self-dual curves ($b_0 = b_2$).
> - **Soundness Controls (`NC-20b` Part 1):**
>   `sierpinski_naive_base_change_fails` refutes naive base change $i^* j_* \stackrel{?}{\simeq} i^* j_!$ along non-proper open immersions ($U \times_X Z = \emptyset$), and `z2_verdier_biduality_fails` refutes underived biduality on torsion $\mathbb{Z}/2\mathbb{Z}$.

## 11.1 Trait Sheaf Recollement $0 \to j_! j^* \mathcal{F} \to \mathcal{F} \to i_* i^* \mathcal{F} \to 0$ and Nisnevich Excision

<!-- evidence:VOL2-CH11-SIERPINSKI-RECOLLEMENT-AND-EXCISION -->

On `SierpinskiSheaf R` (`F = (F_X, F_U, ρ : F_X -> F_U)`), open restriction $j^* \mathcal{F} = F_U$ and closed stalk $i^* \mathcal{F} = F_X$ admit explicit left and right adjoints: $j_! N = (0, N, 0)$, $j_* N = (N, N, \mathrm{id}_N)$, $i_* M = (M, 0, 0)$, and sections with closed support $i^! \mathcal{F} = \ker(\rho : F_X \to F_U)$ (`SierpIShriekCarrier`, @sga[4.IV.9.5] / @weil[FK.I.8]). While $U \times_X Z = \emptyset$ forces proper-support base change $i^*(j_! N) = 0$ (`sierp_iStar_jShriek_eq_zero`), direct image $j_* R = (R, R, \mathrm{id}_R)$ extends across the special point with $i^*(j_* R) = R \neq 0$ (`sierpinski_naive_base_change_fails`, @weil[thm_fk111_proper_base_change]).

Simultaneously, for any Zariski or Nisnevich elementary distinguished square (@stacks[0AH5] / @ha[6.1.3.9]) with restrictions $\mathrm{res}_U : \mathcal{F}(U) \to \mathcal{F}(W)$ and $\mathrm{res}_V : \mathcal{F}(V) \to \mathcal{F}(W)$, `cdExcision_kernel_equiv` proves $\ker(\mathrm{res}_U - \mathrm{res}_V) \simeq \mathcal{F}(U) \times_{\mathcal{F}(W)} \mathcal{F}(V)$, recovering the initial exact segment $0 \to \mathcal{F}(X) \to \mathcal{F}(U) \oplus \mathcal{F}(V) \to \mathcal{F}(W)$ of Mayer–Vietoris cohomology.

## 11.2 Formal Verdier Duality, Proper Base Change Pasting, and Poincaré Symmetry

<!-- evidence:VOL2-CH11-PROPER-BASE-CHANGE-AND-POINCARE -->

<!-- evidence:VOL2-CH11-NC20B1-NONPROPER-BC-REFUTATION -->

Applying @vol1[chapter-18]'s `verdier_intertwines_shriek_star_hom_equiv` to the proper structural morphism $p : X \to \mathrm{Spec}\,k$ ($p_! = p_*$ when $X$ is proper!) with $\omega_X = p^! \mathbf{1}_k$ recovers **global Verdier / Poincaré–Serre duality** $p_* \mathbb{D}_X(\mathcal{F}) \cong \mathbb{D}_k(p_* \mathcal{F})$ (@sga[4.XVIII.3] / @weil[FK.II.1] / @stacks[0A9P]), matching @vol2[chapter-3]'s explicit Serre duality $H^1(\mathbb{P}^1_R, \mathcal{O}(-n-2)) \simeq \mathrm{Hom}_R(H^0(\mathbb{P}^1_R, \mathcal{O}(n)), R)$ where $\omega_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2) = p^! R[-1]$!

```en
import HigherAlgebra.SixFunctorsRecollement
import AlgebraicGeometry.FlatnessFppfDescent

open HigherAlgebra
open AlgebraicGeometry

-- Exact open-closed localization stalk vanishing i^*(j_! N) = 0 on the Sierpiński trait,
-- Nisnevich/Zariski Mayer-Vietoris excision kernel equivalence, and NC-20b non-proper refutation:
theorem live_trait_shriek_stalk_zero (R : CommRing1) (N : RMod1 R) :
    sierpIStar R (sierpJShriek R N) = w3ZeroRMod R :=
  sierp_iStar_jShriek_eq_zero R N

def live_nisnevich_excision_kernel
    (R : CommRing1)
    (FU FV FW : RMod1 R)
    (hSetFW : IsSetGrpd (rmCar1 R FW))
    (resU : RModHom1 R FU FW)
    (resV : RModHom1 R FV FW) :
    (Sigma (uv : Prod (rmCar1 R FU) (rmCar1 R FV)),
      rmAdd1 R FW (resU.fst uv.fst) (@RMod1.neg R FW (resV.fst uv.snd)) = rmZero1 R FW) ≃ᵢ
    (Sigma (uv : Prod (rmCar1 R FU) (rmCar1 R FV)),
      resU.fst uv.fst = resV.fst uv.snd) :=
  cdExcision_kernel_equiv R FU FV FW hSetFW resU resV

theorem live_f2_naive_base_change_refuted
    (hIso :
      rmCar1 F2CommRing1 (sierpIStar F2CommRing1 (sierpJLowerStar F2CommRing1 (regularRMod1 F2CommRing1))) ≃ᵢ
        rmCar1 F2CommRing1 (sierpIStar F2CommRing1 (sierpJShriek F2CommRing1 (regularRMod1 F2CommRing1)))) :
    Empty :=
  sierpinski_naive_base_change_fails F2CommRing1 CategoryTheory.bool_false_ne_true hIso
```

```en invalid
import HigherAlgebra.SixFunctorsRecollement

open HigherAlgebra

-- NC-20b guard: forging naive non-proper base change i^*(j_* M) = i^*(j_! M) fails closed!
theorem invalid_sierpinski_nonproper_bc (R : CommRing1) :
    sierpIStar R (sierpJLowerStar R (regularRMod1 R)) =
      sierpIStar R (sierpJShriek R (regularRMod1 R)) :=
  rfl
```
