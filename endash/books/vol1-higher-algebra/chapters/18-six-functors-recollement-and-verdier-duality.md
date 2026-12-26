<a id="chapter-18"></a>

# 18. Abstract Six-Functor Formalisms, Recollement, and Formal Verdier Duality

Across topology, algebraic geometry, and higher category theory ([Grothendieck SGA 4](#ref-sga), @sga[4.XVII.5]; [Freitag–Kiehl 1988](#ref-freitag-kiehl), @weil[FK.I.11]; [Beilinson–Bernstein–Deligne 1982](#ref-bbd), @ha[A.8.1]; @stacks[0F4X]), cohomology with and without compact supports is governed by **Grothendieck's six operations** $(\otimes, [-,-], f^*, f_*, f_!, f^!)$. Rather than reproving projection, base-change, localization, and duality ad hoc for each topology, abstract six-functor theory isolates their purely categorical core in closed symmetric monoidal categories (@vol1[chapter-7], @vol1[chapter-10]).

In this chapter (`HigherAlgebra.SixFunctorsRecollement`, `0` axioms), we formalize `SixFunctorMorphism1`, prove the **Projection Formula** via closed monoidal mates, prove vertical and horizontal pasting of **Proper Base Change squares**, establish **Open–Closed Recollement** ($j_! \dashv j^* \dashv j_*$, $i^* \dashv i_* \dashv i^!$) and Mayer–Vietoris excision, and prove **universal Verdier shriek–star intertwining** $\mathbb{D}_Y(f_! F) \cong f_* \mathbb{D}_X(F)$!

---

## 18.1 Closed Monoidal Mate Calculus, the Projection Formula, and Proper Base Change Pasting

<!-- evidence:VOL1-CH18-SIX-FUNCTORS-PROJECTION-AND-PBC -->

Given closed monoidal categories `(MX, CX)` and `(MY, CY)` (@ha[2.1.3.1]), a **six-functor morphism** `SixFunctorMorphism1 MX MY CX CY` packages $(f^* \dashv f_*)$ (`starAdj`), $(f_! \dashv f^!)$ (`shriekAdj`), and the closed internal-Homriek exchange isomorphism $[f^* B, f^! C] \xrightarrow{\sim} f^! [B, C]$ (`ihomShriekExchange`, @sga[4.XVII.5] / @weil[FK.I.11]):

1. **Universal Projection Formula (`sixFunctor_projection_formula_hom_equiv`)**:
   Chaining `(f_! ⊣ f^!)` $\to$ `CX.tensorHomEquiv` $\to$ `ihomShriekExchange` $\to$ `(f_! ⊣ f^!)^{-1}` $\to$ `CY.tensorHomEquiv^{-1}` proves constructively for all $A \in \mathcal{C}(X)$ and $B, C \in \mathcal{C}(Y)$ (@stacks[0944] / @ha[6.1.3.9]):
   $$
   \mathrm{Hom}_Y\bigl(f_!(A \otimes_X f^* B),\, C\bigr) \;\xrightarrow{\;\sim\;}\; \mathrm{Hom}_Y\bigl(f_! A \otimes_Y B,\, C\bigr),
   $$
   complemented on concrete dependent families $\Sigma_f \dashv f^* \dashv \Pi_f$ (@vol0[chapter-16]) by the fiberwise Frobenius equivalence `dep_projection_formula_equiv : (Σ_f (A × f^* B))(y) ≃ (Σ_f A)(y) × B(y)`!
2. **Vertical & Horizontal Pasting of Proper Base Change (`properBaseChange_paste_vertical`, `properBaseChange_paste_horizontal`)**:
   Packaging $g^*(f_! F) \cong f'_!(g'^* F)$ into `ProperBaseChangeSquare1` (@weil[thm_fk111_proper_base_change] / @stacks[095T]), both vertical composition along $Y'' \to Y' \to Y$ and horizontal composition along $X_0 \to X_1 \to Y$ preserve `ProperBaseChangeSquare1` with `0` axioms.

---

## 18.2 Open–Closed Recollement, Verdier Intertwining $\mathbb{D}_Y(f_! F) \cong f_* \mathbb{D}_X(F)$, and Biduality Controls

<!-- evidence:VOL1-CH18-RECOLLEMENT-AND-VERDIER-DUALITY -->

<!-- evidence:VOL1-CH18-NC20B1-NAIVE-BC-AND-Z2-BIDUALITY -->

In an **open–closed recollement** `Recollement1 CU CX CZ` (@sga[4.IV.9.5] / @weil[FK.I.8] / @ha[A.8.1]), complementary inclusions $U \xrightarrow{j} X \xleftarrow{i} Z$ induce adjoint triples $j_! \dashv j^* \dashv j_*$ and $i^* \dashv i_* \dashv i^!$ with $i^* j_! \cong 0$, realized concretely on the 2-point Sierpiński trait `SierpinskiSheaf R` (`sierp_iStar_jShriek_eq_zero`, `sierp_localization_comp_zero_on_X`), while `cdExcision_kernel_equiv` (@stacks[0AH5]) identifies $\ker(\mathrm{res}_U - \mathrm{res}_V) \simeq F(U) \times_{F(W)} F(V)$.

Setting the **formal Verdier dual** $\mathbb{D}_X(F) := [F, \omega_X]$ (`verdierDualObj`, @sga[4.XVIII.3] / @weil[FK.II.1] / @stacks[0A9P]) in any symmetric closed monoidal category:

- **Symmetric Dual Exchange & Bidual Evaluation (`verdier_hom_symm_equiv`, `verdierBidualEvalMor`)**: $\mathrm{Hom}_X(A, \mathbb{D}_X B) \simeq \mathrm{Hom}_X(B, \mathbb{D}_X A)$, supplying $\mathrm{ev}_F : F \to \mathbb{D}_X(\mathbb{D}_X F)$;
- **Universal Shriek–Star Intertwining (`verdier_intertwines_shriek_star_hom_equiv`)**: With $\omega_X := f^! \omega_Y$, combining symmetry, `sixFunctor_projection_formula_hom_equiv`, `(f_! ⊣ f^!)`, and `(f^* ⊣ f_*)` proves for all $A$ and $F$:
  $$
  \mathrm{Hom}_Y\bigl(A,\, \mathbb{D}_Y(f_! F)\bigr) \;\xrightarrow{\;\sim\;}\; \mathrm{Hom}_Y\bigl(A,\, f_* \mathbb{D}_X(F)\bigr);
  $$
- **Soundness Controls (`NC-20b` Part 1)**: On `SierpinskiSheaf R`, `sierpinski_naive_base_change_fails` proves $i^*(j_* R) = R \not\simeq 0 = i^*(j_! R)$ for every non-trivial ring $R$, while `z2_verdier_biduality_fails` proves $\mathrm{Hom}_{\mathbb{Z}}(\mathrm{Hom}_{\mathbb{Z}}(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}), \mathbb{Z}) \simeq \mathrm{Unit} \not\simeq \mathbb{Z}/2\mathbb{Z}$, showing why torsion sheaves require *derived* $\mathbf{R}\mathcal{H}\mathrm{om}$ rather than underived linear duality!

```en
import HigherAlgebra.SixFunctorsRecollement

open HigherAlgebra
open CategoryTheory

-- Universal closed-monoidal Projection Formula & Verdier shriek-star intertwining (SGA 4 XVII-XVIII),
-- paired with NC-20b biduality failure on non-dualizable Z/2Z over Z:
def live_projection_formula
    (MX MY : MonoidalCat1)
    (CX : ClosedMonoidalCat1 MX)
    (CY : ClosedMonoidalCat1 MY)
    (SF : SixFunctorMorphism1 MX MY CX CY)
    (A : mcObj MX)
    (B C : mcObj MY) :
    mcHom MY
      (fObj (mcCat MX) (mcCat MY) (@SixFunctorMorphism1.fLowerShriek MX MY CX CY SF)
        (mcTen MX A (fObj (mcCat MY) (mcCat MX) (@SixFunctorMorphism1.fUpperStar MX MY CX CY SF) B)))
      C ≃ᵢ
    mcHom MY
      (mcTen MY
        (fObj (mcCat MX) (mcCat MY) (@SixFunctorMorphism1.fLowerShriek MX MY CX CY SF) A)
        B)
      C :=
  sixFunctor_projection_formula_hom_equiv MX MY CX CY SF A B C

theorem live_z2_underived_biduality_refuted (h : Z2BidualOverZ ≃ᵢ Bool) : Empty :=
  z2_verdier_biduality_fails h
```
