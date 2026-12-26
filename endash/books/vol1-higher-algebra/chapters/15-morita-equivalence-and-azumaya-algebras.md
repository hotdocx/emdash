<a id="chapter-15"></a>

# 15. Morita Equivalence, Matrix Progenerators, and Azumaya Algebras

Chapters 8–10 developed associative algebras $\mathrm{Alg}(\mathcal{C})$, relative tensor products $M \otimes_A N$ (@ha[4.4.2.8] / @kerodon[01BA]), symmetric monoidal dualizability, and the Hattori–Stallings / Dennis trace into $HH_0(A) = A / [A, A]$ (@ha[4.6.1.7] / @kerodon[01C2] / @stacks[0FFP]). A cornerstone of non-commutative algebra and derived Morita theory ([Lurie 2017](#ref-lurie-ha), @ha[4.8.4.1] / @kerodon[01C7]; [Grothendieck SGA 4](#ref-sga), @sga[4.IV.4]; @stacks[074D] / @mathlib[RingTheory.Morita.Basic]) is that two associative $R$-algebras $A$ and $B$ can fail to be isomorphic as rings while possessing **equivalent module categories** $\mathrm{Mod}_A \simeq \mathrm{Mod}_B$.

In this chapter (`HigherAlgebra.MoritaAzumaya`, `0` axioms), we construct the canonical matrix algebra $M_2(R)$ over an arbitrary commutative ring $R$, build the row/column progenerator bimodules establishing **Morita equivalence $\mathrm{Mod}_R \simeq \mathrm{Mod}_{M_2(R)}$**, prove **center invariance $Z(M_2(R)) \simeq R$** and **$HH_0$ trace invariance $HH_0(M_2(R)) \simeq HH_0(R)$**, and prove the **Azumaya matrix sandwich isomorphism** $M_2(R) \otimes_R M_2(R)^{\mathrm{op}} \xrightarrow{\sim} \mathrm{End}_R(M_2(R))$ (`[M_2(R)] = 1 ∈ Br(R)`), paired with `NC-19b` (Part 2) refuting Morita equivalence between $\mathbb{F}_2 \times \mathbb{F}_2$ and $\mathbb{F}_2$.

---

## 15.1 Constructive Morita Equivalence $\mathrm{Mod}_R \simeq \mathrm{Mod}_{M_2(R)}$ via Progenerators

<!-- evidence:VOL1-CH15-MORITA-EQUIV-PROGENERATORS -->

For any commutative ring $R$ (`CommRing1`), `Mat2AssocRing1 R` equips $M_2(R) = (R \times R) \times (R \times R)$ with associative matrix multiplication (`mat2MulR`), elementary matrix units $E_{11}, E_{12}, E_{21}, E_{22}$ satisfying $E_{ij} E_{kl} = \delta_{jk} E_{il}$ and $E_{11} + E_{22} = I_2$ (`mat2R_E11_add_E22`), and left $M_2(R)$-modules `Mat2Mod1 R` (@ha[4.8.4.1] / @sga[4.IV.4] / @stacks[074D]).

Instead of appealing to abstract Freyd–Mitchell or Gabriel–Popescu embedding theorems, Morita equivalence is realized constructively by two explicit functors:

1. **Column Progenerator Tensor $P \otimes_R - : \mathrm{Mod}_R \to \mathrm{Mod}_{M_2(R)}$ (`moritaToMat2Mod`)**: sends an $R$-module $M$ to $M^{\oplus 2}$ (`Col2RMod1 R M`) with row-by-column left $M_2(R)$-action `col2MatAct`;
2. **Idempotent / Hom Extraction $\mathrm{Hom}_{M_2(R)}(P, -) \simeq E_{11}(-) : \mathrm{Mod}_{M_2(R)} \to \mathrm{Mod}_R$ (`moritaHomProgen_equiv_e11Submod`)**: identifies $M_2(R)$-linear maps out of the progenerator $P = R^2$ (`moritaProgenMod R`) with the image $E_{11} N = \{n \in N \mid E_{11} \cdot n = n\}$ (`E11SubCar R N`).

Using the decomposition $I_2 = E_{11} + E_{21}^{\mathsf{T}} E_{21}$ (`E_{12} E_{21} = E_{11}` and `E_{21} E_{12} = E_{22}`), we obtain mutual-inverse equivalences on objects and morphisms:

$$
\eta_M : M \;\xrightarrow{\;\sim\;}\; E_{11}(P \otimes_R M),
\qquad
\varepsilon_N : P \otimes_R E_{11} N \;\xrightarrow{\;\sim\;}\; N,
\qquad
\mathrm{Hom}_R(M_1, M_2) \;\xrightarrow{\;\sim\;}\; \mathrm{Hom}_{M_2(R)}(P \otimes_R M_1, P \otimes_R M_2),
$$

verified in `morita_unit_equiv`, `morita_counit_equiv`, and `morita_hom_equiv` with **zero axioms**.

---

## 15.2 Center $Z(M_2(R)) \simeq R$, $HH_0$ Invariance, and Azumaya Separability

<!-- evidence:VOL1-CH15-CENTER-HH0-AND-AZUMAYA -->

Although $M_2(R)$ is non-commutative (`NC-15b` Part 2), its derived and categorical invariants match those of $R$:

- **Scalar Center Identification (`mat2_center_equiv_base`, @sga[4.IV.4] / @stacks[074E])**: Testing $X E_{11} = E_{11} X$ annihilates off-diagonal entries while $X E_{12} = E_{12} X$ equates diagonal entries, proving $Z(M_2(R)) \simeq R$ via $r \mapsto r I_2$;
- **Morita Invariance of $HH_0$ (`mat2_hh0_morita_invariance_equiv`, @ha[5.3.3.1] / @stacks[09PF])**: The matrix trace $\mathrm{tr}\begin{pmatrix} a & b \\ c & d \end{pmatrix} = a + d$ is cyclic (`mat2TraceR_cyclic : tr(X Y) = tr(Y X)`), hence descends to $HH_0(M_2(R)) = M_2(R)/[M_2(R), M_2(R)]$ (@vol1[chapter-9], @vol1[chapter-10]). Conversely, the commutator identities $[E_{11}, b E_{12}] = b E_{12}$, $[c E_{21}, E_{11}] = c E_{21}$, and $[E_{12}, d E_{21}] = d(E_{11} - E_{22})$ reduce every matrix modulo commutators to $(a + d) E_{11}$ (`mat2_hh0Proj_eq_diagE11_trace`), establishing $HH_0(M_2(R)) \simeq R \simeq HH_0(R)$;
- **Azumaya Matrix Sandwich Separability (`azumaya_mat2_sandwich_equiv`, @ha[4.8.4.1] / @sga[4.IV.4] / @stacks[074E] / @mathlib[Algebra.Azumaya.Basic])**: Sending elementary tensor units $A \otimes B^{\mathrm{op}}$ to the sandwich operator $X \mapsto A X B$ (`azumayaToEndHom`) and reconstructing any $R$-linear endomorphism $\Phi \in \mathrm{End}_R(M_2(R))$ from its action on $\{E_{11}, E_{12}, E_{21}, E_{22}\}$ (`azumayaFromEndHom`) yields:

$$
M_2(R) \otimes_R M_2(R)^{\mathrm{op}} \;\xrightarrow{\;\sim\;}\; \mathrm{End}_R(M_2(R)),
$$

witnessing that $M_2(R)$ is an **Azumaya $R$-algebra** representing the trivial class $[M_2(R)] = 1$ in the Brauer group $\mathrm{Br}(R)$.

---

## 15.3 `NC-19b` (Part 2): Center Separation $R \times R \not\sim_{\mathrm{Morita}} R$ and Commutator Killing

<!-- evidence:VOL1-CH15-NC19B2-NONMORITA-AND-COMMUTATOR -->

Because Morita equivalence preserves centers ($\mathrm{End}_{\mathrm{Id}_{\mathrm{Mod}_A}} \simeq Z(A)$), two rings with non-equivalent centers can never be Morita equivalent (`NC-19b` Part 2):

1. **Étale Product vs. Base Field (`f2Prod_not_morita_equiv_f2`, @symmetry[2.24])**: Over $\mathbb{F}_2$, $|Z(\mathbb{F}_2 \times \mathbb{F}_2)| = |\mathbb{F}_2 \times \mathbb{F}_2| = 4$ while $|Z(\mathbb{F}_2)| = 2$. Any hypothetical center equivalence $Z(\mathbb{F}_2 \times \mathbb{F}_2) \simeq Z(\mathbb{F}_2)$ induces $\mathrm{FinSum}\,4 \simeq \mathrm{FinSum}\,2$, which Volume 0's constructive Pigeonhole theorem (`finSum_card_unique`, @vol0[chapter-33]) refutes into `Empty`!
2. **Non-Zero Commutators Vanish in $HH_0$ (`mat2_commutator_E11_E12_eq_E12`, `mat2_E12_nonzero`, `mat2_E12_vanishes_in_hh0`)**: Over any non-trivial ring ($0_R \neq 1_R$), $E_{12} = [E_{11}, E_{12}] \neq 0$ in $M_2(R)$, yet its class $[E_{12}] = [0]$ vanishes in $HH_0(M_2(R))$.

```en
import HigherAlgebra.MoritaAzumaya

open AlgebraicGeometry
open HigherAlgebra

-- Constructive Morita unit M ≃ E_{11}(P ⊗_R M), center Z(M_2(R)) ≃ R,
-- HH_0 Morita invariance, and Azumaya sandwich separability (0 axioms):
def live_morita_unit
    (R : SetCommRing1)
    (M : RMod1 (scrRing R))
    (hSet : IsSetGrpd (rmCar1 (scrRing R) M)) :
    rmCar1 (scrRing R) M ≃ᵢ E11SubCar (scrRing R) (moritaToMat2Mod (scrRing R) M) :=
  morita_unit_equiv R M hSet

def live_mat2_center_and_hh0 (R : SetCommRing1) :
    Prod
      (RingCenter1 (Mat2AssocRing1 (scrRing R)) ≃ᵢ scrCar R)
      (HH0Set (Mat2AssocRing1 (scrRing R)) ≃ᵢ HH0Set (crRing (scrRing R))) :=
  (mat2_center_equiv_base R, mat2_hh0_morita_invariance_equiv R)

def live_azumaya_separability (R : SetCommRing1) :
    Mat2TensorOpCar (scrRing R) ≃ᵢ
      RModHom1 (scrRing R) (Mat2RMod1 (scrRing R)) (Mat2RMod1 (scrRing R)) :=
  azumaya_mat2_sandwich_equiv R
```

```en invalid
import HigherAlgebra.MoritaAzumaya

open HigherAlgebra

-- NC-19b guard: off-diagonal elementary matrix E_{12} = [E_{11}, E_{12}] vanishes in HH_0,
-- but is NOT equal to the zero matrix in M_2(F_2)!
theorem invalid_e12_eq_zero :
    mat2E12R F2CommRing1 = mat2ZeroR F2CommRing1 :=
  rfl
```
