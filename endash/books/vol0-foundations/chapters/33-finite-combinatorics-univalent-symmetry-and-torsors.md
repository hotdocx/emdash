<a id="chapter-33"></a>

# 33. Constructive Finite Combinatorics, Univalent Symmetry, and Finite Group Counting

In classical formalization libraries such as Lean's `mathlib4` (@mathlib[Data.Fintype.Basic]), finite sets and finite group counting lean heavily on non-constructive axioms: `Fintype α` wraps a quotient `Finset α` built from `Quot.sound` and `Classical.propDecidable`, and bijections with `Fin n` are extracted only *a posteriori* via `Classical.choice`. Meanwhile, Bezem, Buchholtz, Cagne, Dundas, and Grayson's univalent monograph *Symmetry* ([Bezem et al. 2025](#ref-symmetry-book), @symmetry[4.2]) develops symmetry natively inside Homotopy Type Theory by identifying a concrete group $G$ with a pointed connected 1-groupoid $(BG, \mathrm{sh}_G)$ whose loop space $UG := (\mathrm{sh}_G =_{BG} \mathrm{sh}_G)$ carries path composition—at the cost of raising universe levels whenever $BG$ is constructed as an external higher inductive type.

Functorial Type Theory (@[Prologue](#prologue), @[Chapter 4](#chapter-4), @[Chapter 27](#chapter-27)) unifies the computational and univalent viewpoints without classical choice and without universe inflation:

1. **Constructive Finite Enumerations (`Fintype1`) and `BigOperators`.** Finite types carry explicit equivalences `Fintype1 A := Σ (n : Nat), A ≃ Fin n` (paired with canonical iterated coproducts `FinSum n`), computing cardinalities, binomial sums, and commutative monoid folds `finFold` directly inside the `Q`-free NbE evaluator;
2. **Permutations, Intrinsic Inversion Parity, and Alternating Groups.** Auto-equivalences `Perm A := (A ≃ A)` form a 0-truncated group whenever `A` is a set (proved constructively via Hedberg's theorem), admitting transposition decomposition and an intrinsic homomorphic sign $\mathrm{sgn} : \mathrm{Perm}(\mathrm{FinSum}\,n) \to \mathrm{Bool}$ (@symmetry[4.5], @mathlib[GroupTheory.Perm.Sign]) whose kernel $A_n$ satisfies $|A_n| \cdot 2 = n!$ for $n \ge 2$;
3. **Univalent Concrete Groups $(BG, \mathrm{sh}_G)$ Paired with Small Directed Deloopings $BM$.** Every pointed 1-groupoid loop space `loopGrp1 BG shG` forms a group while every small monoid $M$ or group $G$ deloops at universe level `0` to a 1-object category `deloopMonoidCat1 M` / `deloopGrpCat1 G`, bridging copresheaf actions $BG \to \mathsf{Set}$, stacky action groupoids $X // G$, set quotients $X / G = \|X // G\|_0$, principal $G$-torsors, the First Isomorphism Theorem, Orbit–Stabilizer, Lagrange's Theorem, and Burnside's Orbit-Counting Lemma.

---

## 33.1 Constructive Finite Enumerations, Pigeonhole, and Commutative Folds

<!-- evidence:FINITE-CARD-AND-PIGEONHOLE -->

Let $\mathrm{FinSum}\,n : \mathsf{Grpd}(0)$ be the right-nested finite coproduct defined recursively by $\mathrm{FinSum}\,0 := \mathsf{Empty}$ and $\mathrm{FinSum}(n + 1) := \mathsf{Unit} + \mathrm{FinSum}\,n$. In `Combinatorics.FiniteSetsCard`, `finEquivFinSum n : Fin n ≃ FinSum n` bridges bounded natural indices $(i, i < n)$ to inductive sum tags, and a constructive finite enumeration is defined as

$$
\mathrm{Fintype1}(A) \;:=\; \sum_{n : \mathbb{N}} (A \simeq \mathrm{Fin}\,n).
$$

Because $\mathrm{FinSum}(k + 1)$ exposes a distinguished top element $\mathrm{inl}(*)$ and boolean decidable equality `finSumBeq`, any injection $f : \mathrm{FinSum}(k + 1) \to \mathrm{FinSum}(n + 1)$ can be composed with the involutive transposition `swapTopWith` exchanging $f(\mathrm{inl}(*))$ with $\mathrm{inl}(*)$, restricting constructively to an injection $\mathrm{FinSum}\,k \to \mathrm{FinSum}\,n$. Induction on $n$ yields:

- **Constructive Pigeonhole Principle** (`fin_pigeonhole`, @mathlib[Data.Fintype.Pigeonhole]): for every $n : \mathbb{N}$ and every map $f : \mathrm{Fin}(n + 1) \to \mathrm{Fin}\,n$, $\mathsf{IsInjective1}(f) \to \mathsf{Empty}$;
- **Finite Cantor–Bernstein & Cardinality Uniqueness** (`finSum_cantor_bernstein`, `fintype_card_unique`): mutual injections between $\mathrm{FinSum}\,m$ and $\mathrm{FinSum}\,n$ force $m = n$, so any two `Fintype1 A` witnesses agree propositionally on `fintypeCard`;
- **Algebra of Finite Types**: explicit constructive equivalences witness

$$
|\mathsf{Empty}| = 0,\quad |\mathsf{Unit}| = 1,\quad |\mathsf{Bool}| = 2,\quad |A + B| = |A| + |B|,\quad |A \times B| = |A|\cdot |B|,
$$

$$
|A \to B| = |B|^{|A|},\qquad \left|\sum_{x : \mathrm{FinSum}\,n} F(x)\right| = \sum_{x} |F(x)|,\qquad |\{x : \mathrm{FinSum}\,n \mid p(x) = \mathrm{true}\}| = \mathrm{countPred}(n, p),
$$

together with Pascal's recurrence $\binom{n+1}{k+1} = \binom{n}{k} + \binom{n}{k+1}$, the binomial theorem specialization $\sum_{k=0}^n \binom{n}{k} = 2^n$ (`binomial_sum_eq_pow2`), and commutative monoid folds `finFold` satisfying Fubini double-sum interchange (`finFold_swap`) and top-swap invariance (`finFold_swapTopWith`).

---

## 33.2 Hedberg Setness, Permutations, Intrinsic Sign $\mathrm{sgn}$, and Alternating Groups

<!-- evidence:PERMUTATIONS-SIGN-AND-ALTERNATING -->

To work with symmetries of finite types without postulating Axiom K or UIP, `Combinatorics.PermutationsSign` first proves **Hedberg's Theorem** (`hedberg_isSet`): any type $A$ equipped with a boolean equality reflector `(beq : A -> A -> Bool)` satisfying reflexivity and soundness is a 0-truncated set (`IsSetGrpd A`). Consequently `FinSum n`, `Nat`, and `Fin n` are sets, and functional extensionality (`pi-funext`) shows that two equivalences $e_1, e_2 : A \simeq B$ into a set $B$ are equal if and only if their underlying forward functions agree pointwise (`equiv_ext_ptwise`, `equiv_isSet`).

For any type $A$, the symmetric group carrier is the type of auto-equivalences (@symmetry[3.7], @mathlib[GroupTheory.Perm.Basic]):

$$
\mathrm{Perm}(A) \;:=\; (A \simeq A).
$$

On $A = \mathrm{FinSum}\,n$, `Perm (FinSum n)` supports:

1. **Disjoint-Support Commutativity** (`disjointSupport_comm`): if at every $x$, either $\sigma(x) = x$ or $\tau(x) = x$, then $\sigma \circ \tau = \tau \circ \sigma$;
2. **Bijection-Invariant Commutative Folds** (`finFold_perm_invariant`): for any commutative monoid $M$, any $\sigma : \mathrm{Perm}(\mathrm{FinSum}\,n)$, and any $f : \mathrm{FinSum}\,n \to M$, $\bigoplus_{x} f(\sigma(x)) = \bigoplus_{x} f(x)$;
3. **Factorial Enumeration & Transposition Factorization** (`permFinSumCardEquiv`, `perm_transposition_decomp`): peeling the image of $\mathrm{inl}(*)$ establishes $\mathrm{Perm}(\mathrm{FinSum}(k+1)) \simeq \mathrm{FinSum}(k+1) \times \mathrm{Perm}(\mathrm{FinSum}\,k)$, proving $|\mathrm{Perm}(\mathrm{Fin}\,n)| = n!$ (so $|\Sigma_4| = 24$ computes by `rfl`) and decomposing every permutation constructively into a product of transpositions `swapFinSumPerm`;
4. **Intrinsic Inversion-Parity Homomorphic Sign** (`sgnPerm`, `sgnPerm_mul`, @symmetry[4.5], @mathlib[GroupTheory.Perm.Sign]): rather than defining $\mathrm{sgn}(\sigma)$ via non-unique word length in generators and proving well-definedness afterward, `sgnPerm n σ : Bool` folds boolean XOR (`boolXorCommMonoid`) over all ordered pairs $x < y$ in $\mathrm{FinSum}\,n$ testing whether $\sigma(y) < \sigma(x)$. Induction along `permSuccDecompEquiv` proves directly that

$$
\mathrm{sgn}(\sigma \circ \tau) \;=\; \mathrm{sgn}(\sigma) \oplus \mathrm{sgn}(\tau), \qquad \mathrm{sgn}(\tau_{i,j}) \;=\; \mathrm{true}\quad (i \neq j),
$$

and multiplying by the odd adjacent swap $\tau_{0,1}$ yields $\mathrm{AltPerm}(k + 2) \times \mathsf{Bool} \simeq \mathrm{Perm}(\mathrm{FinSum}(k + 2))$ (`altPermTimesBoolEquiv`), certifying $2\,|A_{k+2}| = (k+2)!$ (`altPerm_card_twice`: $|A_3| = 3$, $|A_4| = 12$, $|A_5| = 60$), while refuting $\Sigma_3$ commutativity (`sym3_not_abelian`) and odd membership $\tau_{0,1} \in A_{k+2}$ (`adjSwap_not_in_altPerm`, **`NC-17a` Part 3**).

```en
import Combinatorics.FiniteSetsCard
import Combinatorics.PermutationsSign

-- Constructive cardinality of Perm(Fin 4) = 4! = 24 and |A_5| = 60 by NbE normalization:
theorem card_sym4_eq_24 :
    (Combinatorics.fintypePermFin 4).fst = 24 := rfl

theorem card_alt5_eq_60 :
    (Combinatorics.fintypeAltPerm 3).fst = 60 := rfl

-- Pascal's row sum ∑_{k=0}^5 C(5, k) = 2^5 = 32:
theorem pascal_row5_eq_32 :
    Combinatorics.binomialRowSum 5 = 32 := rfl
```

---

## 33.3 Grayson Univalent Loop Groups $(BG, \mathrm{sh}_G)$, Small Directed $BM$, and Principal Torsors

<!-- evidence:UNIVALENT-SYMMETRY-LOOP-AND-TORSORS -->

In *Symmetry* (@symmetry[4.2], @symmetry[4.7]), a concrete group is presented by its classifying groupoid $(BG, \mathrm{sh}_G)$, and a $G$-set is simply a type family $X : BG \to \mathsf{Set}$ transporting elements along loops $p : \mathrm{sh}_G = \mathrm{sh}_G$. In `GroupTheory.UnivalentGroupsActions`, we formalize both sides of this bridge and compare them with `endash`'s small directed 1-object categories (@stacks[0073], @cisinski[5.6]):

| Perspective | Object in `endash` | Morphisms / Symmetries | Quotient / Colimit |
| --- | --- | --- | --- |
| **Univalent concrete group** (@symmetry[4.2]) | Pointed 1-groupoid $(BG, \mathrm{sh}_G)$ | Loop group `loopGrp1 BG shG` on $\mathrm{sh}_G = \mathrm{sh}_G$ | Dependent sum $\sum_{z : BG} X(z)$ |
| **Small directed delooping** (`0` universe bump) | `deloopMonoidCat1 M` / `deloopGrpCat1 G : Cat1` | Endomorphisms $M$ (`Iso ≃ G`, `deloopGrpIsoEquivG`) | Action category $X // G$ (`actionGroupoidCat1`) |
| **Abstract algebraic $G$-set** (@symmetry[5.5]) | `GAction1 G gG X` (`gaOne`, `gaMul`) | Equivariant maps `GSetHom1` $\simeq \mathrm{Nat}(\widetilde{X}, \widetilde{Y})$ | Set orbits $X / G := \mathrm{Coeq}(\mathrm{act}, \mathrm{pr}_2)$ (`OrbitSet1`) |

Specifically:

- **Transport Actions & Delooped Copresheaves** (`familyToLoopGAction1`, `gSetHom_equiv_deloopNatTrans`): any set-valued family $P : BG \to \mathsf{Type}$ induces a lawful `GAction1` of `loopGrp1 BG shG` on $P(\mathrm{sh}_G)$ via `coe`, and equivariant maps `GSetHom1 G gG X Y` are constructively equivalent (`TypeEquiv`) to natural transformations between the corresponding functors $\mathbf{B}G \to \mathsf{Set}$;
- **Stacky Quotient $X // G$ vs. Set Quotient $X / G$** (`actionGroupoidCat1`, `OrbitSet1`, `orbitSet_universal_equiv`): while the action groupoid $X // G$ retains stabilizer automorphisms $\mathrm{Hom}_{X // G}(x, x) \cong \mathrm{Stab}_G(x)$, the set-level orbit quotient $X / G$ (built synthetically via @[Chapter 30](#chapter-30)'s `Pushout` + `Trunc0` coequalizer `CoequalizerSet`) satisfies the exact universal property that maps $X / G \to Z$ into any set $Z$ correspond equivalence-wise to $G$-invariant functions $f : X \to Z$ ($\forall g\,x,\, f(g \cdot x) = f(x)$);
- **Principal $G$-Torsor Equivalence** (`IsPrincipalTorsor1`, `principal_torsor_equiv`, `gSetHom_from_regular_equiv`, @symmetry[7.4]): by Yoneda on $\mathbf{B}G$, equivariant maps out of the left regular $G$-torsor $G_{\mathrm{reg}}$ satisfy $\mathrm{Hom}_G(G_{\mathrm{reg}}, X) \simeq X$, and choosing a basepoint $x_0 \in X$ of any inhabited, free, transitive $G$-torsor produces an explicit $G$-equivariant isomorphism $G_{\mathrm{reg}} \simeq_G X$.

---

## 33.4 First Isomorphism Theorem, Orbit–Stabilizer, Lagrange, and Burnside's Lemma

<!-- evidence:LAGRANGE-ISOMORPHISM-AND-BURNSIDE -->

Combining Section 33.1's constructive witness search (`findWitnessFinSum`, implemented with linear $O(n)$ single-evaluation recursion) and canonical class leaders (`canonRep`) with Section 33.3's group actions yields the four classical pillars of finite group counting with **zero axioms** (@symmetry[5.7], @symmetry[9.9], @symmetry[10.2], @mathlib[GroupTheory.Coset]):

1. **Normal Subgroups & First Isomorphism Theorem** (`kerNormalSubgroup1`, `first_isomorphism_thm`, `symQuotAltIsoC2`): the kernel of any homomorphism $\varphi : G \to H$ is normal, and any surjective homomorphism with kernel predicate $K$ induces a verified group isomorphism `GrpIso1` between the quotient on canonical coset leaders and $\mathrm{Im}(\varphi)$—instantiated to $\Sigma_{k+2} / A_{k+2} \cong C_2$;
2. **Orbit–Stabilizer Theorem** (`orbit_stabilizer_card`): partitioning $G$ into fibers of $g \mapsto g \cdot x_0$ over $\mathrm{Orb}_G(x_0)$ proves

$$
|G| \;=\; |\mathrm{Orb}_G(x_0)| \cdot |\mathrm{Stab}_G(x_0)|;
$$

3. **Lagrange's Theorem** (`lagrange_theorem_card`): every left coset $gH$ has cardinality $|H|$ (`coset_card_eq_subgroup_card`), so summing over canonical left-coset leaders proves

$$
|G| \;=\; [G : H] \cdot |H|;
$$

4. **Burnside's Orbit-Counting Lemma (Cauchy–Frobenius)** (`burnside_orbit_counting_lemma`): applying Fubini interchange (`finSumNat_swap`) to the incidence indicator $[g \cdot x = x]$ and substituting Orbit–Stabilizer on each orbit representative proves

$$
|X / G| \cdot |G| \;=\; \sum_{g \in G} |X^g|.
$$

Applied to cyclic $C_4$-rotations of 2-colored 4-bead square necklaces ($X = \mathrm{FinSum}\,16$, `square2ColoringAction`), `endash` computes `square2ColoringOrbitCount = 6` distinct necklaces and `square2ColoringFixedPointSum = 24` ($16 + 2 + 4 + 2$), confirming $6 \cdot 4 = 24$ (`square2Coloring_burnside`) by `rfl`!

Finally, **`NC-17b` (Part 1)** records two essential algebraic separations:

- **Exponent Separation $V_4 \not\cong C_4$** (`v4_not_iso_c4`): every element of the Klein four-group $V_4 = C_2 \times C_2$ satisfies $v^2 = e$ (`v4_sq_eq_one`), whereas $(0, 1) \in C_4$ has square $(1, 0) \neq (0, 0)$, refuting any candidate `GrpIso1` into `Empty`;
- **Non-Normal Subgroup Quotient Failure in $\Sigma_3$** (`swap01_subgroup_not_normal_in_S3`, `swap01_coset_mul_not_welldefined`): for $H = \langle \tau_{0,1} \rangle \le \Sigma_3$, conjugating $\tau_{0,1}$ by $\tau_{1,2}$ yields the 2-cycle $(0\,2) \notin H$, so naïve coset representative multiplication $(g_1 H)(g_2 H) := (g_1 g_2)H$ fails well-definedness on equivalent representatives $e, \tau_{0,1} \in eH$.

```en
import GroupTheory.UnivalentGroupsActions

-- Burnside's Lemma on 2-colored 4-bead square necklaces under C_4 rotation:
-- 6 distinct necklaces × |C_4| (4) = 16 + 2 + 4 + 2 = 24 fixed colorings!
theorem square_necklace_orbits_eq_6 :
    GroupTheory.square2ColoringOrbitCount = 6 := rfl

theorem square_necklace_burnside_identity :
    Nat.mul GroupTheory.square2ColoringOrbitCount 4 =
      GroupTheory.square2ColoringFixedPointSum :=
  GroupTheory.square2Coloring_burnside
```

```en invalid
import Combinatorics.FiniteSetsCard

-- NC-17a (Part 2): Constructive Pigeonhole Principle forbids claiming an injection Fin 4 -> Fin 3!
-- Attempting to inhabit Empty from a bogus reflexivity proof of 4 = 3 is rejected by the kernel:
theorem bogus_fin4_eq_fin3 : (4 : Nat) = 3 := rfl
```
