/**
 * Phase H2 Standard Library (Part 1): Kosta Došen-Style Adjunctions, Off-Diagonal
 * Triangle Cuts, Mate Bijection & Naturality, Equivalence of Presentations,
 * Composition, Total-Dual Adjunctions, Constructive Postcomposition Family Lift,
 * and the `dosen_cut` Proof-Producing Tactic (`src/stdlib/adjunction.ts`).
 *
 * Contrasts directly with `emdash2` (`emdash3_2.lp:13426` &
 * `emdash3_2_one_cat_adjunction_introduction.lp`), where `Adjunction` was an
 * opaque primitive requiring 10 body-free structural axioms and 7 `unif_rule`s:
 * in `endash`, `Adjunction` is 100% transparent and every theorem below is
 * machine-checked with **zero** axioms (`axiomsUsed.size === 0`).
 */
import { CatTerm, Term } from '../ast';
import { ElabEnv } from '../elab/env';
export { DOSEN_CUT_SIMP_LEMMAS, installDosenCutTacticOnly } from '../module/dosen_cut';
export declare function adjUnitTypeG(A: CatTerm, B: CatTerm, F: Term, G: Term): Term;
export declare function adjCounitTypeG(A: CatTerm, B: CatTerm, F: Term, G: Term): Term;
export declare function adjZigLawG(A: CatTerm, B: CatTerm, F: Term, G: Term, unit: Term, counit: Term): Term;
export declare function adjZagLawG(A: CatTerm, B: CatTerm, F: Term, G: Term, unit: Term, counit: Term): Term;
/**
 * F and G are indices. A path from (F,G) to itself would add independent
 * loop data to the type of witnesses.
 * `Adjunction(A, B, F, G)` :=
 *   `Σ (unit : id_A => G o F) (counit : F o G => id_B), Zig(unit, counit) × Zag(unit, counit)`
 */
export declare function adjunctionG(A: CatTerm, B: CatTerm, F: Term, G: Term): Term;
export declare function mkAdjunction(A: CatTerm, B: CatTerm, F: Term, G: Term, unit: Term, counit: Term, zig: Term, zag: Term): Term;
export declare const adjUnit: (adj: Term) => Term;
export declare const adjCounit: (adj: Term) => Term;
export declare const adjZig: (adj: Term) => Term;
export declare const adjZag: (adj: Term) => Term;
export declare function adjUnitAt(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term, a: Term): Term;
export declare function adjCounitAt(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term, b: Term): Term;
/** Right transpose `Φ(k) := G[k] o η_a : Hom_A(a, G[b])` for `k : Hom_B(F[a], b)`. */
export declare function adjMateRight(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term, a: Term, b: Term, k: Term): Term;
/** Left transpose `Φ⁻¹(h) := ε_b o F[h] : Hom_B(F[a], b)` for `h : Hom_A(a, G[b])`. */
export declare function adjMateLeft(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term, a: Term, b: Term, h: Term): Term;
/**
 * Proof helper for `Φ⁻¹(Φ(k)) = k` (`ε_b o F[G[k] o η_a] = k`) on arbitrary `(A, B, F, G, adj, a, b, k)`.
 */
export declare function proveAdjMateLeftRight(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term, a: Term, b: Term, k: Term): Term;
/**
 * Proof helper for `Φ(Φ⁻¹(h)) = h` (`G[ε_b o F[h]] o η_a = h`) on arbitrary `(A, B, F, G, adj, a, b, h)`.
 */
export declare function proveAdjMateRightLeft(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term, a: Term, b: Term, h: Term): Term;
/** Universal theorem `adjMateLeftRight`: `Π A B F G adj a b k, Φ⁻¹(Φ(k)) = k`. */
export declare const adjMateLeftRightTy: Term;
export declare const adjMateLeftRightProof: Term;
/** Universal theorem `adjMateRightLeft`: `Π A B F G adj a b h, Φ(Φ⁻¹(h)) = h`. */
export declare const adjMateRightLeftTy: Term;
export declare const adjMateRightLeftProof: Term;
/**
 * **Došen Parameterized Left Off-Diagonal Cut (`adjDosenCutLeft`)**:
 * For `g : Hom_A(a0, a)` and `f : Hom_B(F[a], b)`:
 *   `ε_b o F[(G[f] o η_a) o g] = f o F[g]`!
 */
export declare const adjDosenCutLeftTy: Term;
export declare const adjDosenCutLeftProof: Term;
/**
 * **Došen Parameterized Right Off-Diagonal Cut (`adjDosenCutRight`)**:
 * For `f : Hom_A(a, G[b])` and `g : Hom_B(b, b1)`:
 *   `G[g o (ε_b o F[f])] o η_a = G[g] o f`!
 */
export declare const adjDosenCutRightTy: Term;
export declare const adjDosenCutRightProof: Term;
/**
 * Whole Hom-bifunctor `Hom_B(F[-], +) : Functor(Op(A) × B, CatCart(0))`
 * (checked under `BunchedContext` comma `,`, enforcing contravariance in `A` and covariance in `B`!).
 */
export declare function adjLeftHomBifunctor(A: CatTerm, B: CatTerm, F: Term): Term;
/**
 * Whole Hom-bifunctor `Hom_A(-, G[+]) : Functor(Op(A) × B, CatCart(0))`.
 */
export declare function adjRightHomBifunctor(A: CatTerm, B: CatTerm, G: Term): Term;
/**
 * Pointwise `TypeEquiv(Obj(Hom_B(F[a], b)), Obj(Hom_A(a, G[b])))` extracted from `Adjunction`!
 */
export declare const adjHomTypeEquivTy: Term;
export declare const adjHomTypeEquivProof: Term;
/**
 * Converse Hom-Equivalence -> Triangle Laws (`ofHomEquiv` zag law):
 * Given `phi`, `psi`, `rightInv : ∀ a b h, phi(psi(h)) = h`, and post-naturality
 * `natPost : ∀ a b b1 k v, phi(v o k) = G[v] o phi(k)`, setting
 * `η_a := phi(a, F[a], id_{F[a]})` and `ε_b := psi(G[b], b, id_{G[b]})` proves
 * `G[ε_b] o η_{G[b]} = id_{G[b]}` in 2 steps with `0` axioms!
 */
export declare const homEquivZagFromNatTy: Term;
export declare const homEquivZagFromNatProof: Term;
/** Identity adjunction `id_A ⊣ id_A` (unit & counit = `idTransf`, zig & zag by `refl`!). */
export declare function idAdjunction(A: CatTerm): Term;
/**
 * Composition of adjunctions: given `adj1 : F1 ⊣ G1` (`A ⇄ B`) and `adj2 : F2 ⊣ G2` (`B ⇄ C`),
 * constructs `(F2 o F1) ⊣ (G1 o G2)` (`A ⇄ C`) with `0` axioms!
 */
export declare function compAdjunction(A: CatTerm, B: CatTerm, C: CatTerm, F1: Term, G1: Term, F2: Term, G2: Term, adj1: Term, adj2: Term): Term;
/**
 * Total-Dual Adjunction `TotalOp(G) ⊣ TotalOp(F)` (`TotalOp(B) ⇄ TotalOp(A)`):
 * `DUAL_TOTAL_OP` (`O`, reversing all dimensions >= 1) preserves `'cart'` transformations
 * (`NC-2` safe!), turning `counit` into the dual unit and `unit` into the dual counit!
 */
export declare function dualTotalOpAdjunction(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term): Term;
/**
 * **Constructive Postcomposition Family Lift (`(F o -) ⊣ (G o -)` on `Cart(K, -)`, `0` axioms!)**:
 * In `emdash2`, `one_cat_postcomp_adjunction` was a body-free structural axiom.
 * Here we construct `(F o -) : Cart(K, A) -> Cart(K, B)` and `(G o -) : Cart(K, B) -> Cart(K, A)`
 * and verify their unit & counit transformations directly in `endash`!
 */
export declare function postcompStrictFun(K: CatTerm, A: CatTerm, B: CatTerm, F: Term): Term;
export declare function postcompFamilyUnit(K: CatTerm, A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term): Term;
export declare function postcompFamilyCounit(K: CatTerm, A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term): Term;
/**
 * Pointwise zig law of the postcomposition family lift `(F o -) ⊣ (G o -)`:
 * At every `H : Functor(K, A)` and `x : Obj K`,
 *   `(counitLift[F o H] o (F o -)[unitLift[H]])[x] = id_{F[H[x]]}`!
 */
export declare const postcompFamilyLiftZigPointwiseTy: Term;
export declare const postcompFamilyLiftZigPointwiseProof: Term;
export declare function installAdjunctions(env: ElabEnv): ElabEnv;
