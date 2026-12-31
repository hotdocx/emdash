/**
 * Phase H2 Standard Library (Part 2): Monads from Adjunctions, Diagonal ⊣ Binary
 * Product Adjunction (`Δ ⊣ ×` with Judgmental Došen Cuts), and Locally Cartesian
 * Closed Dependent Slice Triple (`Σ_u ⊣ u* ⊣ Π_u` + Frobenius Reciprocity)
 * (`src/stdlib/monad_lccc.ts`).
 *
 * Every theorem in this module is checked directly by the `endash` kernel with
 * **zero** axioms (`axiomsUsed.size === 0`).
 */
import { CatTerm, Term } from '../ast';
import { ElabEnv } from '../elab/env';
export declare function monadEndofun(A: CatTerm, B: CatTerm, F: Term, G: Term): Term;
export declare function monadUnit(adj: Term): Term;
export declare function monadMult(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term): Term;
export declare function monadMultAt(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term, a: Term): Term;
/**
 * **Monad Left Unit Law (`monadLeftUnit`)**:
 *   `Π A B F G adj a, μ_a o η_{T[a]} = id_{T[a]}`
 * Proved in 1 token by instantiating `zag` at `F[a]`!
 */
export declare const monadLeftUnitTy: Term;
export declare const monadLeftUnitProof: Term;
/**
 * **Monad Right Unit Law (`monadRightUnit`)**:
 *   `Π A B F G adj a, μ_a o T[η_a] = id_{T[a]}`
 * Proved in 1 `eqAp G` step on `zig(a)` (`G[ε_{F[a]}] o G[F[η_a]] === G[ε_{F[a]} o F[η_a]]`)!
 */
export declare const monadRightUnitTy: Term;
export declare const monadRightUnitProof: Term;
/**
 * **Monad Associativity Law (`monadAssoc`)**:
 *   `Π A B F G adj a, μ_a o T[μ_a] = μ_a o μ_{T[a]}`
 * Proved in 1 `eqAp G` step on `strictNatEq` of `ε` at `ε_{F[a]}`!
 */
export declare const monadAssocTy: Term;
export declare const monadAssocProof: Term;
export declare const diagCatCartFun: Term;
export declare const prodCatCartFun: Term;
/**
 * **Universal Binary Product Hom-Equivalence (`Δ ⊣ ×` Mate Bijection)**:
 * For ANY `C, D1, D2 : StrictCat 0`,
 *   `Functor(C, D1 × D2) ≃ Functor(C, D1) × Functor(C, D2)`
 * with **BOTH** Došen triangular cuts (`(fst o ⟨H1, H2⟩, snd o ⟨H1, H2⟩) === (H1, H2)`
 * and `⟨fst o K, snd o K⟩ === K`) holding **JUDGMENTALLY BY `refl`**!
 */
export declare const binaryProductHomEquivTy: Term;
export declare const binaryProductHomEquivProof: Term;
/** `Fam(I) := I -> Grpd 0` (dependent type families / groupoid fibrations over `I`). */
export declare function lcccFamG(I: Term): Term;
/** `FamHom(I, P, Q) := Π (i : I), P i -> Q i` (fibrewise morphisms over `I`). */
export declare function lcccFamHomG(I: Term, P: Term, Q: Term): Term;
/** Pullback / base-change `(u* Q)(i) := Q(u(i))`. */
export declare function lcccPullback(I: Term, _J: Term, u: Term, Q: Term): Term;
/** Dependent sum `(Σ_u P)(j) := Σ (i : I), (u i =_J j) × P i`. */
export declare function lcccSigma(I: Term, J: Term, u: Term, P: Term): Term;
/** Dependent product `(Π_u P)(j) := Π (i : I), (u i =_J j) -> P i`. */
export declare function lcccPi(I: Term, J: Term, u: Term, P: Term): Term;
/**
 * **Left Adjoint Equivalence `Σ_u ⊣ u*` (`lcccSigmaPullbackEquiv`)**:
 *   `Π (I J : Grpd 0) (u : I -> J) (P : I -> Grpd 0) (Q : J -> Grpd 0),`
 *   `  FamHom(J, Σ_u P, Q) ≃ FamHom(I, P, u* Q)`
 */
export declare const lcccSigmaPullbackEquivTy: Term;
export declare const lcccSigmaPullbackEquivProof: Term;
/**
 * **Right Adjoint Equivalence `u* ⊣ Π_u` (`lcccPullbackPiEquiv`)**:
 *   `Π (I J : Grpd 0) (u : I -> J) (Q : J -> Grpd 0) (P : I -> Grpd 0),`
 *   `  FamHom(I, u* Q, P) ≃ FamHom(J, Q, Π_u P)`
 */
export declare const lcccPullbackPiEquivTy: Term;
export declare const lcccPullbackPiEquivProof: Term;
/**
 * **LCCC Frobenius Reciprocity Equivalence (`lcccFrobeniusEquiv`)**:
 *   `Π (I J : Grpd 0) (u : I -> J) (P : I -> Grpd 0) (Q : J -> Grpd 0) (j : J),`
 *   `  (Σ_u (λ i. P i × Q (u i))) j ≃ ((Σ_u P) j × Q j)`
 */
export declare const lcccFrobeniusEquivTy: Term;
export declare const lcccFrobeniusEquivProof: Term;
export declare function installMonadsAndLccc(env: ElabEnv): ElabEnv;
