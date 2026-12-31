/**
 * Phase H4 Standard Library (Part 3): Whole Categorical Homology Functor `H_n`
 * (Functoriality & Chain-Homotopy Invariance), Direct Native LES Connecting Map
 * `delta_n` + 5-Term Window Exactness + Multi-Window Chaining, General 6-Term
 * Snake `partial` (`c o b o a = 0`, no monic-`a` / epic-`c` restriction!), &
 * Snake–LES Positive-Sign Agreement (`endash/src/stdlib/homology_les_snake.ts`).
 *
 * Every theorem in this file is machine-checked by the `endash` kernel with
 * **zero** axioms (`axiomsUsed.size === 0`) and **zero** splitting assumptions!
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
/**
 * 3-object chain window `(C1 --d1--> C0 --d0--> Cm1)` in `P : PreadditiveCat`
 * equipped with `d0 o d1 = 0`, cycle kernel `Z0 = K(d0)`, and homology cokernel
 * `H = Q(beta : C1 -> Z0)`.
 */
export declare function chainComplexWindow1G(P: Term): Term;
export declare const cwC1: (W: Term) => Term;
export declare const cwC0: (W: Term) => Term;
export declare const cwCm1: (W: Term) => Term;
export declare const cwD1: (W: Term) => Term;
export declare const cwD0: (W: Term) => Term;
export declare const cwChainZero: (W: Term) => Term;
export declare const cwKerD0: (W: Term) => Term;
export declare const cwCokerBeta: (W: Term) => Term;
export declare const cwCyclesObj: (W: Term) => Term;
export declare const cwCyclesIncl: (W: Term) => Term;
export declare const cwBeta: (W: Term) => Term;
export declare const cwBetaFac: (W: Term) => Term;
export declare const cwHomologyObj: (W: Term) => Term;
export declare const cwHomologyProj: (W: Term) => Term;
/** Chain morphism `(f1, f0, fm1)` between two 3-term windows `W` and `W'`. */
export declare function chainWindowMap1G(P: Term, W: Term, Wp: Term): Term;
export declare const cwmF1: (M: Term) => Term;
export declare const cwmF0: (M: Term) => Term;
export declare const cwmFm1: (M: Term) => Term;
export declare const cwmSq1: (M: Term) => Term;
export declare const cwmSq0: (M: Term) => Term;
/**
 * Purely categorical induced map `H(M) : H(W) -> H(W')`, together with its
 * cycle restriction `Z(M) : Z(W) -> Z(W')` and defining equations:
 *   - `kappa' o Z(M) = f0 o kappa`
 *   - `H(M) o q = q' o Z(M)`
 */
export declare function buildInducedHomologyMap1(P: Term, W: Term, Wp: Term, M: Term): {
    readonly cycleMap: Term;
    readonly cycleFac: Term;
    readonly homologyMap: Term;
    readonly homologyFac: Term;
};
export declare function idChainWindowMap1(P: Term, W: Term): Term;
export declare function compChainWindowMap1(P: Term, W0: Term, W1: Term, W2: Term, G: Term, F: Term): Term;
/** **Theorem `homology_id`**: `H(id_W) = id_{H(W)}` in ANY `PreadditiveCat`! */
export declare const homologyIdTy: Term;
export declare const homologyIdProof: Term;
/** **Theorem `homology_comp`**: `H(G o F) = H(G) o H(F)` in ANY `PreadditiveCat`! */
export declare const homologyCompTy: Term;
export declare const homologyCompProof: Term;
/**
 * **Theorem `homology_chain_homotopy`**:
 * In ANY `PreadditiveCat`, if `f, g : W -> W'` are chain-homotopic via
 * `(s0 : C0 -> D1, sm1 : Cm1 -> D0)` (`f0 = g0 + (d1' o s0 + sm1 o d0)`),
 * then `H(f) = H(g)`!
 */
export declare const homologyChainHomotopyTy: Term;
export declare const homologyChainHomotopyProof: Term;
export declare function inImG(A: Term, B: Term, f: Term, y: Term): Term;
export declare function modImEqG(A: Term, B: Term, f: Term, y1: Term, y2: Term): Term;
/**
 * Input to the **General 6-Term Snake Lemma**:
 * Arbitrary composable `AbHom`s `A --a--> B --b--> X --c--> D` with `c(b(a(u))) = 0`!
 * ZERO monicness on `a` and ZERO epicness on `c` required!
 *
 * The 6 terms are:
 *   1. `K(alpha)` = `{ u : A | b(a(u)) = 0 }`
 *   2. `K(b)`     = `{ v : B | b(v) = 0 }`
 *   3. `K(gamma)` = `{ v : B | c(b(v)) = 0 }` modulo `im(a)`
 *   4. `Q(alpha)` = `{ x : X | c(x) = 0 }` modulo `im(b o a)`
 *   5. `Q(b)`     = `X` modulo `im(b)`
 *   6. `Q(gamma)` = `D` modulo `im(c o b)`
 * and the Snake boundary is `partial([v]) = [b(v)]`!
 */
export declare function snakeTripleInputG(A: Term, B: Term, X: Term, D: Term): Term;
/**
 * **Theorem `snake_well_defined`**:
 * For any `(a, b, c)` with `c o b o a = 0`, if `v1, v2 : B` represent the same class
 * in `K(gamma)` (`v1 - v2 = a(u)`), then `b(v1)` and `b(v2)` represent the same class
 * in `Q(alpha)` (`b(v1) - b(v2) = b(a(u))`)!
 */
export declare const snakeWellDefinedTy: Term;
export declare const snakeWellDefinedProof: Term;
/**
 * **All 4 Interior Exactness Theorems of the General 6-Term Snake** (`c o b o a = 0`):
 *   1. Exact at `K(b)` (`snakeExactAtKerBProof`):
 *      - Soundness: `u in K(alpha) => a(u) in K(b) & [a(u)] = 0 in K(gamma)`;
 *      - Completeness: `v in K(b) & [v] = 0 in K(gamma) (i.e. a(u) = v) => u in K(alpha)`.
 *   2. Exact at `K(gamma)` (`snakeExactAtKerGammaProof`):
 *      - Soundness: `v in K(b) => partial(v) = b(v) = 0`;
 *      - Completeness: `c(b(v)) = 0 & b(v) = b(a(u)) => v' := v - a(u) in K(b) & v - v' = a(u)`.
 *   3. Exact at `Q(alpha)` (`snakeExactAtCokerAlphaProof`):
 *      - Soundness: `c(b(v)) = 0 => partial(v) = b(v) in im(b)`;
 *      - Completeness: `x in K(c) & b(v) = x => c(b(v)) = 0 & partial(v) = x`.
 *   4. Exact at `Q(b)` (`snakeExactAtCokerBProof`):
 *      - Soundness: `x in K(c) => c(x) = 0`;
 *      - Completeness: `c(x) = c(b(v)) => x' := x - b(v) in K(c) & x - x' = b(v)`.
 */
export declare const snakeAllFourExactTy: Term;
export declare const snakeAllFourExactProof: Term;
/**
 * Short exact sequence row `0 -> A --i--> B --p--> D -> 0` in `AbGroup`:
 *   - `iInj`  : `i(a1) = i(a2) -> a1 = a2`
 *   - `piZero`: `p(i(a)) = 0`
 *   - `kerPEq`: `p(b) = 0 -> Σ a : A, i(a) = b`
 *   - `pSurj` : `Π d : D, Σ b : B, p(b) = d`
 * Notice: NO section `s : D -> B` (`AbHom`) is assumed! `pSurj` is plain fiberwise surjectivity!
 */
export declare function shortExactRowG(A: Term, B: Term, D: Term): Term;
export declare const serI: (R: Term) => Term;
export declare const serP: (R: Term) => Term;
export declare const serIInj: (R: Term, a1: Term, a2: Term, eqI: Term) => Term;
export declare const serPiZero: (R: Term, a: Term) => Term;
export declare const serKerP: (R: Term, b: Term, pbZero: Term) => Term;
export declare const serPSurj: (R: Term, d: Term) => Term;
/**
 * Direct LES Connecting Morphism Totality + Well-Definedness + Middle Exactness at `H_n(D)` & `H_{n-1}(A)`
 * + Snake–LES Positive-Sign Agreement (`0` axioms, `0` splitting assumed!).
 *
 * Given two adjacent short exact rows:
 *   Row `n`   : `0 -> A_n   --i_n-->   B_n   --p_n-->   D_n   -> 0`
 *   Row `n-1` : `0 -> A_{n-1} --i_{n-1}--> B_{n-1} --p_{n-1}--> D_{n-1} -> 0`
 * and commuting differentials `dA : A_n -> A_{n-1}`, `dB : B_n -> B_{n-1}`, `dD : D_n -> D_{n-1}`
 * (`i_{n-1} o dA = dB o i_n` and `p_{n-1} o dB = dD o p_n`):
 *   1. **Totality (`deltaTotal`)**: For every `zD : D_n` with `dD(zD) = 0`, constructs
 *      `(b_n : B_n, zA : A_{n-1})` with `p_n(b_n) = zD` and `i_{n-1}(zA) = +dB(b_n)`!
 *   2. **Well-Definedness (`deltaIndep`)**: Any two lifts `(b1, zA1)` and `(b2, zA2)` of the
 *      same `zD` satisfy `zA1 - zA2 in im(dA)` (zero splitting needed)!
 *   3. **Exactness at `H_n(D)` (`exactAtHD`)**: If `zA in im(dA)`, constructs a cycle
 *      `zB : B_n` (`dB(zB) = 0`) with `p_n(zB) = zD`!
 *   4. **Exactness at `H_{n-1}(A)` (`exactAtHA`)**:
 *      - Soundness: `i_{n-1}(zA) = dB(b_n) in im(dB)`;
 *      - Completeness: If `i_{n-1}(zA) = dB(b_n)`, then `zD := p_n(b_n)` satisfies `dD(zD) = 0`
 *        and `(b_n, zA)` witnesses `delta(zD) = [zA]`!
 *   5. **Snake–LES Positive-Sign Agreement (`snakePositiveAgreement`)**:
 *      Viewing `(i_n, dB, p_{n-1})` as a General Snake triple (`p_{n-1} o dB o i_n = 0`),
 *      for any lift `b_n` (`p_n(b_n) = zD`), the Snake boundary `partial(b_n) = dB(b_n)` equals
 *      `+i_{n-1}(zA)` (exact positive sign agreement)!
 */
export declare function sesChainSquareG(An: Term, Bn: Term, Dn: Term, Am1: Term, Bm1: Term, Dm1: Term): Term;
export declare const lesDirectAndSnakeAgreementTy: Term;
export declare const lesDirectAndSnakeAgreementProof: Term;
/**
 * **Theorem `les_exact_at_HB`** (3rd interior exactness position `H_n(A) -> H_n(B) -> H_n(D)`):
 * Given adjacent chain squares `(n+1 -> n)` and `(n -> n-1)`, if `zB : B_n` is a cycle
 * (`dB_n(zB) = 0`) whose image `p_n(zB) = dD_{n+1}(wD)` is a boundary in `D_n`,
 * constructs a cycle `zA : A_n` (`dA_n(zA) = 0`) and `wB : B_{n+1}` with
 * `zB - i_n(zA) = dB_{n+1}(wB)`!
 */
export declare function sesThreeRowWindowG(Ap1: Term, Bp1: Term, Dp1: Term, An: Term, Bn: Term, Dn: Term, Am1: Term, Bm1: Term, Dm1: Term): Term;
export declare const lesThreeRowExactAtHBTy: Term;
export declare const lesThreeRowExactAtHBProof: Term;
/**
 * **Theorem `les_two_window_chain`**:
 * Chaining two adjacent SES chain squares `(n+1 -> n)` and `(n -> n-1)` immediately
 * produces the paired connecting-morphism & exactness packages for BOTH degree `n+1 -> n`
 * and degree `n -> n-1` (`H_{n+1}(D) --delta_{n+1}--> H_n(A) -> H_n(B) -> H_n(D) --delta_n--> H_{n-1}(A)`)!
 */
export declare const lesTwoWindowChainTy: Term;
export declare const lesTwoWindowChainProof: Term;
export declare function installHomologyLesAndSnake(env: ElabEnv): ElabEnv;
