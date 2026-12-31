/**
 * Phase H4 Standard Library (Part 2): Arrow Category, Whole Kernel/Cokernel
 * Universal Adjunctions (`J ⊣ K` & `Q ⊣ I`), Derived `Coim(f) -> Im(f)` Canonical
 * Factorization, & `AbelianCat` (`endash/src/stdlib/abelian_adjunctions.ts`).
 *
 * Every categorical theorem in this module—monicness of kernels, epicness of
 * cokernels, Hom-equivalences `Hom_Arrow(J(T), f) ≃ Hom(T, K(f))` &
 * `Hom(Q(f), T) ≃ Hom_Arrow(f, I(T))`, and `imIncl o c(f) o coimProj = f`—is
 * proved from scratch in `endash` with `0` axioms!
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
export declare function kernelDataG(P: Term, A: Term, B: Term, f: Term): Term;
export declare const kerObj: (kd: Term) => Term;
export declare const kerIncl: (kd: Term) => Term;
export declare const kerAnn: (kd: Term) => Term;
export declare const kerLift: (kd: Term, T: Term, u: Term, h: Term) => Term;
export declare const kerLiftFac: (kd: Term, T: Term, u: Term, h: Term) => Term;
export declare const kerLiftUniq: (kd: Term, T: Term, u: Term, h: Term, w: Term, eqW: Term) => Term;
export declare function cokernelDataG(P: Term, A: Term, B: Term, f: Term): Term;
export declare const cokerObj: (cd: Term) => Term;
export declare const cokerProj: (cd: Term) => Term;
export declare const cokerAnn: (cd: Term) => Term;
export declare const cokerDesc: (cd: Term, T: Term, v: Term, h: Term) => Term;
export declare const cokerDescFac: (cd: Term, T: Term, v: Term, h: Term) => Term;
export declare const cokerDescUniq: (cd: Term, T: Term, v: Term, h: Term, w: Term, eqW: Term) => Term;
export declare function proveKernelInclMonic(P: Term, A: Term, B: Term, f: Term, kd: Term, T: Term, w1: Term, w2: Term, eqIncl: Term): Term;
export declare const kernelInclMonicTy: Term;
export declare const kernelInclMonicProof: Term;
export declare function proveCokernelProjEpic(P: Term, A: Term, B: Term, f: Term, cd: Term, T: Term, w1: Term, w2: Term, eqProj: Term): Term;
export declare const cokernelProjEpicTy: Term;
export declare const cokernelProjEpicProof: Term;
/**
 * Arrow-cone `Hom_Arrow(J(T), (A, B, f))` := `Σ (u : Hom(T, A)), f o u = 0`
 * (since the bottom leg `0 -> B` is uniquely `0`!).
 * Proves the whole `J ⊣ K` adjunction bijection:
 *   `to : (Σ u : Hom(T, A), f o u = 0) -> Hom(T, K(f))`
 *   `from : Hom(T, K(f)) -> (Σ u : Hom(T, A), f o u = 0)`
 *   with `fst(from(to(u, h))) = u` and `to(from(w)) = w`!
 */
export declare function kernelConeG(P: Term, A: Term, B: Term, f: Term, T: Term): Term;
export declare const kernelAdjunctionUnivTy: Term;
export declare const kernelAdjunctionUnivProof: Term;
/** Dual `Q ⊣ I` Cokernel Adjunction Universal Bijection (`Hom(Q(f), T) ≃ Σ v : Hom(B, T), v o f = 0`). */
export declare function cokernelCoconeG(P: Term, A: Term, B: Term, f: Term, T: Term): Term;
export declare const cokernelAdjunctionUnivTy: Term;
export declare const cokernelAdjunctionUnivProof: Term;
/**
 * Construct the canonical comparison morphism `c(f) : Coim(f) -> Im(f)` purely
 * categorically from:
 *   - `kerF : KernelData(P, A, B, f)` (`K = kerObj(kerF)`, `kappa : K -> A`)
 *   - `cokerF : CokernelData(P, A, B, f)` (`Q = cokerObj(cokerF)`, `pi : B -> Q`)
 *   - `coimF : CokernelData(P, K, A, kappa)` (`Coim = cokerObj(coimF)`, `coimProj : A -> Coim`)
 *   - `imF : KernelData(P, B, Q, pi)` (`Im = kerObj(imF)`, `imIncl : Im -> B`)
 * and prove `imIncl o (c(f) o coimProj) = f`!
 */
export declare function buildCoimToImComparison(P: Term, A: Term, B: Term, f: Term, kerF: Term, cokerF: Term, coimF: Term, imF: Term): {
    readonly map: Term;
    readonly factorizationProof: Term;
};
export declare const coimToImFactorizationTy: Term;
export declare const coimToImFactorizationProof: Term;
/**
 * `AbelianCat : Grpd 1`:
 * An `AdditiveCat` equipped with all kernels, all cokernels, and canonical isomorphism
 * `Coim(f) ≃ Im(f)` (`coimToImIso`).
 */
export declare const abelianCatG: Term;
export declare function installAbelianAdjunctions(env: ElabEnv): ElabEnv;
