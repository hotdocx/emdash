/**
 * Browser-Safe Untrusted Computational Group Theory Engine & LCF Witness Builder
 * (`endash/src/cas/perm_coset_cgt.ts`, `0` Node built-ins, `0` `any` casts, `0 LOC` TCB delta).
 *
 * Inspired by `AxiomMath/CFSG` and Bezem–Buchholtz–Cagne–Dundas–Grayson *Symmetry*:
 *   1. Deterministic **Schreier–Sims** Base & Strong Generating Set (BSGS) construction
 *      computing exact permutation group orders `|G| = ∏ |O_i|`, constructive word
 *      factorizations, membership/non-membership witnesses, and compact derived commutator
 *      subgroups `[G, G]` (certifying e.g. `|[A_4, A_4]| = 4` and `[A_5, A_5] = A_5` of order `60`);
 *   2. Deterministic **Todd–Coxeter** HLT/Felsch coset enumeration with union-find coincidence
 *      collapse and spanning Schreier representative trees (certifying e.g. `S_3` (`6`),
 *      `D_8` (`8`), quaternion `Q_8` (`8`), and icosahedral `⟨r, s | r^2, s^3, (rs)^5⟩ ≅ A_5` (`60`));
 *   3. Reifies compact LCF witnesses checked exclusively inside the trusted `endash` kernel
 *      (`PermGroup.{SchreierCert,MemberCert,DerivedOrderCert}` & `CosetEnum.CosetCert`),
 *      exposed to `.en` via `by cas_group` (`NC-17b` Part 3).
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
export type Perm = readonly number[];
export declare function idPerm(n: number): Perm;
export declare function isBijectionPerm(n: number, p: Perm): boolean;
export declare function permEq(a: Perm, b: Perm): boolean;
export declare function isIdentityPerm(n: number, p: Perm): boolean;
/** `(p ∘ q)(x) = p[q[x]]`. */
export declare function permComp(p: Perm, q: Perm): Perm;
export declare function permInv(p: Perm): Perm;
export declare function permCommutator(a: Perm, b: Perm): Perm;
export declare function permKey(p: Perm): string;
/** Evaluate `[i_0, ..., i_{r-1}]` right-to-left: `gens[i_0] ∘ ... ∘ gens[i_{r-1}]`. */
export declare function evalPermWord(n: number, gens: readonly Perm[], word: readonly number[]): Perm;
/** Invert a word over `symGens = gens ++ map inv gens` (`length = 2 * m`). */
export declare function invertSymGenWord(mOrigGens: number, word: readonly number[]): readonly number[];
export interface SchreierSimsResult {
    readonly degree: number;
    readonly gens: readonly Perm[];
    readonly order: number;
    readonly base: readonly number[];
    readonly sgs: readonly Perm[];
    /** Each `sgsWords[r]` expresses `sgs[r]` as a word in `symGens = gens ++ map inv gens`. */
    readonly sgsWords: readonly (readonly number[])[];
    /** Stabilization level `0 <= sgsLevels[r] < base.length` (`sgs[r]` fixes `base[0..lvl-1]`). */
    readonly sgsLevels: readonly number[];
    readonly orbits: readonly (readonly number[])[];
    /** `transvWords[i][t]` expresses `u_{i,t}` as a word in `sgs` using indices with `sgsLevels >= i`. */
    readonly transvWords: readonly (readonly (readonly number[])[])[];
    readonly transv: readonly (readonly Perm[])[];
}
export declare function siftWithBsgs(n: number, base: readonly number[], orbits: readonly (readonly number[])[], transv: readonly (readonly Perm[])[], sgsWords: readonly (readonly number[])[], transvWords: readonly (readonly (readonly number[])[])[], mOrigGens: number, startLevel: number, target: Perm): {
    readonly siftedToId: boolean;
    readonly residue: Perm;
    /** If `siftedToId` and `startLevel === 0`, expresses `target` in `symGens`: `target = u_0 u_1 ... u_{k-1}`. */
    readonly wordInSymGens: readonly number[];
};
export declare function computeSchreierSims(n: number, gens: readonly Perm[]): SchreierSimsResult;
export interface PermMembershipResult {
    readonly isMember: boolean;
    readonly wordInSymGens: readonly number[];
    readonly bsgs: SchreierSimsResult;
}
export declare function solvePermMembership(n: number, gens: readonly Perm[], target: Perm): PermMembershipResult;
export interface CommutatorConjTriple {
    readonly cWord: readonly number[];
    readonly uWord: readonly number[];
    readonly vWord: readonly number[];
}
export interface DerivedSubgroupResult {
    readonly degree: number;
    readonly gens: readonly Perm[];
    readonly hGens: readonly Perm[];
    readonly hCommWords: readonly (readonly CommutatorConjTriple[])[];
    readonly hBsgs: SchreierSimsResult;
    readonly derivedOrder: number;
}
/**
 * Compute a **compact** normal generating set `hGens` for `[G, G]` (`|hGens| <= log2(|[G, G]|)`):
 *   - Only appends a commutator or conjugate `cand` when `cand ∉ ⟨hGens⟩`, so `⟨hGens⟩`
 *     doubles in order on every addition (`|hGens| = 2` for `A_4` and `A_5`, instead of `59`!).
 */
export declare function computeDerivedSubgroupCertData(n: number, gens: readonly Perm[]): DerivedSubgroupResult;
export interface ToddCoxeterResult {
    readonly nGens: number;
    readonly relators: readonly (readonly number[])[];
    readonly subWords: readonly (readonly number[])[];
    readonly numCosets: number;
    /** `cosetPerms[j]` is the right-action permutation of generator `j` on `{0, ..., numCosets - 1}`. */
    readonly cosetPerms: readonly Perm[];
    readonly invCosetPerms: readonly Perm[];
    /** `repWords[c]` is a signed-literal word (`2*j` for `x_j`, `2*j+1` for `x_j^-1`) mapping `0 |-> c`. */
    readonly repWords: readonly (readonly number[])[];
}
export declare function genLit(genIdx: number, inv?: boolean): number;
export declare function enumerateToddCoxeter(nGens: number, relators: readonly (readonly number[])[], subWords: readonly (readonly number[])[], maxCosets?: number): ToddCoxeterResult;
export declare function traceCosetWord(cosetPerms: readonly Perm[], word: readonly number[], startCoset: number): number;
export declare function buildSymmetricGroupGens(n: number): readonly Perm[];
/** Dihedral group `D_8 <= Σ_4` generated by 4-cycle `(0 1 2 3)` and reflection `(1 3)`. */
export declare function buildDihedral8Gens(): readonly Perm[];
/** Tetrahedral alternating group `A_4 <= Σ_4` generated by `(0 1 2)` and `(1 2 3)`. */
export declare function buildAlternating4Gens(): readonly Perm[];
/** Grayson's icosahedral simple group `A_5 <= Σ_5` generated by `(0 1 2 3 4)` and `(0 1)(2 3)`. */
export declare function buildAlternating5Gens(): readonly Perm[];
/** `S_3 = ⟨r, s | r^2, s^3, (rs)^2⟩` (`nGens = 2`, order `6`). */
export declare function buildCoxeterS3Presentation(): {
    readonly nGens: number;
    readonly relators: readonly (readonly number[])[];
};
/** `D_8 = ⟨r, s | r^4, s^2, (rs)^2⟩` (`nGens = 2`, order `8`). */
export declare function buildCoxeterD8Presentation(): {
    readonly nGens: number;
    readonly relators: readonly (readonly number[])[];
};
/** Quaternion group `Q_8 = ⟨i, j | i^4 = 1, i^2 j^-2 = 1, i j i j^-1 = 1⟩` (order `8`). */
export declare function buildQuaternionQ8Presentation(): {
    readonly nGens: number;
    readonly relators: readonly (readonly number[])[];
};
/** Icosahedral presentation `⟨r, s | r^2 = 1, s^3 = 1, (rs)^5 = 1⟩ ≅ A_5` (order `60`). */
export declare function buildIcosahedralA5Presentation(): {
    readonly nGens: number;
    readonly relators: readonly (readonly number[])[];
};
export declare function reifyNatList(xs: readonly number[]): Term;
export declare function reifyNatList2(xss: readonly (readonly number[])[]): Term;
export declare function reifyNatList3(xsss: readonly (readonly (readonly number[])[])[]): Term;
export declare function reifyNatList4(xssss: readonly (readonly (readonly (readonly number[])[])[])[]): Term;
/** Closed non-dependent tuple type for `(base, (sgs, (sgsWords, (sgsLevels, (orbits, transvWords)))))`. */
export declare function mkSchreierDataTupleType(): Term;
export declare function packSchreierDataTupleTerm(baseT: Term, sgsT: Term, sgsWordsT: Term, sgsLevelsT: Term, orbitsT: Term, transvWordsT: Term): Term;
export interface ForgedSchreierOverrides {
    readonly gens?: readonly Perm[];
    readonly claimedOrder?: number;
    readonly base?: readonly number[];
    readonly sgs?: readonly Perm[];
    readonly sgsWords?: readonly (readonly number[])[];
    readonly sgsLevels?: readonly number[];
    readonly orbits?: readonly (readonly number[])[];
    readonly transvWords?: readonly (readonly (readonly number[])[])[];
}
export declare function buildSchreierCertWitnessTerm(solved: SchreierSimsResult, overrides?: ForgedSchreierOverrides): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function buildMemberCertWitnessTerm(n: number, gens: readonly Perm[], target: Perm, solved: PermMembershipResult, overrides?: {
    readonly expected?: boolean;
    readonly wordInSymGens?: readonly number[];
}): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function buildDerivedOrderCertWitnessTerm(solved: DerivedSubgroupResult, overrides?: {
    readonly derivedOrder?: number;
    readonly hGens?: readonly Perm[];
    readonly hCommWords?: readonly (readonly CommutatorConjTriple[])[];
}): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function buildCosetCertWitnessTerm(solved: ToddCoxeterResult, overrides?: {
    readonly numCosets?: number;
    readonly cosetPerms?: readonly Perm[];
    readonly invCosetPerms?: readonly Perm[];
    readonly repWords?: readonly (readonly number[])[];
}): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function installCgtTacticsOnly(env: ElabEnv): ElabEnv;
