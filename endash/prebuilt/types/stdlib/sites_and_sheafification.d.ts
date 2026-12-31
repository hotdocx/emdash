/**
 * Phase G4 Standard Library: Grothendieck Sites, Sieves, Yoneda-Reindexed
 * Sheafification HIT (`sheafifyFun`, `sheafRet`, `sheafGlue`, `sheafPullback`,
 * `sheafSilent`, `sheafRec`), Locality Theorem 20.1 (`a_J P` is a `J`-sheaf!),
 * Universal Reflector Equivalence (`PshHom(a_J P, Y) ≃ PshHom(P, Y)`),
 * Idempotence, Terminal Preservation, & Topos Consistency (`NC-11b`)
 * (`endash/src/stdlib/sites_and_sheafification.ts`).
 *
 * Replaces upstream `emdash2`'s 5 body-free `constant symbol` axioms across
 * `emdash2/emdash3_2_direct_cover_{completion_hit,completion_locality,completion_universality,sheafification}.lp`
 * (`30,427 LOC`) with a compact, Subject-Reduction-safe Yoneda-reindexed HIT
 * and 100% kernel-checked proofs (`0` axioms).
 */
import { CatTerm, Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
export declare function pshTypeG(K: CatTerm): Term;
export declare function pshSec(K: CatTerm, P: Term, U: Term): Term;
/** Restrict `s : P[U]` along `f : Hom_K(V, U)` (`f` is `U -> V` in `Op(K)`). */
export declare function pshRestr(K: CatTerm, P: Term, U: Term, V: Term, f: Term, s: Term): Term;
/** Constant presheaf `ConstPsh(K, A) : Functor(Op(K), GrpdCat(0))` for `A : Grpd 0`. */
export declare function constPsh(K: CatTerm, A: Term): Term;
/**
 * `Sieve(K, U)` (judgmentally identical to `sieveSemanticType` in `src/stdlib_types.ts`!):
 *   `Σ (R0 : Π V, Hom_K(V, U) -> Grpd 0),`
 *   `  (Π V f, IsPropGrpd(R0 V f)) × (Π V W f g, R0 V f -> R0 W (f ∘_K g))`
 */
export declare function sieveInlineG(K: CatTerm, U: Term): Term;
export declare const sieveDefFn: Term;
export declare function sieveG(K: CatTerm, U: Term): Term;
export declare const sieveR0: (R: Term, V: Term, f: Term) => Term;
export declare const sieveProp: (R: Term, V: Term, f: Term) => Term;
export declare const sieveClosed: (R: Term, V: Term, W: Term, f: Term, g: Term, r: Term) => Term;
export declare function mkSieve(K: CatTerm, U: Term, R0: Term, rProp: Term, rClosed: Term): Term;
/** Maximal sieve `⊤_U : Sieve(K, U)` (`R0(V, f) = Unit`). */
export declare function maxSieve(K: CatTerm, U: Term): Term;
/** Empty sieve `∅_U : Sieve(K, U)` (`R0(V, f) = Empty`). */
export declare function emptySieve(K: CatTerm, U: Term): Term;
/** Pullback sieve `pullbackSieve(K, U0, V, p, R) : Sieve(K, V)` along `p : Hom_K(V, U0)`. */
export declare function pullbackSieveInline(K: CatTerm, U0: Term, V: Term, p: Term, R: Term): Term;
export declare const pullbackSieveDefFn: Term;
export declare function pullbackSieve(K: CatTerm, U0: Term, V: Term, p: Term, R: Term): Term;
/**
 * **Strict Sieve Pullback Identity & Composition Laws (`refl`!)**:
 * Because `K : StrictCat 0` has judgmental unit & associativity, `(id_U)^* R = R` and
 * `q^* (p^* R) = (p ∘ q)^* R` hold **judgmentally by `refl`**!
 */
export declare const pullbackSieveIdTy: Term;
export declare const pullbackSieveIdProof: Term;
export declare const pullbackSieveCompTy: Term;
export declare const pullbackSieveCompProof: Term;
/**
 * **Member-Pullback Maximality Lemma (`memberPullbackIsMaximalProof`, `0` axioms!)**:
 * If `r : R_0(V, p)` (`p : V -> U` belongs to `R`), then `(p^* R)_0(W, h) ≃ Unit` for every `h : W -> V`!
 */
export declare const memberPullbackIsMaximalTy: Term;
export declare const memberPullbackIsMaximalProof: Term;
/** `SiteCovData(K)` (judgmentally identical to `siteCovDataSemanticType` in `src/stdlib_types.ts`!). */
export declare function siteCovDataInlineG(K: CatTerm): Term;
export declare const siteCovDataDefFn: Term;
export declare function siteCovDataG(K: CatTerm): Term;
export declare const covIsCov: (cov: Term, U: Term, R: Term) => Term;
export declare const covPullback: (cov: Term, U: Term, V: Term, p: Term, R: Term, c: Term) => Term;
/** Full Grothendieck Topology `GrothTopology(K)` (`SiteCovData(K) × maxCov × transCov`). */
export declare function grothTopologyG(K: CatTerm): Term;
export declare function pshMatchLawInlineG(K: CatTerm, F: Term, U: Term, R: Term, m0: Term): Term;
export declare const pshMatchDefFn: Term;
export declare function pshMatchG(K: CatTerm, F: Term, U: Term, R: Term): Term;
/** Proof that `pshMatchLawInlineG` is `IsPropGrpd` whenever `F` has `hSet` fibres (`isSetF`). */
export declare const pshMatchLawIsPropDefFn: Term;
/** Canonical restriction `ρ_{F, U, R}(s) : Match_F(U, R)` on any spine/concrete presheaf `F`. */
export declare function pshToMatch(K: CatTerm, F: Term, U: Term, R: Term, s: Term): Term;
/** Pullback matching family `p^* m : Match_F(V, p^* R)`. */
export declare function pullbackMatch(K: CatTerm, F: Term, U0: Term, V: Term, p: Term, R: Term, m: Term): Term;
export declare function isSetPshG(K: CatTerm, Y: Term): Term;
export declare function isSheafInlineG(K: CatTerm, cov: Term, Y: Term): Term;
export declare const isSheafDefFn: Term;
export declare function isSheafG(K: CatTerm, cov: Term, Y: Term): Term;
export declare function pshHomLawInlineG(K: CatTerm, F: Term, G: Term, mp: Term): Term;
export declare const pshHomDefFn: Term;
export declare function pshHomG(K: CatTerm, F: Term, G: Term): Term;
export declare const pshHomLawIsPropDefFn: Term;
/** Compose `psi : PshHom(K, G, H)` with `phi : PshHom(K, F, G)` (call-by-value shared global!). */
export declare function pshHomComp(K: CatTerm, F: Term, G: Term, H: Term, psi: Term, phi: Term): Term;
/** Unit morphism `η_P : PshHom(K, P, a_J P)` (`nat` holds by `refl`!). */
export declare function sheafUnitHom(K: CatTerm, cov: Term, P: Term): Term;
/** Un-reindexed cover amalgamation `glueAtU : Match_{aP}(U, R) -> (aP)[U]`. */
export declare function sheafGlueAtU(K: CatTerm, cov: Term, P: Term, U: Term, R: Term, c: Term, m: Term): Term;
/**
 * **Theorem 20.1a — Pointwise Locality (`sheafifyLocalityPointwiseProof`, `0` axioms!)**:
 * For every `(V, f : V -> U, r : R_0(V, f))` in a `J`-covering sieve `R` on `U`,
 *   `(a_J P)[f](glue_U(R, c, m)) =_{(a_J P)[V]} m_0(V, f, r)`!
 */
export declare const sheafifyLocalityPointwiseTy: Term;
export declare const sheafifyLocalityPointwiseProof: Term;
/**
 * **Theorem 20.1 — `a_J P` Is a `J`-Sheaf (`sheafifyIsSheafProof`, `0` axioms!)**:
 * Combines `sheafifyLocalityPointwiseProof` (`ρ_R ∘ glue_R = id`) with `sheafSilent`
 * (`glue_R ∘ ρ_R = id`) to prove `IsSheaf(K, cov, sheafifyFun(K, cov, P))` unconditionally!
 */
export declare const sheafifyIsSheafTy: Term;
export declare const sheafifyIsSheafProof: Term;
/**
 * **Reflector Universal Equivalence (`sheafifyUniversalEquivProof`, `0` axioms!)**:
 * For every `hSet`-valued `J`-sheaf `(Y, isSetY, isSheafY)` and presheaf `P`,
 *   `PshHom(K, a_J P, Y) ≃ PshHom(K, P, Y)`!
 */
export declare const sheafifyUniversalEquivTy: Term;
export declare const sheafifyUniversalEquivProof: Term;
/**
 * **Terminal Presheaf Preservation (`sheafifyPreservesTerminalProof`, `0` axioms!)**:
 * `ConstPsh(K, Unit)` is a `J`-sheaf on EVERY site `(K, cov)`, so `(a_J 1)[U] ≃ Unit`!
 */
export declare const sheafifyPreservesTerminalTy: Term;
export declare const sheafifyPreservesTerminalProof: Term;
/** `IsSetGrpd(Unit)` proved constructively via `eqJ` (`0` axioms!). */
export declare const unitIsSetTerm: Term;
/** `IsSetGrpd(Empty)` proved constructively (`0` axioms!). */
export declare const emptyIsSetTerm: Term;
/**
 * Transfer `IsPropGrpd(B)` back across a retraction `(to : A -> B, from : B -> A, leftInv : ∀ a, from(to a) = a)`.
 */
export declare function isPropFromRetract(A: Term, B: Term, toFn: Term, fromFn: Term, leftInv: Term, isPropB: Term): Term;
/**
 * **HoTT Lemma 3.3.4 (`isPropIsSet`, `0` axioms!)**:
 * Every proposition (`IsPropGrpd P`) is an `hSet` (`IsSetGrpd P`), proved constructively
 * via left path-cancellation (`eqJ` on free right endpoint `a`) + `apd` of `isPropP(x, -)`.
 */
export declare function isPropIsSet(P: Term, isPropP: Term): Term;
/**
 * **Function Extensionality Equivalence (`piFunextEquiv`, `0` axioms!)**:
 * `(f =_{Π x:dom, cod x} g) ≃ (Π x:dom, f x =_{cod x} g x)`, using `piFunext(x ↦ refl) ≡ refl`!
 */
export declare function piFunextEquiv(name: string, dom: Term, cod: (x: Term) => Term, lhsFn: Term, rhsFn: Term): Term;
/** Dependent products of `IsSetGrpd` families are `IsSetGrpd` (`0` axioms!). */
export declare function piOfSetIsSet(name: string, dom: Term, cod: (x: Term) => Term, hSetCod: (x: Term) => Term): Term;
/** Dependent sums of `IsPropGrpd` families over an `IsPropGrpd` base are `IsPropGrpd`. */
export declare function sigmaOfPropIsProp(name: string, A: Term, B: (a: Term) => Term, hPropA: Term, hPropB: (a: Term) => Term): Term;
/** Dependent sums of `IsSetGrpd` families over an `IsSetGrpd` base are `IsSetGrpd` (`0` axioms!). */
export declare function sigmaOfSetIsSet(name: string, A: Term, B: (a: Term) => Term, hSetA: Term, hSetB: (a: Term) => Term): Term;
/** Non-dependent binary product of `IsSetGrpd` types is `IsSetGrpd` (`0` axioms!). */
export declare function prodOfSetIsSet(A: Term, B: Term, hSetA: Term, hSetB: Term): Term;
export declare const isPropIsSetGlobalTy: Term;
export declare const isPropIsSetGlobalProof: Term;
export declare const piOfSetIsSetGlobalTy: Term;
export declare const piOfSetIsSetGlobalProof: Term;
export declare const sigmaOfSetIsSetGlobalTy: Term;
export declare const sigmaOfSetIsSetGlobalProof: Term;
export declare const prodOfSetIsSetGlobalTy: Term;
export declare const prodOfSetIsSetGlobalProof: Term;
/** Construct a path `(a1, b1) =_{A × B} (a2, b2)` from `pa : a1 = a2` and `pb : b1 = b2`. */
export declare function prodPairEq(A: Term, B: Term, a1: Term, a2: Term, b1: Term, b2: Term, pa: Term, pb: Term): Term;
/**
 * **Idempotence of Grothendieck Sheafification (`sheafifyIdempotentEquivProof`, `0` axioms!)**:
 * For EVERY site `(K, cov)`, presheaf `P`, and object `U : Obj K`:
 *   `TypeEquiv((a_J (a_J P))[U], (a_J P)[U])`!
 */
export declare const sheafifyIdempotentEquivTy: Term;
export declare const sheafifyIdempotentEquivProof: Term;
/**
 * **Binary Product of `J`-Sheaves Is a `J`-Sheaf (`pshProdIsSheafProof`, `0` axioms!)**.
 */
export declare const pshProdIsSheafTy: Term;
export declare const pshProdIsSheafProof: Term;
/**
 * **Exponential `Y^X` of a `J`-Sheaf `Y` by ANY Presheaf `X` Is a `J`-Sheaf (`pshExpIsSheafProof`, `0` axioms!)**.
 */
export declare const pshExpIsSheafTy: Term;
export declare const pshExpIsSheafProof: Term;
/**
 * **Binary Product Preservation / Left-Exactness of `a_J` (`sheafifyPreservesBinaryProdProof`, `0` axioms!)**:
 * For EVERY site `(K, cov)`, presheaves `P, Q : Psh(K)`, and object `U : Obj K`:
 *   `TypeEquiv((a_J (P × Q))[U], (a_J P)[U] × (a_J Q)[U])`!
 * Together with `sheafifyPreservesTerminalProof`, this completes finite-limit left-exactness
 * of the Grothendieck sheafification reflector `a_J : Psh(K) -> Sh(K, J)`!
 */
export declare const sheafifyPreservesBinaryProdTy: Term;
export declare const sheafifyPreservesBinaryProdProof: Term;
/** `NonDegenerateSite(K, cov)`: every covering sieve `R ∈ J(U)` contains at least one arrow `(V, f, r)`. */
export declare function nonDegenerateSiteG(K: CatTerm, cov: Term): Term;
/**
 * **`NC-11b` Consistency Theorem 1 (`nonDegenerateEmptySheafifyConsistentProof`, `0` axioms!)**:
 * On ANY non-degenerate site `(K, cov)` (where no empty sieve is covering),
 * `(a_J EmptyPsh)[U] -> Empty` holds at every object `U : Obj K` — proving that the
 * `Sheafify` HIT preserves logical consistency (`Empty` remains uninhabited)!
 */
export declare const nonDegenerateEmptySheafifyConsistentTy: Term;
export declare const nonDegenerateEmptySheafifyConsistentProof: Term;
/**
 * **`NC-11b` Degenerate-Locus Contrast Theorem 2 (`degenerateEmptyCoverCollapsesToUnitProof`, `0` axioms!)**:
 * Conversely, at an inconsistent / empty Zariski locus `U0` (such as `D(0) = ∅`) where the
 * empty sieve `∅_{U0}` IS `J`-covering (`c0 : isCov(U0, emptySieve(K, U0))`), the sheafification
 * `(a_J EmptyPsh)[U0]` canonically collapses to `Unit` (`(a_J EmptyPsh)[U0] ≃ Unit`)!
 */
export declare const degenerateEmptyCoverCollapsesToUnitTy: Term;
export declare const degenerateEmptyCoverCollapsesToUnitProof: Term;
export declare function ensureSheafGlobals(globals?: GlobalEnv): GlobalEnv;
export declare function installSitesAndSheafification(env: ElabEnv): ElabEnv;
