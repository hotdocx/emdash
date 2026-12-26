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

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  catAsTerm,
  catVar,
  compCell,
  emptyExFalso,
  emptyG,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  eqTrans,
  fapp0,
  fappCell,
  fstG,
  funTypeGrpd,
  globalRef,
  grpdCat,
  grpdU,
  homCat,
  idCell,
  lamFun,
  lamG,
  localCoreCat,
  objGrpd,
  opCat,
  pairG,
  pairNonDepG,
  piFunext,
  piG,
  piHapply,
  prodG,
  pshExp,
  pshProd,
  refl,
  sheafGlue,
  sheafIsSet,
  sheafPullback,
  sheafRec,
  sheafRet,
  sheafSilent,
  sheafifyFun,
  sigmaG,
  sndG,
  strictCatU,
  tt,
  unitG,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { quasiInverseG, isSetGrpdG, mkInverseData, inverseDataG } from './equiv';
import { eqInSetIsProp, isPropGrpdG, piOfPropIsProp, sigmaSubtypeEq } from './weighted_limits';

// ============================================================================
// 1. Presheaves, Sieves, Pullback Sieves (`refl` Functoriality!), & Topologies
// ============================================================================

export function pshTypeG(K: CatTerm): Term {
  return funTypeGrpd(opCat(K), grpdCat(0));
}

export function pshSec(K: CatTerm, P: Term, U: Term): Term {
  return fapp0(opCat(K), grpdCat(0), P, U);
}

/** Restrict `s : P[U]` along `f : Hom_K(V, U)` (`f` is `U -> V` in `Op(K)`). */
export function pshRestr(K: CatTerm, P: Term, U: Term, V: Term, f: Term, s: Term): Term {
  return appG(fappCell(opCat(K), grpdCat(0), P, U, V, f), s);
}

/** Constant presheaf `ConstPsh(K, A) : Functor(Op(K), GrpdCat(0))` for `A : Grpd 0`. */
export function constPsh(K: CatTerm, A: Term): Term {
  return lamFun('_U', opCat(K), grpdCat(0), () => A);
}

/**
 * `Sieve(K, U)` (judgmentally identical to `sieveSemanticType` in `src/stdlib_types.ts`!):
 *   `Σ (R0 : Π V, Hom_K(V, U) -> Grpd 0),`
 *   `  (Π V f, IsPropGrpd(R0 V f)) × (Π V W f g, R0 V f -> R0 W (f ∘_K g))`
 */
export function sieveInlineG(K: CatTerm, U: Term): Term {
  const ObjK = objGrpd(K);
  const homIntoU = (V: Term): Term => objGrpd(homCat(K, V, U));
  const r0Ty = piG('V', ObjK, (V) => piG('f', homIntoU(V), () => grpdU(0)));
  return sigmaG('R0', r0Ty, (R0) =>
    prodG(
      piG('V', ObjK, (V) =>
        piG('f', homIntoU(V), (f) => isPropGrpdG(appG(R0, V, f))),
      ),
      piG('V', ObjK, (V) =>
        piG('W', ObjK, (W) =>
          piG('f', homIntoU(V), (f) =>
            piG('g', objGrpd(homCat(K, W, V)), (g) =>
              arrG(appG(R0, V, f), appG(R0, W, compCell(K, W, V, U, f, g))),
            ),
          ),
        ),
      ),
    ),
  );
}

export const sieveDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return lamG('U', objGrpd(K), (U) => sieveInlineG(K, U));
});

export function sieveG(K: CatTerm, U: Term): Term {
  return appG(globalRef('Sheaf.Sieve'), catAsTerm(K), U);
}

export const sieveR0 = (R: Term, V: Term, f: Term): Term => appG(fstG(R), V, f);
export const sieveProp = (R: Term, V: Term, f: Term): Term => appG(fstG(sndG(R)), V, f);
export const sieveClosed = (R: Term, V: Term, W: Term, f: Term, g: Term, r: Term): Term =>
  appG(sndG(sndG(R)), V, W, f, g, r);

export function mkSieve(K: CatTerm, U: Term, R0: Term, rProp: Term, rClosed: Term): Term {
  const ObjK = objGrpd(K);
  const homIntoU = (V: Term): Term => objGrpd(homCat(K, V, U));
  const r0Ty = piG('V', ObjK, (V) => piG('f', homIntoU(V), () => grpdU(0)));
  const propLaw = (r: Term): Term =>
    piG('V', ObjK, (V) => piG('f', homIntoU(V), (f) => isPropGrpdG(appG(r, V, f))));
  const closedLaw = (r: Term): Term =>
    piG('V', ObjK, (V) =>
      piG('W', ObjK, (W) =>
        piG('f', homIntoU(V), (f) =>
          piG('g', objGrpd(homCat(K, W, V)), (g) =>
            arrG(appG(r, V, f), appG(r, W, compCell(K, W, V, U, f, g))),
          ),
        ),
      ),
    );
  return pairG(
    'R0',
    r0Ty,
    (r) => prodG(propLaw(r), closedLaw(r)),
    R0,
    pairNonDepG(propLaw(R0), closedLaw(R0), rProp, rClosed),
  );
}

/** Maximal sieve `⊤_U : Sieve(K, U)` (`R0(V, f) = Unit`). */
export function maxSieve(K: CatTerm, U: Term): Term {
  const ObjK = objGrpd(K);
  const homIntoU = (V: Term): Term => objGrpd(homCat(K, V, U));
  return mkSieve(
    K,
    U,
    lamG('V', ObjK, (V) => lamG('_f', homIntoU(V), () => unitG)),
    lamG('V', ObjK, (V) =>
      lamG('_f', homIntoU(V), () => lamG('_p', unitG, () => lamG('_q', unitG, () => refl(unitG, tt)))),
    ),
    lamG('V', ObjK, (V) =>
      lamG('W', ObjK, (W) =>
        lamG('_f', homIntoU(V), () =>
          lamG('_g', objGrpd(homCat(K, W, V)), () => lamG('_r', unitG, () => tt)),
        ),
      ),
    ),
  );
}

/** Empty sieve `∅_U : Sieve(K, U)` (`R0(V, f) = Empty`). */
export function emptySieve(K: CatTerm, U: Term): Term {
  const ObjK = objGrpd(K);
  const homIntoU = (V: Term): Term => objGrpd(homCat(K, V, U));
  return mkSieve(
    K,
    U,
    lamG('V', ObjK, (V) => lamG('_f', homIntoU(V), () => emptyG)),
    lamG('V', ObjK, (V) =>
      lamG('_f', homIntoU(V), () =>
        lamG('p', emptyG, (p) => lamG('q', emptyG, (q) => emptyExFalso(eqG(emptyG, p, q), p))),
      ),
    ),
    lamG('V', ObjK, (V) =>
      lamG('W', ObjK, (W) =>
        lamG('_f', homIntoU(V), () =>
          lamG('_g', objGrpd(homCat(K, W, V)), () => lamG('r', emptyG, (r) => r)),
        ),
      ),
    ),
  );
}

/** Pullback sieve `pullbackSieve(K, U0, V, p, R) : Sieve(K, V)` along `p : Hom_K(V, U0)`. */
export function pullbackSieveInline(
  K: CatTerm,
  U0: Term,
  V: Term,
  p: Term,
  R: Term,
): Term {
  const ObjK = objGrpd(K);
  const homIntoV = (X: Term): Term => objGrpd(homCat(K, X, V));
  return mkSieve(
    K,
    V,
    lamG('W', ObjK, (W) =>
      lamG('h', homIntoV(W), (h) => sieveR0(R, W, compCell(K, W, V, U0, p, h))),
    ),
    lamG('W', ObjK, (W) =>
      lamG('h', homIntoV(W), (h) => sieveProp(R, W, compCell(K, W, V, U0, p, h))),
    ),
    lamG('W', ObjK, (W) =>
      lamG('Z', ObjK, (Z) =>
        lamG('h', homIntoV(W), (h) =>
          lamG('k', objGrpd(homCat(K, Z, W)), (k) =>
            lamG('r', sieveR0(R, W, compCell(K, W, V, U0, p, h)), (r) =>
              sieveClosed(R, W, Z, compCell(K, W, V, U0, p, h), k, r),
            ),
          ),
        ),
      ),
    ),
  );
}

export const pullbackSieveDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('U0', ObjK, (U0) =>
    lamG('V', ObjK, (V) =>
      lamG('p', objGrpd(homCat(K, V, U0)), (p) =>
        lamG('R', sieveG(K, U0), (R) => pullbackSieveInline(K, U0, V, p, R)),
      ),
    ),
  );
});

export function pullbackSieve(K: CatTerm, U0: Term, V: Term, p: Term, R: Term): Term {
  return appG(globalRef('Sheaf.pullbackSieve'), catAsTerm(K), U0, V, p, R);
}

/**
 * **Strict Sieve Pullback Identity & Composition Laws (`refl`!)**:
 * Because `K : StrictCat 0` has judgmental unit & associativity, `(id_U)^* R = R` and
 * `q^* (p^* R) = (p ∘ q)^* R` hold **judgmentally by `refl`**!
 */
export const pullbackSieveIdTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return piG('U', objGrpd(K), (U) =>
    piG('R', sieveG(K, U), (R) =>
      eqG(sieveG(K, U), pullbackSieve(K, U, U, idCell(K, U), R), R),
    ),
  );
});

export const pullbackSieveIdProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return lamG('U', objGrpd(K), (U) =>
    lamG('R', sieveG(K, U), (R) => refl(sieveG(K, U), R)),
  );
});

export const pullbackSieveCompTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return piG('U', ObjK, (U) =>
    piG('V', ObjK, (V) =>
      piG('W', ObjK, (W) =>
        piG('p', objGrpd(homCat(K, V, U)), (p) =>
          piG('q', objGrpd(homCat(K, W, V)), (q) =>
            piG('R', sieveG(K, U), (R) =>
              eqG(
                sieveG(K, W),
                pullbackSieve(K, V, W, q, pullbackSieve(K, U, V, p, R)),
                pullbackSieve(K, U, W, compCell(K, W, V, U, p, q), R),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

export const pullbackSieveCompProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('U', ObjK, (U) =>
    lamG('V', ObjK, (V) =>
      lamG('W', ObjK, (W) =>
        lamG('p', objGrpd(homCat(K, V, U)), (p) =>
          lamG('q', objGrpd(homCat(K, W, V)), (q) =>
            lamG('R', sieveG(K, U), (R) =>
              refl(sieveG(K, W), pullbackSieve(K, U, W, compCell(K, W, V, U, p, q), R)),
            ),
          ),
        ),
      ),
    ),
  );
});

/**
 * **Member-Pullback Maximality Lemma (`memberPullbackIsMaximalProof`, `0` axioms!)**:
 * If `r : R_0(V, p)` (`p : V -> U` belongs to `R`), then `(p^* R)_0(W, h) ≃ Unit` for every `h : W -> V`!
 */
export const memberPullbackIsMaximalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return piG('U', ObjK, (U) =>
    piG('V', ObjK, (V) =>
      piG('p', objGrpd(homCat(K, V, U)), (p) =>
        piG('R', sieveG(K, U), (R) =>
          arrG(
            sieveR0(R, V, p),
            piG('W', ObjK, (W) =>
              piG('h', objGrpd(homCat(K, W, V)), (h) =>
                inverseDataG(sieveR0(pullbackSieve(K, U, V, p, R), W, h), unitG),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

export const memberPullbackIsMaximalProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('U', ObjK, (U) =>
    lamG('V', ObjK, (V) =>
      lamG('p', objGrpd(homCat(K, V, U)), (p) =>
        lamG('R', sieveG(K, U), (R) =>
          lamG('r', sieveR0(R, V, p), (r) =>
            lamG('W', ObjK, (W) =>
              lamG('h', objGrpd(homCat(K, W, V)), (h) => {
                const ph = compCell(K, W, V, U, p, h);
                const rWH = sieveR0(R, W, ph);
                const wit = sieveClosed(R, V, W, p, h, r);
                return mkInverseData(
                  rWH,
                  unitG,
                  lamG('_x', rWH, () => tt),
                  lamG('_u', unitG, () => wit),
                  lamG('x', rWH, (x) => appG(sieveProp(R, W, ph), wit, x)),
                  lamG('_u', unitG, () => refl(unitG, tt)),
                );
              }),
            ),
          ),
        ),
      ),
    ),
  );
});

/** `SiteCovData(K)` (judgmentally identical to `siteCovDataSemanticType` in `src/stdlib_types.ts`!). */
export function siteCovDataInlineG(K: CatTerm): Term {
  const ObjK = objGrpd(K);
  const isCovTy = piG('U', ObjK, (U) => arrG(sieveG(K, U), grpdU(0)));
  return sigmaG('isCov', isCovTy, (isCov) =>
    piG('U', ObjK, (U) =>
      piG('V', ObjK, (V) =>
        piG('p', objGrpd(homCat(K, V, U)), (p) =>
          piG('R', sieveG(K, U), (R) =>
            arrG(appG(isCov, U, R), appG(isCov, V, pullbackSieve(K, U, V, p, R))),
          ),
        ),
      ),
    ),
  );
}

export const siteCovDataDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) =>
  siteCovDataInlineG(catVar(sK)),
);

export function siteCovDataG(K: CatTerm): Term {
  return appG(globalRef('Sheaf.SiteCovData'), catAsTerm(K));
}

export const covIsCov = (cov: Term, U: Term, R: Term): Term => appG(fstG(cov), U, R);
export const covPullback = (cov: Term, U: Term, V: Term, p: Term, R: Term, c: Term): Term =>
  appG(sndG(cov), U, V, p, R, c);

/** Full Grothendieck Topology `GrothTopology(K)` (`SiteCovData(K) × maxCov × transCov`). */
export function grothTopologyG(K: CatTerm): Term {
  const ObjK = objGrpd(K);
  return sigmaG('cov', siteCovDataG(K), (cov) =>
    prodG(
      piG('U', ObjK, (U) => covIsCov(cov, U, maxSieve(K, U))),
      piG('U', ObjK, (U) =>
        piG('R', sieveG(K, U), (R) =>
          piG('S', sieveG(K, U), (S) =>
            arrG(
              covIsCov(cov, U, R),
              arrG(
                piG('V', ObjK, (V) =>
                  piG('f', objGrpd(homCat(K, V, U)), (f) =>
                    arrG(sieveR0(R, V, f), covIsCov(cov, V, pullbackSieve(K, U, V, f, S))),
                  ),
                ),
                covIsCov(cov, U, S),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

// ============================================================================
// 2. Matching Families, `IsSheaf`, `PshHom`, & Theorem 20.1 (Locality of `a_J P`)
// ============================================================================

export function pshMatchLawInlineG(
  K: CatTerm,
  F: Term,
  U: Term,
  R: Term,
  m0: Term,
): Term {
  const ObjK = objGrpd(K);
  return piG('V', ObjK, (V) =>
    piG('W', ObjK, (W) =>
      piG('f', objGrpd(homCat(K, V, U)), (f) =>
        piG('g', objGrpd(homCat(K, W, V)), (g) =>
          piG('r', sieveR0(R, V, f), (r) =>
            eqG(
              pshSec(K, F, W),
              pshRestr(K, F, V, W, g, appG(m0, V, f, r)),
              appG(m0, W, compCell(K, W, V, U, f, g), sieveClosed(R, V, W, f, g, r)),
            ),
          ),
        ),
      ),
    ),
  );
}

export const pshMatchDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('F', pshTypeG(K), (F) =>
    lamG('U', ObjK, (U) =>
      lamG('R', sieveG(K, U), (R) =>
        sigmaG(
          'm0',
          piG('V', ObjK, (V) =>
            piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, F, V))),
          ),
          (m0) => pshMatchLawInlineG(K, F, U, R, m0),
        ),
      ),
    ),
  );
});

export function pshMatchG(K: CatTerm, F: Term, U: Term, R: Term): Term {
  return appG(globalRef('Sheaf.Match'), catAsTerm(K), F, U, R);
}

/** Proof that `pshMatchLawInlineG` is `IsPropGrpd` whenever `F` has `hSet` fibres (`isSetF`). */
export const pshMatchLawIsPropDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('F', pshTypeG(K), (F) =>
    lamG(
      'isSetF',
      piG('X', ObjK, (X) => isSetGrpdG(pshSec(K, F, X))),
      (isSetF) =>
        lamG('U', ObjK, (U) =>
          lamG('R', sieveG(K, U), (R) =>
            lamG(
              'm0',
              piG('V', ObjK, (V) =>
                piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, F, V))),
              ),
              (m0) => {
                const eqAt = (V: Term, W: Term, f: Term, g: Term, r: Term): Term =>
                  eqG(
                    pshSec(K, F, W),
                    pshRestr(K, F, V, W, g, appG(m0, V, f, r)),
                    appG(m0, W, compCell(K, W, V, U, f, g), sieveClosed(R, V, W, f, g, r)),
                  );
                return piOfPropIsProp(
                  'V',
                  ObjK,
                  (V) =>
                    piG('W', ObjK, (W) =>
                      piG('f', objGrpd(homCat(K, V, U)), (f) =>
                        piG('g', objGrpd(homCat(K, W, V)), (g) =>
                          piG('r', sieveR0(R, V, f), (r) => eqAt(V, W, f, g, r)),
                        ),
                      ),
                    ),
                  (V) =>
                    piOfPropIsProp(
                      'W',
                      ObjK,
                      (W) =>
                        piG('f', objGrpd(homCat(K, V, U)), (f) =>
                          piG('g', objGrpd(homCat(K, W, V)), (g) =>
                            piG('r', sieveR0(R, V, f), (r) => eqAt(V, W, f, g, r)),
                          ),
                        ),
                      (W) =>
                        piOfPropIsProp(
                          'f',
                          objGrpd(homCat(K, V, U)),
                          (f) =>
                            piG('g', objGrpd(homCat(K, W, V)), (g) =>
                              piG('r', sieveR0(R, V, f), (r) => eqAt(V, W, f, g, r)),
                            ),
                          (f) =>
                            piOfPropIsProp(
                              'g',
                              objGrpd(homCat(K, W, V)),
                              (g) => piG('r', sieveR0(R, V, f), (r) => eqAt(V, W, f, g, r)),
                              (g) =>
                                piOfPropIsProp(
                                  'r',
                                  sieveR0(R, V, f),
                                  (r) => eqAt(V, W, f, g, r),
                                  (r) =>
                                    eqInSetIsProp(
                                      pshSec(K, F, W),
                                      appG(isSetF, W),
                                      pshRestr(K, F, V, W, g, appG(m0, V, f, r)),
                                      appG(m0, W, compCell(K, W, V, U, f, g), sieveClosed(R, V, W, f, g, r)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                );
              },
            ),
          ),
        ),
    ),
  );
});

/** Canonical restriction `ρ_{F, U, R}(s) : Match_F(U, R)` on any spine/concrete presheaf `F`. */
export function pshToMatch(K: CatTerm, F: Term, U: Term, R: Term, s: Term): Term {
  const ObjK = objGrpd(K);
  const famTy = piG('V', ObjK, (V) =>
    piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, F, V))),
  );
  return pairG(
    'm0',
    famTy,
    (m0) => pshMatchLawInlineG(K, F, U, R, m0),
    lamG('V', ObjK, (V) =>
      lamG('f', objGrpd(homCat(K, V, U)), (f) =>
        lamG('_r', sieveR0(R, V, f), () => pshRestr(K, F, U, V, f, s)),
      ),
    ),
    lamG('V', ObjK, (V) =>
      lamG('W', ObjK, (W) =>
        lamG('f', objGrpd(homCat(K, V, U)), (f) =>
          lamG('g', objGrpd(homCat(K, W, V)), (g) =>
            lamG('_r', sieveR0(R, V, f), () =>
              refl(pshSec(K, F, W), pshRestr(K, F, U, W, compCell(K, W, V, U, f, g), s)),
            ),
          ),
        ),
      ),
    ),
  );
}

/** Pullback matching family `p^* m : Match_F(V, p^* R)`. */
export function pullbackMatch(
  K: CatTerm,
  F: Term,
  U0: Term,
  V: Term,
  p: Term,
  R: Term,
  m: Term,
): Term {
  const ObjK = objGrpd(K);
  const pbR = pullbackSieve(K, U0, V, p, R);
  const famTy = piG('W', ObjK, (W) =>
    piG('h', objGrpd(homCat(K, W, V)), (h) => arrG(sieveR0(pbR, W, h), pshSec(K, F, W))),
  );
  return pairG(
    'm0',
    famTy,
    (m0) => pshMatchLawInlineG(K, F, V, pbR, m0),
    lamG('W', ObjK, (W) =>
      lamG('h', objGrpd(homCat(K, W, V)), (h) =>
        lamG('r', sieveR0(R, W, compCell(K, W, V, U0, p, h)), (r) =>
          appG(fstG(m), W, compCell(K, W, V, U0, p, h), r),
        ),
      ),
    ),
    lamG('W', ObjK, (W) =>
      lamG('Z', ObjK, (Z) =>
        lamG('h', objGrpd(homCat(K, W, V)), (h) =>
          lamG('k', objGrpd(homCat(K, Z, W)), (k) =>
            lamG('r', sieveR0(R, W, compCell(K, W, V, U0, p, h)), (r) =>
              appG(sndG(m), W, Z, compCell(K, W, V, U0, p, h), k, r),
            ),
          ),
        ),
      ),
    ),
  );
}

export function isSetPshG(K: CatTerm, Y: Term): Term {
  return piG('U', objGrpd(K), (U) => isSetGrpdG(pshSec(K, Y, U)));
}

export function isSheafInlineG(K: CatTerm, cov: Term, Y: Term): Term {
  const ObjK = objGrpd(K);
  return piG('U', ObjK, (U) =>
    piG('R', sieveG(K, U), (R) =>
      arrG(
        covIsCov(cov, U, R),
        quasiInverseG(
          pshSec(K, Y, U),
          pshMatchG(K, Y, U, R),
          lamG('y', pshSec(K, Y, U), (y) => pshToMatch(K, Y, U, R, y)),
        ),
      ),
    ),
  );
}

export const isSheafDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('Y', pshTypeG(K), (Y) => isSheafInlineG(K, cov, Y)),
  );
});

export function isSheafG(K: CatTerm, cov: Term, Y: Term): Term {
  return appG(globalRef('Sheaf.IsSheaf'), catAsTerm(K), cov, Y);
}

export function pshHomLawInlineG(K: CatTerm, F: Term, G: Term, mp: Term): Term {
  const ObjK = objGrpd(K);
  return piG('U', ObjK, (U) =>
    piG('V', ObjK, (V) =>
      piG('f', objGrpd(homCat(K, V, U)), (f) =>
        piG('x', pshSec(K, F, U), (x) =>
          eqG(
            pshSec(K, G, V),
            pshRestr(K, G, U, V, f, appG(mp, U, x)),
            appG(mp, V, pshRestr(K, F, U, V, f, x)),
          ),
        ),
      ),
    ),
  );
}

export const pshHomDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('F', pshTypeG(K), (F) =>
    lamG('G', pshTypeG(K), (G) =>
      sigmaG(
        'map',
        piG('U', ObjK, (U) => arrG(pshSec(K, F, U), pshSec(K, G, U))),
        (mp) => pshHomLawInlineG(K, F, G, mp),
      ),
    ),
  );
});

export function pshHomG(K: CatTerm, F: Term, G: Term): Term {
  return appG(globalRef('Sheaf.PshHom'), catAsTerm(K), F, G);
}

export const pshHomLawIsPropDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('F', pshTypeG(K), (F) =>
    lamG('G', pshTypeG(K), (G) =>
      lamG('isSetG', isSetPshG(K, G), (isSetG) =>
        lamG(
          'mp',
          piG('U', ObjK, (U) => arrG(pshSec(K, F, U), pshSec(K, G, U))),
          (mp) => {
            const eqAt = (U: Term, V: Term, f: Term, x: Term): Term =>
              eqG(
                pshSec(K, G, V),
                pshRestr(K, G, U, V, f, appG(mp, U, x)),
                appG(mp, V, pshRestr(K, F, U, V, f, x)),
              );
            return piOfPropIsProp(
              'U',
              ObjK,
              (U) =>
                piG('V', ObjK, (V) =>
                  piG('f', objGrpd(homCat(K, V, U)), (f) => piG('x', pshSec(K, F, U), (x) => eqAt(U, V, f, x))),
                ),
              (U) =>
                piOfPropIsProp(
                  'V',
                  ObjK,
                  (V) => piG('f', objGrpd(homCat(K, V, U)), (f) => piG('x', pshSec(K, F, U), (x) => eqAt(U, V, f, x))),
                  (V) =>
                    piOfPropIsProp(
                      'f',
                      objGrpd(homCat(K, V, U)),
                      (f) => piG('x', pshSec(K, F, U), (x) => eqAt(U, V, f, x)),
                      (f) =>
                        piOfPropIsProp(
                          'x',
                          pshSec(K, F, U),
                          (x) => eqAt(U, V, f, x),
                          (x) =>
                            eqInSetIsProp(
                              pshSec(K, G, V),
                              appG(isSetG, V),
                              pshRestr(K, G, U, V, f, appG(mp, U, x)),
                              appG(mp, V, pshRestr(K, F, U, V, f, x)),
                            ),
                        ),
                    ),
                ),
            );
          },
        ),
      ),
    ),
  );
});

const pshHomCompNatGlobalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return piG('F', pshTypeG(K), (F) =>
    piG('G', pshTypeG(K), (G) =>
      piG('H', pshTypeG(K), (H) =>
        piG('psi', pshHomG(K, G, H), (psi) =>
          piG('phi', pshHomG(K, F, G), (phi) =>
            pshHomLawInlineG(
              K,
              F,
              H,
              lamG('U', ObjK, (U) =>
                lamG('x', pshSec(K, F, U), (x) => appG(fstG(psi), U, appG(fstG(phi), U, x))),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

const pshHomCompNatGlobalProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('F', pshTypeG(K), (F) =>
    lamG('G', pshTypeG(K), (G) =>
      lamG('H', pshTypeG(K), (H) =>
        lamG('psi', pshHomG(K, G, H), (psi) =>
          lamG('phi', pshHomG(K, F, G), (phi) =>
            lamG('U', ObjK, (U) =>
              lamG('V', ObjK, (V) =>
                lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                  lamG('x', pshSec(K, F, U), (x) => {
                    const phiUX = appG(fstG(phi), U, x);
                    const step1 = appG(sndG(psi), U, V, f, phiUX);
                    const step2 = eqAp(
                      pshSec(K, G, V),
                      pshSec(K, H, V),
                      lamG('gv', pshSec(K, G, V), (gv) => appG(fstG(psi), V, gv)),
                      pshRestr(K, G, U, V, f, phiUX),
                      appG(fstG(phi), V, pshRestr(K, F, U, V, f, x)),
                      appG(sndG(phi), U, V, f, x),
                    );
                    return eqTrans(
                      pshSec(K, H, V),
                      pshRestr(K, H, U, V, f, appG(fstG(psi), U, phiUX)),
                      appG(fstG(psi), V, pshRestr(K, G, U, V, f, phiUX)),
                      appG(fstG(psi), V, appG(fstG(phi), V, pshRestr(K, F, U, V, f, x))),
                      step2,
                      step1,
                    );
                  }),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

const pshHomCompGlobalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return piG('F', pshTypeG(K), (F) =>
    piG('G', pshTypeG(K), (G) =>
      piG('H', pshTypeG(K), (H) =>
        piG('_psi', pshHomG(K, G, H), () => arrG(pshHomG(K, F, G), pshHomG(K, F, H))),
      ),
    ),
  );
});

const pshHomCompGlobalDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('F', pshTypeG(K), (F) =>
    lamG('G', pshTypeG(K), (G) =>
      lamG('H', pshTypeG(K), (H) =>
        lamG('psi', pshHomG(K, G, H), (psi) =>
          lamG('phi', pshHomG(K, F, G), (phi) => {
            const mapTy = piG('U', ObjK, (U) => arrG(pshSec(K, F, U), pshSec(K, H, U)));
            const compMap = lamG('U', ObjK, (U) =>
              lamG('x', pshSec(K, F, U), (x) => appG(fstG(psi), U, appG(fstG(phi), U, x))),
            );
            return pairG(
              'map',
              mapTy,
              (mp) => pshHomLawInlineG(K, F, H, mp),
              compMap,
              appG(globalRef('Sheaf.__pshHomCompNat'), catAsTerm(K), F, G, H, psi, phi),
            );
          }),
        ),
      ),
    ),
  );
});

/** Compose `psi : PshHom(K, G, H)` with `phi : PshHom(K, F, G)` (call-by-value shared global!). */
export function pshHomComp(
  K: CatTerm,
  F: Term,
  G: Term,
  H: Term,
  psi: Term,
  phi: Term,
): Term {
  return appG(globalRef('Sheaf.__pshHomComp'), catAsTerm(K), F, G, H, psi, phi);
}

/** Unit morphism `η_P : PshHom(K, P, a_J P)` (`nat` holds by `refl`!). */
export function sheafUnitHom(K: CatTerm, cov: Term, P: Term): Term {
  const ObjK = objGrpd(K);
  const aP = sheafifyFun(K, cov, P);
  const mapTy = piG('U', ObjK, (U) => arrG(pshSec(K, P, U), pshSec(K, aP, U)));
  return pairG(
    'map',
    mapTy,
    (mp) => pshHomLawInlineG(K, P, aP, mp),
    lamG('U', ObjK, (U) => lamG('x', pshSec(K, P, U), (x) => sheafRet(K, cov, P, U, x))),
    lamG('U', ObjK, (U) =>
      lamG('V', ObjK, (V) =>
        lamG('f', objGrpd(homCat(K, V, U)), (f) =>
          lamG('x', pshSec(K, P, U), (x) =>
            refl(pshSec(K, aP, V), sheafRet(K, cov, P, V, pshRestr(K, P, U, V, f, x))),
          ),
        ),
      ),
    ),
  );
}

/** Un-reindexed cover amalgamation `glueAtU : Match_{aP}(U, R) -> (aP)[U]`. */
export function sheafGlueAtU(
  K: CatTerm,
  cov: Term,
  P: Term,
  U: Term,
  R: Term,
  c: Term,
  m: Term,
): Term {
  return sheafGlue(K, cov, P, U, U, idCell(K, U), R, c, m);
}

/**
 * **Theorem 20.1a — Pointwise Locality (`sheafifyLocalityPointwiseProof`, `0` axioms!)**:
 * For every `(V, f : V -> U, r : R_0(V, f))` in a `J`-covering sieve `R` on `U`,
 *   `(a_J P)[f](glue_U(R, c, m)) =_{(a_J P)[V]} m_0(V, f, r)`!
 */
// Ordinary sheaf constructions use the local core of K. An arrow stays an
// arrow of K. Between arrows the input is an actual path, so precomposition
// transports both the components of a section and its naturality witness.
export const sheafifyLocalityPointwiseTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('P', pshTypeG(K), (P) => {
      const aP = sheafifyFun(K, cov, P);
      return piG('U', ObjK, (U) =>
        piG('R', sieveG(K, U), (R) =>
          piG('c', covIsCov(cov, U, R), (c) =>
            piG('m', pshMatchG(K, aP, U, R), (m) =>
              piG('V', ObjK, (V) =>
                piG('f', objGrpd(homCat(K, V, U)), (f) =>
                  piG('r', sieveR0(R, V, f), (r) =>
                    eqG(
                      pshSec(K, aP, V),
                      pshRestr(K, aP, U, V, f, sheafGlueAtU(K, cov, P, U, R, c, m)),
                      appG(fstG(m), V, f, r),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      );
    }),
  );
});

export const sheafifyLocalityPointwiseProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('P', pshTypeG(K), (P) => {
      const aP = sheafifyFun(K, cov, P);
      const isSetAP = lamG('X', ObjK, (X) => sheafIsSet(K, cov, P, X));
      return lamG('U', ObjK, (U) =>
        lamG('R', sieveG(K, U), (R) =>
          lamG('c', covIsCov(cov, U, R), (c) =>
            lamG('m', pshMatchG(K, aP, U, R), (m) =>
              lamG('V', ObjK, (V) =>
                lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                  lamG('r', sieveR0(R, V, f), (r) => {
                    const secV = pshSec(K, aP, V);
                    const s0 = appG(fstG(m), V, f, r);
                    const pbR = pullbackSieve(K, U, V, f, R);
                    const pbCov = covPullback(cov, U, V, f, R, c);
                    const pbM = pullbackMatch(K, aP, U, V, f, R, m);
                    const rhoS0 = pshToMatch(K, aP, V, pbR, s0);
                    const matchPbTy = pshMatchG(K, aP, V, pbR);

                    // Step 1: `(aP)[f](glueAtU(U, R, c, m)) ≡ sheafGlue(U, V, f, R, c, m)` by `refl`!
                    // `sheafPullback` equates `sheafGlue(U, V, f, R, c, m)` to `glueAtU(V, pbR, pbCov, pbM)`:
                    const stepPb = sheafPullback(K, cov, P, U, V, f, R, c, m);

                    // Step 2: `pbM = rhoS0` in `Match_{aP}(V, pbR)`!
                    const famPbTy = piG('W', ObjK, (W) =>
                      piG('h', objGrpd(homCat(K, W, V)), (h) =>
                        arrG(sieveR0(pbR, W, h), pshSec(K, aP, W)),
                      ),
                    );
                    const eqFst = piFunext(
                      'W',
                      ObjK,
                      (W) =>
                        piG('h', objGrpd(homCat(K, W, V)), (h) =>
                          arrG(sieveR0(pbR, W, h), pshSec(K, aP, W)),
                        ),
                      fstG(pbM),
                      fstG(rhoS0),
                      lamG('W', ObjK, (W) =>
                        piFunext(
                          'h',
                          objGrpd(homCat(K, W, V)),
                          (h) => arrG(sieveR0(pbR, W, h), pshSec(K, aP, W)),
                          appG(fstG(pbM), W),
                          appG(fstG(rhoS0), W),
                          lamG('h', objGrpd(homCat(K, W, V)), (h) => {
                            const fh = compCell(K, W, V, U, f, h);
                            const secW = pshSec(K, aP, W);
                            const rClosedFH = sieveClosed(R, V, W, f, h, r);
                            return piFunext(
                              'rw',
                              sieveR0(R, W, fh),
                              () => secW,
                              appG(fstG(pbM), W, h),
                              appG(fstG(rhoS0), W, h),
                              lamG('rw', sieveR0(R, W, fh), (rw) => {
                                // `snd(m)(V, W, f, h, r) : (aP)[h](s0) = m_0(W, fh, rClosedFH)`
                                const natEq = appG(sndG(m), V, W, f, h, r);
                                // `sieveProp(R, W, fh, rClosedFH, rw) : rClosedFH = rw`
                                const propEq = appG(sieveProp(R, W, fh), rClosedFH, rw);
                                const congR = eqAp(
                                  sieveR0(R, W, fh),
                                  secW,
                                  lamG('u', sieveR0(R, W, fh), (u) => appG(fstG(m), W, fh, u)),
                                  rClosedFH,
                                  rw,
                                  propEq,
                                );
                                const rhsToLhs = eqTrans(
                                  secW,
                                  pshRestr(K, aP, V, W, h, s0),
                                  appG(fstG(m), W, fh, rClosedFH),
                                  appG(fstG(m), W, fh, rw),
                                  congR,
                                  natEq,
                                );
                                return eqSym(secW, pshRestr(K, aP, V, W, h, s0), appG(fstG(m), W, fh, rw), rhsToLhs);
                              }),
                            );
                          }),
                        ),
                      ),
                    );

                    const eqMatch = sigmaSubtypeEq(
                      'm0',
                      famPbTy,
                      (m0v) => pshMatchLawInlineG(K, aP, V, pbR, m0v),
                      (m0v) =>
                        appG(
                          globalRef('Sheaf.__matchLawIsProp'),
                          catAsTerm(K),
                          aP,
                          isSetAP,
                          V,
                          pbR,
                          m0v,
                        ),
                      pbM,
                      rhoS0,
                      eqFst,
                    );

                    const gluePbM = sheafGlueAtU(K, cov, P, V, pbR, pbCov, pbM);
                    const glueRhoS0 = sheafGlueAtU(K, cov, P, V, pbR, pbCov, rhoS0);
                    const stepCong = eqAp(
                      matchPbTy,
                      secV,
                      lamG('mm', matchPbTy, (mm) => sheafGlueAtU(K, cov, P, V, pbR, pbCov, mm)),
                      pbM,
                      rhoS0,
                      eqMatch,
                    );
                    const stepSilent = sheafSilent(K, cov, P, V, pbR, pbCov, s0);
                    const step12 = eqTrans(
                      secV,
                      pshRestr(K, aP, U, V, f, sheafGlueAtU(K, cov, P, U, R, c, m)),
                      gluePbM,
                      glueRhoS0,
                      stepCong,
                      stepPb,
                    );
                    return eqTrans(
                      secV,
                      pshRestr(K, aP, U, V, f, sheafGlueAtU(K, cov, P, U, R, c, m)),
                      glueRhoS0,
                      s0,
                      stepSilent,
                      step12,
                    );
                  }),
                ),
              ),
            ),
          ),
        ),
      );
    }),
  );
});

/**
 * **Theorem 20.1 — `a_J P` Is a `J`-Sheaf (`sheafifyIsSheafProof`, `0` axioms!)**:
 * Combines `sheafifyLocalityPointwiseProof` (`ρ_R ∘ glue_R = id`) with `sheafSilent`
 * (`glue_R ∘ ρ_R = id`) to prove `IsSheaf(K, cov, sheafifyFun(K, cov, P))` unconditionally!
 */
export const sheafifyIsSheafTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('P', pshTypeG(K), (P) => isSheafG(K, cov, sheafifyFun(K, cov, P))),
  );
});

export const sheafifyIsSheafProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('P', pshTypeG(K), (P) => {
      const aP = sheafifyFun(K, cov, P);
      const isSetAP = lamG('X', ObjK, (X) => sheafIsSet(K, cov, P, X));
      return lamG('U', ObjK, (U) =>
        lamG('R', sieveG(K, U), (R) =>
          lamG('c', covIsCov(cov, U, R), (c) => {
            const secU = pshSec(K, aP, U);
            const matchUR = pshMatchG(K, aP, U, R);
            const rhoFn = lamG('s', secU, (s) => pshToMatch(K, aP, U, R, s));
            const glueFn = lamG('m', matchUR, (m) => sheafGlueAtU(K, cov, P, U, R, c, m));
            const leftLawTy = (g: Term): Term =>
              piG('s', secU, (s) => eqG(secU, appG(g, appG(rhoFn, s)), s));
            const rightLawTy = (g: Term): Term =>
              piG('m', matchUR, (m) => eqG(matchUR, appG(rhoFn, appG(g, m)), m));

            const leftInv = lamG('s', secU, (s) => sheafSilent(K, cov, P, U, R, c, s));

            const famTy = piG('V', ObjK, (V) =>
              piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, aP, V))),
            );
            const rightInv = lamG('m', matchUR, (m) => {
              const rhoGlue = pshToMatch(K, aP, U, R, sheafGlueAtU(K, cov, P, U, R, c, m));
              const eqFst = piFunext(
                'V',
                ObjK,
                (V) => piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, aP, V))),
                fstG(rhoGlue),
                fstG(m),
                lamG('V', ObjK, (V) =>
                  piFunext(
                    'f',
                    objGrpd(homCat(K, V, U)),
                    (f) => arrG(sieveR0(R, V, f), pshSec(K, aP, V)),
                    appG(fstG(rhoGlue), V),
                    appG(fstG(m), V),
                    lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                      piFunext(
                        'r',
                        sieveR0(R, V, f),
                        () => pshSec(K, aP, V),
                        appG(fstG(rhoGlue), V, f),
                        appG(fstG(m), V, f),
                        lamG('r', sieveR0(R, V, f), (r) =>
                          appG(
                            globalRef('Sheaf.sheafify_locality_pointwise'),
                            catAsTerm(K),
                            cov,
                            P,
                            U,
                            R,
                            c,
                            m,
                            V,
                            f,
                            r,
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              );
              return sigmaSubtypeEq(
                'm0',
                famTy,
                (m0v) => pshMatchLawInlineG(K, aP, U, R, m0v),
                (m0v) => appG(globalRef('Sheaf.__matchLawIsProp'), catAsTerm(K), aP, isSetAP, U, R, m0v),
                rhoGlue,
                m,
                eqFst,
              );
            });

            return pairG(
              'inv',
              arrG(matchUR, secU),
              (g) => prodG(leftLawTy(g), rightLawTy(g)),
              glueFn,
              pairNonDepG(leftLawTy(glueFn), rightLawTy(glueFn), leftInv, rightInv),
            );
          }),
        ),
      );
    }),
  );
});

// ============================================================================
// 3. Universal Reflector Equivalence `a_J ⊣ ι`, Idempotence, Terminal, & `NC-11b`
// ============================================================================

/**
 * **Reflector Universal Equivalence (`sheafifyUniversalEquivProof`, `0` axioms!)**:
 * For every `hSet`-valued `J`-sheaf `(Y, isSetY, isSheafY)` and presheaf `P`,
 *   `PshHom(K, a_J P, Y) ≃ PshHom(K, P, Y)`!
 */
export const sheafifyUniversalEquivTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('P', pshTypeG(K), (P) =>
      piG('Y', pshTypeG(K), (Y) =>
        piG('isSetY', isSetPshG(K, Y), () =>
          piG('isSheafY', isSheafG(K, cov, Y), () =>
            inverseDataG(pshHomG(K, sheafifyFun(K, cov, P), Y), pshHomG(K, P, Y)),
          ),
        ),
      ),
    ),
  );
});

export const sheafifyUniversalEquivProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('P', pshTypeG(K), (P) =>
      lamG('Y', pshTypeG(K), (Y) =>
        lamG('isSetY', isSetPshG(K, Y), (isSetY) =>
          lamG('isSheafY', isSheafG(K, cov, Y), (isSheafY) => {
            const aP = sheafifyFun(K, cov, P);
            const homAPY = pshHomG(K, aP, Y);
            const homPY = pshHomG(K, P, Y);
            const unitP = sheafUnitHom(K, cov, P);

            const toFn = lamG('psi', homAPY, (psi) => pshHomComp(K, P, aP, Y, psi, unitP));
            const fromFn = lamG('phi', homPY, (phi) =>
              fstG(sheafRec(K, cov, P, Y, isSetY, isSheafY, phi)),
            );

            const mapPYTy = piG('U', ObjK, (U) => arrG(pshSec(K, P, U), pshSec(K, Y, U)));
            const mapAPYTy = piG('U', ObjK, (U) => arrG(pshSec(K, aP, U), pshSec(K, Y, U)));

            // `rightInv(phi)` (`(from phi) ∘ η_P = phi`): `fst` reduces by `refl`!
            const rightInv = lamG('phi', homPY, (phi) =>
              sigmaSubtypeEq(
                'map',
                mapPYTy,
                (mp) => pshHomLawInlineG(K, P, Y, mp),
                (mp) => appG(globalRef('Sheaf.__pshHomLawIsProp'), catAsTerm(K), P, Y, isSetY, mp),
                appG(toFn, appG(fromFn, phi)),
                phi,
                refl(mapPYTy, fstG(phi)),
              ),
            );

            // `leftInv(psi)` (`from(psi ∘ η_P) = psi`): uses `snd(sheafRec)` uniqueness!
            const leftInv = lamG('psi', homAPY, (psi) => {
              const restricted = pshHomComp(K, P, aP, Y, psi, unitP);
              const recPair = sheafRec(K, cov, P, Y, isSetY, isSheafY, restricted);
              const ext = fstG(recPair);
              const uniq = sndG(recPair);
              const agreeRefl = lamG('U', ObjK, (U) =>
                lamG('x', pshSec(K, P, U), (x) =>
                  refl(pshSec(K, Y, U), appG(fstG(psi), U, sheafRet(K, cov, P, U, x))),
                ),
              );
              const pwPsiEqExt = appG(uniq, psi, agreeRefl);
              const eqFst = piFunext(
                'U',
                ObjK,
                (U) => arrG(pshSec(K, aP, U), pshSec(K, Y, U)),
                fstG(ext),
                fstG(psi),
                lamG('U', ObjK, (U) =>
                  piFunext(
                    's',
                    pshSec(K, aP, U),
                    () => pshSec(K, Y, U),
                    appG(fstG(ext), U),
                    appG(fstG(psi), U),
                    lamG('s', pshSec(K, aP, U), (s) =>
                      eqSym(
                        pshSec(K, Y, U),
                        appG(fstG(psi), U, s),
                        appG(fstG(ext), U, s),
                        appG(pwPsiEqExt, U, s),
                      ),
                    ),
                  ),
                ),
              );
              return sigmaSubtypeEq(
                'map',
                mapAPYTy,
                (mp) => pshHomLawInlineG(K, aP, Y, mp),
                (mp) => appG(globalRef('Sheaf.__pshHomLawIsProp'), catAsTerm(K), aP, Y, isSetY, mp),
                ext,
                psi,
                eqFst,
              );
            });

            return mkInverseData(homAPY, homPY, toFn, fromFn, leftInv, rightInv);
          }),
        ),
      ),
    ),
  );
});

/**
 * **Terminal Presheaf Preservation (`sheafifyPreservesTerminalProof`, `0` axioms!)**:
 * `ConstPsh(K, Unit)` is a `J`-sheaf on EVERY site `(K, cov)`, so `(a_J 1)[U] ≃ Unit`!
 */
export const sheafifyPreservesTerminalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('U', objGrpd(K), (U) =>
      inverseDataG(pshSec(K, sheafifyFun(K, cov, constPsh(K, unitG)), U), unitG),
    ),
  );
});

export const sheafifyPreservesTerminalProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  const onePsh = constPsh(K, unitG);
  return lamG('cov', siteCovDataG(K), (cov) => {
    const a1 = sheafifyFun(K, cov, onePsh);
    return lamG('U', ObjK, (U) => {
      const secU = pshSec(K, a1, U);
      const unitIsSet = lamG('_X', ObjK, () => unitIsSetTerm);
      const unitIsSheaf = lamG('X', ObjK, (X) =>
        lamG('R', sieveG(K, X), (R) =>
          lamG('_c', covIsCov(cov, X, R), () => {
            const matchTy = pshMatchG(K, onePsh, X, R);
            const rhoFn = lamG('u', unitG, (u) => pshToMatch(K, onePsh, X, R, u));
            const amalgFn = lamG('_m', matchTy, () => tt);
            const leftTy = (g: Term): Term => piG('u', unitG, (u) => eqG(unitG, appG(g, appG(rhoFn, u)), u));
            const rightTy = (g: Term): Term => piG('m', matchTy, (m) => eqG(matchTy, appG(rhoFn, appG(g, m)), m));
            const famTy = piG('V', ObjK, (V) =>
              piG('f', objGrpd(homCat(K, V, X)), (f) => arrG(sieveR0(R, V, f), unitG)),
            );
            return pairG(
              'inv',
              arrG(matchTy, unitG),
              (g) => prodG(leftTy(g), rightTy(g)),
              amalgFn,
              pairNonDepG(
                leftTy(amalgFn),
                rightTy(amalgFn),
                lamG('_u', unitG, () => refl(unitG, tt)),
                lamG('m', matchTy, (m) =>
                  sigmaSubtypeEq(
                    'm0',
                    famTy,
                    (m0v) => pshMatchLawInlineG(K, onePsh, X, R, m0v),
                    (m0v) => appG(globalRef('Sheaf.__matchLawIsProp'), catAsTerm(K), onePsh, unitIsSet, X, R, m0v),
                    pshToMatch(K, onePsh, X, R, tt),
                    m,
                    refl(famTy, fstG(m)),
                  ),
                ),
              ),
            );
          }),
        ),
      );

      // Unique map `a1 -> onePsh` is `(X, _s) => tt`; composing with `η_{onePsh} : onePsh -> a1`
      // gives an endomorphism `etaTo : PshHom(K, a1, a1)` agreeing with `id_{a1}` on `ret`!
      const idOneHom = pairG(
        'map',
        piG('X', ObjK, () => arrG(unitG, unitG)),
        (mp) => pshHomLawInlineG(K, onePsh, onePsh, mp),
        lamG('_X', ObjK, () => lamG('_u', unitG, () => tt)),
        lamG('_X', ObjK, () =>
          lamG('_Y', ObjK, () => lamG('_f', unitG, () => lamG('_u', unitG, () => refl(unitG, tt)))),
        ),
      );
      void idOneHom;

      const toOneHom = pairG(
        'map',
        piG('X', ObjK, (X) => arrG(pshSec(K, a1, X), unitG)),
        (mp) => pshHomLawInlineG(K, a1, onePsh, mp),
        lamG('X', ObjK, (X) => lamG('_s', pshSec(K, a1, X), () => tt)),
        lamG('X', ObjK, (X) =>
          lamG('Y', ObjK, (Y) =>
            lamG('_f', objGrpd(homCat(K, Y, X)), () =>
              lamG('_s', pshSec(K, a1, X), () => refl(unitG, tt)),
            ),
          ),
        ),
      );
      const unitHom = sheafUnitHom(K, cov, onePsh);
      const etaAfterTo = pshHomComp(K, a1, onePsh, a1, unitHom, toOneHom);
      const idA1Hom = pairG(
        'map',
        piG('X', ObjK, (X) => arrG(pshSec(K, a1, X), pshSec(K, a1, X))),
        (mp) => pshHomLawInlineG(K, a1, a1, mp),
        lamG('X', ObjK, (X) => lamG('s', pshSec(K, a1, X), (s) => s)),
        lamG('X', ObjK, (X) =>
          lamG('Y', ObjK, (Y) =>
            lamG('f', objGrpd(homCat(K, Y, X)), (f) =>
              lamG('s', pshSec(K, a1, X), (s) => refl(pshSec(K, a1, Y), pshRestr(K, a1, X, Y, f, s))),
            ),
          ),
        ),
      );
      const isSetA1 = lamG('X', ObjK, (X) => sheafIsSet(K, cov, onePsh, X));
      const isSheafA1 = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, onePsh);
      const recA1 = sheafRec(K, cov, onePsh, a1, isSetA1, isSheafA1, unitHom);
      const uniqA1 = sndG(recA1);
      const reflOnRet = lamG('X', ObjK, (X) =>
        lamG('_u', unitG, () => refl(pshSec(K, a1, X), sheafRet(K, cov, onePsh, X, tt))),
      );
      const etaEqExt = appG(uniqA1, etaAfterTo, reflOnRet);
      const idEqExt = appG(uniqA1, idA1Hom, reflOnRet);

      void unitIsSheaf;
      return mkInverseData(
        secU,
        unitG,
        lamG('_s', secU, () => tt),
        lamG('_u', unitG, () => sheafRet(K, cov, onePsh, U, tt)),
        lamG('s', secU, (s) =>
          eqTrans(
            secU,
            sheafRet(K, cov, onePsh, U, tt),
            appG(fstG(fstG(recA1)), U, s),
            s,
            eqSym(secU, s, appG(fstG(fstG(recA1)), U, s), appG(idEqExt, U, s)),
            appG(etaEqExt, U, s),
          ),
        ),
        lamG('_u', unitG, () => refl(unitG, tt)),
      );
    });
  });
});

/** `IsSetGrpd(Unit)` proved constructively via `eqJ` (`0` axioms!). */
export const unitIsSetTerm: Term = lamG('x', unitG, () =>
  lamG('y', unitG, () =>
    lamG('p', eqG(unitG, tt, tt), (p) =>
      lamG('q', eqG(unitG, tt, tt), (q) => {
        const pEqRefl = {
          tag: 'eq-j',
          ty: unitG,
          base: tt,
          yVar: { id: 920101, name: '_y' },
          pVar: { id: 920102, name: 'vp' },
          motive: eqG(eqG(unitG, tt, tt), { tag: 'var', sym: { id: 920102, name: 'vp' } }, refl(unitG, tt)),
          reflCase: refl(eqG(unitG, tt, tt), refl(unitG, tt)),
          target: tt,
          path: p,
        } as const;
        const qEqRefl = {
          tag: 'eq-j',
          ty: unitG,
          base: tt,
          yVar: { id: 920103, name: '_y' },
          pVar: { id: 920104, name: 'vq' },
          motive: eqG(eqG(unitG, tt, tt), { tag: 'var', sym: { id: 920104, name: 'vq' } }, refl(unitG, tt)),
          reflCase: refl(eqG(unitG, tt, tt), refl(unitG, tt)),
          target: tt,
          path: q,
        } as const;
        return eqTrans(
          eqG(unitG, tt, tt),
          p,
          refl(unitG, tt),
          q,
          eqSym(eqG(unitG, tt, tt), q, refl(unitG, tt), qEqRefl),
          pEqRefl,
        );
      }),
    ),
  ),
);

/** `IsSetGrpd(Empty)` proved constructively (`0` axioms!). */
export const emptyIsSetTerm: Term = lamG('x', emptyG, (x) =>
  emptyExFalso(
    piG('y', emptyG, (y) =>
      piG('p', eqG(emptyG, x, y), (p) =>
        piG('q', eqG(emptyG, x, y), (q) => eqG(eqG(emptyG, x, y), p, q)),
      ),
    ),
    x,
  ),
);

// ============================================================================
// 3b. Constructive HoTT `hSet` Closure, Idempotence of `a_J`, & Binary Products
// ============================================================================

/**
 * Transfer `IsPropGrpd(B)` back across a retraction `(to : A -> B, from : B -> A, leftInv : ∀ a, from(to a) = a)`.
 */
export function isPropFromRetract(
  A: Term,
  B: Term,
  toFn: Term,
  fromFn: Term,
  leftInv: Term,
  isPropB: Term,
): Term {
  return lamG('a1', A, (a1) =>
    lamG('a2', A, (a2) => {
      const to1 = appG(toFn, a1);
      const to2 = appG(toFn, a2);
      const mid = eqAp(B, A, fromFn, to1, to2, appG(isPropB, to1, to2));
      return eqTrans(
        A,
        a1,
        appG(fromFn, to1),
        a2,
        eqTrans(A, appG(fromFn, to1), appG(fromFn, to2), a2, appG(leftInv, a2), mid),
        eqSym(A, appG(fromFn, to1), a1, appG(leftInv, a1)),
      );
    }),
  );
}

/**
 * **HoTT Lemma 3.3.4 (`isPropIsSet`, `0` axioms!)**:
 * Every proposition (`IsPropGrpd P`) is an `hSet` (`IsSetGrpd P`), proved constructively
 * via left path-cancellation (`eqJ` on free right endpoint `a`) + `apd` of `isPropP(x, -)`.
 */
export function isPropIsSet(P: Term, isPropP: Term): Term {
  return lamG('y', P, (y) =>
    lamG('z', P, (z) => {
      const gy = appG(isPropP, y, y);
      const apdAt = (z0: Term, p0: Term): Term =>
        eqJ(
          P,
          y,
          ['z1', 'p1'],
          (z1, p1) => eqG(eqG(P, y, z1), eqTrans(P, y, y, z1, p1, gy), appG(isPropP, y, z1)),
          refl(eqG(P, y, y), gy),
          z0,
          p0,
        );
      const cancelLeft = eqJ(
        P,
        y,
        ['a', 's'],
        (a, s) =>
          piG('w', P, (w) =>
            piG('p0', eqG(P, a, w), (p0) =>
              piG('q0', eqG(P, a, w), (q0) =>
                arrG(
                  eqG(eqG(P, y, w), eqTrans(P, y, a, w, p0, s), eqTrans(P, y, a, w, q0, s)),
                  eqG(eqG(P, a, w), p0, q0),
                ),
              ),
            ),
          ),
        lamG('w', P, (w) =>
          lamG('p0', eqG(P, y, w), (p0) =>
            lamG('q0', eqG(P, y, w), (q0) =>
              lamG('h', eqG(eqG(P, y, w), p0, q0), (h) => h),
            ),
          ),
        ),
        y,
        gy,
      );
      return lamG('p', eqG(P, y, z), (p) =>
        lamG('q', eqG(P, y, z), (q) => {
          const gz = appG(isPropP, y, z);
          const hp = apdAt(z, p);
          const hq = apdAt(z, q);
          const bothEq = eqTrans(
            eqG(P, y, z),
            eqTrans(P, y, y, z, p, gy),
            gz,
            eqTrans(P, y, y, z, q, gy),
            eqSym(eqG(P, y, z), eqTrans(P, y, y, z, q, gy), gz, hq),
            hp,
          );
          return appG(cancelLeft, z, p, q, bothEq);
        }),
      );
    }),
  );
}

/**
 * **Function Extensionality Equivalence (`piFunextEquiv`, `0` axioms!)**:
 * `(f =_{Π x:dom, cod x} g) ≃ (Π x:dom, f x =_{cod x} g x)`, using `piFunext(x ↦ refl) ≡ refl`!
 */
export function piFunextEquiv(
  name: string,
  dom: Term,
  cod: (x: Term) => Term,
  lhsFn: Term,
  rhsFn: Term,
): Term {
  const piTy = piG(name, dom, cod);
  const eqPiTy = eqG(piTy, lhsFn, rhsFn);
  const homTy = piG(name, dom, (x) => eqG(cod(x), appG(lhsFn, x), appG(rhsFn, x)));
  const toFn = lamG('p', eqPiTy, (p) =>
    lamG(name, dom, (x) => piHapply(name, dom, cod, lhsFn, rhsFn, p, x)),
  );
  const fromFn = lamG('h', homTy, (h) => piFunext(name, dom, cod, lhsFn, rhsFn, h));
  const leftInv = lamG('p', eqPiTy, (p) =>
    eqJ(
      piTy,
      lhsFn,
      ['g0', 'p0'],
      (g0, p0) =>
        eqG(
          eqG(piTy, lhsFn, g0),
          piFunext(
            name,
            dom,
            cod,
            lhsFn,
            g0,
            lamG(name, dom, (x) => piHapply(name, dom, cod, lhsFn, g0, p0, x)),
          ),
          p0,
        ),
      refl(eqG(piTy, lhsFn, lhsFn), refl(piTy, lhsFn)),
      rhsFn,
      p,
    ),
  );
  const rightInv = lamG('h', homTy, (h) => refl(homTy, h));
  return mkInverseData(eqPiTy, homTy, toFn, fromFn, leftInv, rightInv);
}

/** Dependent products of `IsSetGrpd` families are `IsSetGrpd` (`0` axioms!). */
export function piOfSetIsSet(
  name: string,
  dom: Term,
  cod: (x: Term) => Term,
  hSetCod: (x: Term) => Term,
): Term {
  const piTy = piG(name, dom, cod);
  return lamG('f', piTy, (f) =>
    lamG('g', piTy, (g) => {
      const eqPiTy = eqG(piTy, f, g);
      const homTy = piG(name, dom, (x) => eqG(cod(x), appG(f, x), appG(g, x)));
      const eqv = piFunextEquiv(name, dom, cod, f, g);
      const homIsProp = piOfPropIsProp(
        name,
        dom,
        (x) => eqG(cod(x), appG(f, x), appG(g, x)),
        (x) => eqInSetIsProp(cod(x), hSetCod(x), appG(f, f === g ? x : x), appG(g, x)),
      );
      return isPropFromRetract(
        eqPiTy,
        homTy,
        fstG(eqv),
        fstG(sndG(eqv)),
        fstG(sndG(sndG(eqv))),
        homIsProp,
      );
    }),
  );
}

/** Dependent sums of `IsPropGrpd` families over an `IsPropGrpd` base are `IsPropGrpd`. */
export function sigmaOfPropIsProp(
  name: string,
  A: Term,
  B: (a: Term) => Term,
  hPropA: Term,
  hPropB: (a: Term) => Term,
): Term {
  const sigTy = sigmaG(name, A, B);
  return lamG('s1', sigTy, (s1) =>
    lamG('s2', sigTy, (s2) =>
      sigmaSubtypeEq(name, A, B, hPropB, s1, s2, appG(hPropA, fstG(s1), fstG(s2))),
    ),
  );
}

/** Dependent sums of `IsSetGrpd` families over an `IsSetGrpd` base are `IsSetGrpd` (`0` axioms!). */
export function sigmaOfSetIsSet(
  name: string,
  A: Term,
  B: (a: Term) => Term,
  hSetA: Term,
  hSetB: (a: Term) => Term,
): Term {
  const sigTy = sigmaG(name, A, B);
  return lamG('s1', sigTy, (s1) =>
    lamG('s2', sigTy, (s2) => {
      const a1 = fstG(s1);
      const b1 = sndG(s1);
      const a2 = fstG(s2);
      const b2 = sndG(s2);
      const trB = (aDst: Term, q: Term): Term =>
        eqJ(A, a1, ['a0', '_q'], (a0) => B(a0), b1, aDst, q);
      const eqSigTy = eqG(sigTy, s1, s2);
      const pathDataAt = (sDst: Term): Term =>
        sigmaG('q', eqG(A, a1, fstG(sDst)), (q) => eqG(B(fstG(sDst)), trB(fstG(sDst), q), sndG(sDst)));
      const pathDataTy = pathDataAt(s2);

      const toFn = lamG('p', eqSigTy, (p) =>
        eqJ(
          sigTy,
          s1,
          ['sDst', '_p'],
          (sDst) => pathDataAt(sDst),
          pairG(
            'q',
            eqG(A, a1, a1),
            (q) => eqG(B(a1), trB(a1, q), b1),
            refl(A, a1),
            refl(B(a1), b1),
          ),
          s2,
          p,
        ),
      );

      const fromFn = lamG('qr', pathDataTy, (qr) => {
        const stepQ = eqJ(
          A,
          a1,
          ['aDst', 'q'],
          (aDst, q) =>
            piG('yDst', B(aDst), (yDst) =>
              arrG(
                eqG(B(aDst), trB(aDst, q), yDst),
                eqG(sigTy, s1, pairG(name, A, B, aDst, yDst)),
              ),
            ),
          lamG('yDst', B(a1), (yDst) =>
            lamG('r0', eqG(B(a1), b1, yDst), (r0) =>
              eqAp(B(a1), sigTy, lamG('u', B(a1), (u) => pairG(name, A, B, a1, u)), b1, yDst, r0),
            ),
          ),
          a2,
          fstG(qr),
        );
        return appG(stepQ, b2, sndG(qr));
      });

      const leftInv = lamG('p', eqSigTy, (p) =>
        eqJ(
          sigTy,
          s1,
          ['sDst', 'p0'],
          (sDst, p0) => {
            const pd0 = eqJ(
              sigTy,
              s1,
              ['sD', '_p'],
              (sD) => pathDataAt(sD),
              pairG('q', eqG(A, a1, a1), (q) => eqG(B(a1), trB(a1, q), b1), refl(A, a1), refl(B(a1), b1)),
              sDst,
              p0,
            );
            const rebuilt = appG(
              eqJ(
                A,
                a1,
                ['aDst', 'q'],
                (aDst, q) =>
                  piG('yDst', B(aDst), (yDst) =>
                    arrG(
                      eqG(B(aDst), trB(aDst, q), yDst),
                      eqG(sigTy, s1, pairG(name, A, B, aDst, yDst)),
                    ),
                  ),
                lamG('yDst', B(a1), (yDst) =>
                  lamG('r0', eqG(B(a1), b1, yDst), (r0) =>
                    eqAp(B(a1), sigTy, lamG('u', B(a1), (u) => pairG(name, A, B, a1, u)), b1, yDst, r0),
                  ),
                ),
                fstG(sDst),
                fstG(pd0),
              ),
              sndG(sDst),
              sndG(pd0),
            );
            return eqG(eqG(sigTy, s1, sDst), rebuilt, p0);
          },
          refl(eqG(sigTy, s1, s1), refl(sigTy, s1)),
          s2,
          p,
        ),
      );

      const pdIsProp = sigmaOfPropIsProp(
        'q',
        eqG(A, a1, a2),
        (q) => eqG(B(a2), trB(a2, q), b2),
        eqInSetIsProp(A, hSetA, a1, a2),
        (q) => eqInSetIsProp(B(a2), hSetB(a2), trB(a2, q), b2),
      );

      return isPropFromRetract(eqSigTy, pathDataTy, toFn, fromFn, leftInv, pdIsProp);
    }),
  );
}

/** Non-dependent binary product of `IsSetGrpd` types is `IsSetGrpd` (`0` axioms!). */
export function prodOfSetIsSet(A: Term, B: Term, hSetA: Term, hSetB: Term): Term {
  return sigmaOfSetIsSet('_', A, () => B, hSetA, () => hSetB);
}

export const isPropIsSetGlobalTy: Term = piG('P', grpdU(0), (P) =>
  arrG(isPropGrpdG(P), isSetGrpdG(P)),
);
export const isPropIsSetGlobalProof: Term = lamG('P', grpdU(0), (P) =>
  lamG('hp', isPropGrpdG(P), (hp) => isPropIsSet(P, hp)),
);

export const piOfSetIsSetGlobalTy: Term = piG('A', grpdU(0), (A) =>
  piG('B', arrG(A, grpdU(0)), (B) =>
    arrG(
      piG('a', A, (a) => isSetGrpdG(appG(B, a))),
      isSetGrpdG(piG('a', A, (a) => appG(B, a))),
    ),
  ),
);
export const piOfSetIsSetGlobalProof: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', arrG(A, grpdU(0)), (B) =>
    lamG(
      'hB',
      piG('a', A, (a) => isSetGrpdG(appG(B, a))),
      (hB) => piOfSetIsSet('a', A, (a) => appG(B, a), (a) => appG(hB, a)),
    ),
  ),
);

export const sigmaOfSetIsSetGlobalTy: Term = piG('A', grpdU(0), (A) =>
  piG('B', arrG(A, grpdU(0)), (B) =>
    arrG(
      isSetGrpdG(A),
      arrG(
        piG('a', A, (a) => isSetGrpdG(appG(B, a))),
        isSetGrpdG(sigmaG('a', A, (a) => appG(B, a))),
      ),
    ),
  ),
);
export const sigmaOfSetIsSetGlobalProof: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', arrG(A, grpdU(0)), (B) =>
    lamG('hA', isSetGrpdG(A), (hA) =>
      lamG(
        'hB',
        piG('a', A, (a) => isSetGrpdG(appG(B, a))),
        (hB) => sigmaOfSetIsSet('a', A, (a) => appG(B, a), hA, (a) => appG(hB, a)),
      ),
    ),
  ),
);

export const prodOfSetIsSetGlobalTy: Term = piG('A', grpdU(0), (A) =>
  piG('B', grpdU(0), (B) =>
    arrG(isSetGrpdG(A), arrG(isSetGrpdG(B), isSetGrpdG(prodG(A, B)))),
  ),
);

export const prodOfSetIsSetGlobalProof: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', grpdU(0), (B) =>
    lamG('hA', isSetGrpdG(A), (hA) =>
      lamG('hB', isSetGrpdG(B), (hB) =>
        appG(
          globalRef('Sheaf.__sigmaOfSetIsSet'),
          A,
          lamG('_a', A, () => B),
          hA,
          lamG('_a', A, () => hB),
        ),
      ),
    ),
  ),
);

function sharedProdOfSetIsSet(A: Term, B: Term, hSetA: Term, hSetB: Term): Term {
  return appG(globalRef('Sheaf.__prodOfSetIsSet'), A, B, hSetA, hSetB);
}

function letSheaf(name: string, ty: Term, val: Term, body: (x: Term) => Term): Term {
  return appG(lamG(name, ty, body), val);
}

/** Construct a path `(a1, b1) =_{A × B} (a2, b2)` from `pa : a1 = a2` and `pb : b1 = b2`. */
export function prodPairEq(
  A: Term,
  B: Term,
  a1: Term,
  a2: Term,
  b1: Term,
  b2: Term,
  pa: Term,
  pb: Term,
): Term {
  const prodAB = prodG(A, B);
  const step1 = eqAp(A, prodAB, lamG('a', A, (a) => pairNonDepG(A, B, a, b1)), a1, a2, pa);
  const step2 = eqAp(B, prodAB, lamG('b', B, (b) => pairNonDepG(A, B, a2, b)), b1, b2, pb);
  return eqTrans(
    prodAB,
    pairNonDepG(A, B, a1, b1),
    pairNonDepG(A, B, a2, b1),
    pairNonDepG(A, B, a2, b2),
    step2,
    step1,
  );
}

/**
 * **Idempotence of Grothendieck Sheafification (`sheafifyIdempotentEquivProof`, `0` axioms!)**:
 * For EVERY site `(K, cov)`, presheaf `P`, and object `U : Obj K`:
 *   `TypeEquiv((a_J (a_J P))[U], (a_J P)[U])`!
 */
export const sheafifyIdempotentEquivTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('P', pshTypeG(K), (P) =>
      piG('U', objGrpd(K), (U) =>
        inverseDataG(
          pshSec(K, sheafifyFun(K, cov, sheafifyFun(K, cov, P)), U),
          pshSec(K, sheafifyFun(K, cov, P), U),
        ),
      ),
    ),
  );
});

export const sheafifyIdempotentEquivProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('P', pshTypeG(K), (P) => {
      const aP = sheafifyFun(K, cov, P);
      const aaP = sheafifyFun(K, cov, aP);
      const isSetAP = lamG('X', ObjK, (X) => sheafIsSet(K, cov, P, X));
      const isSheafAP = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, P);
      const idAPHom = pairG(
        'map',
        piG('X', ObjK, (X) => arrG(pshSec(K, aP, X), pshSec(K, aP, X))),
        (mp) => pshHomLawInlineG(K, aP, aP, mp),
        lamG('X', ObjK, (X) => lamG('s', pshSec(K, aP, X), (s) => s)),
        lamG('X', ObjK, (X) =>
          lamG('Y', ObjK, (Y) =>
            lamG('f', objGrpd(homCat(K, Y, X)), (f) =>
              lamG('s', pshSec(K, aP, X), (s) => refl(pshSec(K, aP, Y), pshRestr(K, aP, X, Y, f, s))),
            ),
          ),
        ),
      );
      const counitHom = fstG(sheafRec(K, cov, aP, aP, isSetAP, isSheafAP, idAPHom));
      const unitAPHom = sheafUnitHom(K, cov, aP);
      const etaAfterCounit = pshHomComp(K, aaP, aP, aaP, unitAPHom, counitHom);
      const idAAPHom = pairG(
        'map',
        piG('X', ObjK, (X) => arrG(pshSec(K, aaP, X), pshSec(K, aaP, X))),
        (mp) => pshHomLawInlineG(K, aaP, aaP, mp),
        lamG('X', ObjK, (X) => lamG('w', pshSec(K, aaP, X), (w) => w)),
        lamG('X', ObjK, (X) =>
          lamG('Y', ObjK, (Y) =>
            lamG('f', objGrpd(homCat(K, Y, X)), (f) =>
              lamG('w', pshSec(K, aaP, X), (w) =>
                refl(pshSec(K, aaP, Y), pshRestr(K, aaP, X, Y, f, w)),
              ),
            ),
          ),
        ),
      );
      const isSetAAP = lamG('X', ObjK, (X) => sheafIsSet(K, cov, aP, X));
      const isSheafAAP = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, aP);
      const recAAP = sheafRec(K, cov, aP, aaP, isSetAAP, isSheafAAP, unitAPHom);
      const uniqAAP = sndG(recAAP);
      const reflOnRet = lamG('X', ObjK, (X) =>
        lamG('s', pshSec(K, aP, X), (s) => refl(pshSec(K, aaP, X), sheafRet(K, cov, aP, X, s))),
      );
      const etaEqExt = appG(uniqAAP, etaAfterCounit, reflOnRet);
      const idEqExt = appG(uniqAAP, idAAPHom, reflOnRet);

      return lamG('U', ObjK, (U) => {
        const secAA = pshSec(K, aaP, U);
        const secA = pshSec(K, aP, U);
        return mkInverseData(
          secAA,
          secA,
          lamG('w', secAA, (w) => appG(fstG(counitHom), U, w)),
          lamG('s', secA, (s) => sheafRet(K, cov, aP, U, s)),
          lamG('w', secAA, (w) =>
            eqTrans(
              secAA,
              sheafRet(K, cov, aP, U, appG(fstG(counitHom), U, w)),
              appG(fstG(fstG(recAAP)), U, w),
              w,
              eqSym(secAA, w, appG(fstG(fstG(recAAP)), U, w), appG(idEqExt, U, w)),
              appG(etaEqExt, U, w),
            ),
          ),
          lamG('s', secA, (s) => refl(secA, s)),
        );
      });
    }),
  );
});

/** Local section uniqueness for any `hSet`-valued `J`-sheaf `Y` on a covering sieve `R`. */
function isSheafUniqueByMatch(
  K: CatTerm,
  cov: Term,
  Y: Term,
  isSetY: Term,
  isSheafY: Term,
  U: Term,
  R: Term,
  c: Term,
  y1: Term,
  y2: Term,
  pwAgree: (V: Term, f: Term, r: Term) => Term,
): Term {
  const ObjK = objGrpd(K);
  const secU = pshSec(K, Y, U);
  const matchTy = pshMatchG(K, Y, U, R);
  const famTy = piG('V', ObjK, (V) =>
    piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, Y, V))),
  );
  const rho1 = pshToMatch(K, Y, U, R, y1);
  const rho2 = pshToMatch(K, Y, U, R, y2);
  const eqFst = piFunext(
    'V',
    ObjK,
    (V) => piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, Y, V))),
    fstG(rho1),
    fstG(rho2),
    lamG('V', ObjK, (V) =>
      piFunext(
        'f',
        objGrpd(homCat(K, V, U)),
        (f) => arrG(sieveR0(R, V, f), pshSec(K, Y, V)),
        appG(fstG(rho1), V),
        appG(fstG(rho2), V),
        lamG('f', objGrpd(homCat(K, V, U)), (f) =>
          piFunext(
            'r',
            sieveR0(R, V, f),
            () => pshSec(K, Y, V),
            appG(fstG(rho1), V, f),
            appG(fstG(rho2), V, f),
            lamG('r', sieveR0(R, V, f), (r) => pwAgree(V, f, r)),
          ),
        ),
      ),
    ),
  );
  const eqMatch = sigmaSubtypeEq(
    'm0',
    famTy,
    (m0v) => pshMatchLawInlineG(K, Y, U, R, m0v),
    (m0v) => appG(globalRef('Sheaf.__matchLawIsProp'), catAsTerm(K), Y, isSetY, U, R, m0v),
    rho1,
    rho2,
    eqFst,
  );
  const eqv = appG(isSheafY, U, R, c);
  const amalg = fstG(eqv);
  const leftInv = fstG(sndG(eqv));
  return eqTrans(
    secU,
    y1,
    appG(amalg, rho1),
    y2,
    eqTrans(
      secU,
      appG(amalg, rho1),
      appG(amalg, rho2),
      y2,
      appG(leftInv, y2),
      eqAp(matchTy, secU, amalg, rho1, rho2, eqMatch),
    ),
    eqSym(secU, appG(amalg, rho1), y1, appG(leftInv, y1)),
  );
}

/**
 * **Binary Product of `J`-Sheaves Is a `J`-Sheaf (`pshProdIsSheafProof`, `0` axioms!)**.
 */
export const pshProdIsSheafTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('F', pshTypeG(K), (F) =>
      piG('G', pshTypeG(K), (G) =>
        piG('_isSetF', isSetPshG(K, F), () =>
          piG('_isSheafF', isSheafG(K, cov, F), () =>
            piG('_isSetG', isSetPshG(K, G), () =>
              piG('_isSheafG', isSheafG(K, cov, G), () => isSheafG(K, cov, pshProd(K, F, G))),
            ),
          ),
        ),
      ),
    ),
  );
});

export const pshProdIsSheafProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('F', pshTypeG(K), (F) =>
      lamG('G', pshTypeG(K), (G) =>
        lamG('isSetF', isSetPshG(K, F), (isSetF) =>
          lamG('isSheafF', isSheafG(K, cov, F), (isSheafF) =>
            lamG('isSetG', isSetPshG(K, G), (isSetG) =>
              lamG('isSheafG', isSheafG(K, cov, G), (isSheafG) => {
                const FG = pshProd(K, F, G);
                const isSetFG = lamG('X', ObjK, (X) =>
                  sharedProdOfSetIsSet(
                    pshSec(K, F, X),
                    pshSec(K, G, X),
                    appG(isSetF, X),
                    appG(isSetG, X),
                  ),
                );
                return lamG('U', ObjK, (U) =>
                  lamG('R', sieveG(K, U), (R) =>
                    lamG('c', covIsCov(cov, U, R), (c) => {
                      const secU = pshSec(K, FG, U);
                      const matchFG = pshMatchG(K, FG, U, R);
                      const rhoFn = lamG('pq', secU, (pq) => pshToMatch(K, FG, U, R, pq));
                      const eqvF = appG(isSheafF, U, R, c);
                      const eqvG = appG(isSheafG, U, R, c);
                      const famFTy = piG('V', ObjK, (V) =>
                        piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, F, V))),
                      );
                      const famGTy = piG('V', ObjK, (V) =>
                        piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, G, V))),
                      );
                      const famFGTy = piG('V', ObjK, (V) =>
                        piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, FG, V))),
                      );
                      const projMatchF = (m: Term): Term =>
                        pairG(
                          'm0',
                          famFTy,
                          (m0) => pshMatchLawInlineG(K, F, U, R, m0),
                          lamG('V', ObjK, (V) =>
                            lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                              lamG('r', sieveR0(R, V, f), (r) => fstG(appG(fstG(m), V, f, r))),
                            ),
                          ),
                          lamG('V', ObjK, (V) =>
                            lamG('W', ObjK, (W) =>
                              lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                                lamG('g', objGrpd(homCat(K, W, V)), (g) =>
                                  lamG('r', sieveR0(R, V, f), (r) =>
                                    eqAp(
                                      pshSec(K, FG, W),
                                      pshSec(K, F, W),
                                      lamG('p', pshSec(K, FG, W), (p) => fstG(p)),
                                      pshRestr(K, FG, V, W, g, appG(fstG(m), V, f, r)),
                                      appG(fstG(m), W, compCell(K, W, V, U, f, g), sieveClosed(R, V, W, f, g, r)),
                                      appG(sndG(m), V, W, f, g, r),
                                    ),
                                  ),
                                ),
                              ),
                            ),
                          ),
                        );
                      const projMatchG = (m: Term): Term =>
                        pairG(
                          'm0',
                          famGTy,
                          (m0) => pshMatchLawInlineG(K, G, U, R, m0),
                          lamG('V', ObjK, (V) =>
                            lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                              lamG('r', sieveR0(R, V, f), (r) => sndG(appG(fstG(m), V, f, r))),
                            ),
                          ),
                          lamG('V', ObjK, (V) =>
                            lamG('W', ObjK, (W) =>
                              lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                                lamG('g', objGrpd(homCat(K, W, V)), (g) =>
                                  lamG('r', sieveR0(R, V, f), (r) =>
                                    eqAp(
                                      pshSec(K, FG, W),
                                      pshSec(K, G, W),
                                      lamG('p', pshSec(K, FG, W), (p) => sndG(p)),
                                      pshRestr(K, FG, V, W, g, appG(fstG(m), V, f, r)),
                                      appG(fstG(m), W, compCell(K, W, V, U, f, g), sieveClosed(R, V, W, f, g, r)),
                                      appG(sndG(m), V, W, f, g, r),
                                    ),
                                  ),
                                ),
                              ),
                            ),
                          ),
                        );

                      const amalgFn = lamG('m', matchFG, (m) =>
                        pairNonDepG(
                          pshSec(K, F, U),
                          pshSec(K, G, U),
                          appG(fstG(eqvF), projMatchF(m)),
                          appG(fstG(eqvG), projMatchG(m)),
                        ),
                      );
                      const leftLawTy = (h: Term): Term =>
                        piG('pq', secU, (pq) => eqG(secU, appG(h, appG(rhoFn, pq)), pq));
                      const rightLawTy = (h: Term): Term =>
                        piG('m', matchFG, (m) => eqG(matchFG, appG(rhoFn, appG(h, m)), m));

                      const leftInv = lamG('pq', secU, (pq) => {
                        const mRho = appG(rhoFn, pq);
                        const eqMF = sigmaSubtypeEq(
                          'm0',
                          famFTy,
                          (m0) => pshMatchLawInlineG(K, F, U, R, m0),
                          (m0) => appG(globalRef('Sheaf.__matchLawIsProp'), catAsTerm(K), F, isSetF, U, R, m0),
                          projMatchF(mRho),
                          pshToMatch(K, F, U, R, fstG(pq)),
                          refl(famFTy, fstG(pshToMatch(K, F, U, R, fstG(pq)))),
                        );
                        const eqMG = sigmaSubtypeEq(
                          'm0',
                          famGTy,
                          (m0) => pshMatchLawInlineG(K, G, U, R, m0),
                          (m0) => appG(globalRef('Sheaf.__matchLawIsProp'), catAsTerm(K), G, isSetG, U, R, m0),
                          projMatchG(mRho),
                          pshToMatch(K, G, U, R, sndG(pq)),
                          refl(famGTy, fstG(pshToMatch(K, G, U, R, sndG(pq)))),
                        );
                        const pF = eqTrans(
                          pshSec(K, F, U),
                          appG(fstG(eqvF), projMatchF(mRho)),
                          appG(fstG(eqvF), pshToMatch(K, F, U, R, fstG(pq))),
                          fstG(pq),
                          appG(fstG(sndG(eqvF)), fstG(pq)),
                          eqAp(pshMatchG(K, F, U, R), pshSec(K, F, U), fstG(eqvF), projMatchF(mRho), pshToMatch(K, F, U, R, fstG(pq)), eqMF),
                        );
                        const pG = eqTrans(
                          pshSec(K, G, U),
                          appG(fstG(eqvG), projMatchG(mRho)),
                          appG(fstG(eqvG), pshToMatch(K, G, U, R, sndG(pq))),
                          sndG(pq),
                          appG(fstG(sndG(eqvG)), sndG(pq)),
                          eqAp(pshMatchG(K, G, U, R), pshSec(K, G, U), fstG(eqvG), projMatchG(mRho), pshToMatch(K, G, U, R, sndG(pq)), eqMG),
                        );
                        return prodPairEq(
                          pshSec(K, F, U),
                          pshSec(K, G, U),
                          appG(fstG(eqvF), projMatchF(mRho)),
                          fstG(pq),
                          appG(fstG(eqvG), projMatchG(mRho)),
                          sndG(pq),
                          pF,
                          pG,
                        );
                      });

                      const rightInv = lamG('m', matchFG, (m) => {
                        const mF = projMatchF(m);
                        const mG = projMatchG(m);
                        const sF = appG(fstG(eqvF), mF);
                        const sG = appG(fstG(eqvG), mG);
                        const rF = appG(sndG(sndG(eqvF)), mF);
                        const rG = appG(sndG(sndG(eqvG)), mG);
                        const rhoAmalg = appG(rhoFn, appG(amalgFn, m));
                        const eqFst = piFunext(
                          'V',
                          ObjK,
                          (V) => piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, FG, V))),
                          fstG(rhoAmalg),
                          fstG(m),
                          lamG('V', ObjK, (V) =>
                            piFunext(
                              'f',
                              objGrpd(homCat(K, V, U)),
                              (f) => arrG(sieveR0(R, V, f), pshSec(K, FG, V)),
                              appG(fstG(rhoAmalg), V),
                              appG(fstG(m), V),
                              lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                                piFunext(
                                  'r',
                                  sieveR0(R, V, f),
                                  () => pshSec(K, FG, V),
                                  appG(fstG(rhoAmalg), V, f),
                                  appG(fstG(m), V, f),
                                  lamG('r', sieveR0(R, V, f), (r) => {
                                    const eqAtF = eqAp(
                                      pshMatchG(K, F, U, R),
                                      pshSec(K, F, V),
                                      lamG('mf', pshMatchG(K, F, U, R), (mf) => appG(fstG(mf), V, f, r)),
                                      pshToMatch(K, F, U, R, sF),
                                      mF,
                                      rF,
                                    );
                                    const eqAtG = eqAp(
                                      pshMatchG(K, G, U, R),
                                      pshSec(K, G, V),
                                      lamG('mg', pshMatchG(K, G, U, R), (mg) => appG(fstG(mg), V, f, r)),
                                      pshToMatch(K, G, U, R, sG),
                                      mG,
                                      rG,
                                    );
                                    return prodPairEq(
                                      pshSec(K, F, V),
                                      pshSec(K, G, V),
                                      pshRestr(K, F, U, V, f, sF),
                                      fstG(appG(fstG(m), V, f, r)),
                                      pshRestr(K, G, U, V, f, sG),
                                      sndG(appG(fstG(m), V, f, r)),
                                      eqAtF,
                                      eqAtG,
                                    );
                                  }),
                                ),
                              ),
                            ),
                          ),
                        );
                        return sigmaSubtypeEq(
                          'm0',
                          famFGTy,
                          (m0) => pshMatchLawInlineG(K, FG, U, R, m0),
                          (m0) => appG(globalRef('Sheaf.__matchLawIsProp'), catAsTerm(K), FG, isSetFG, U, R, m0),
                          rhoAmalg,
                          m,
                          eqFst,
                        );
                      });

                      return pairG(
                        'inv',
                        arrG(matchFG, secU),
                        (h) => prodG(leftLawTy(h), rightLawTy(h)),
                        amalgFn,
                        pairNonDepG(leftLawTy(amalgFn), rightLawTy(amalgFn), leftInv, rightInv),
                      );
                    }),
                  ),
                );
              }),
            ),
          ),
        ),
      ),
    ),
  );
});

function pshExpFamTy(K: CatTerm, X: Term, Y: Term, U: Term): Term {
  const ObjK = objGrpd(K);
  return piG('V', ObjK, (V) =>
    piG('f', objGrpd(homCat(K, V, U)), () => arrG(pshSec(K, X, V), pshSec(K, Y, V))),
  );
}

function pshExpLawInlineG(K: CatTerm, X: Term, Y: Term, U: Term, m0: Term): Term {
  const ObjK = objGrpd(K);
  return piG('V', ObjK, (V) =>
    piG('W', ObjK, (W) =>
      piG('f', objGrpd(homCat(K, V, U)), (f) =>
        piG('g', objGrpd(homCat(K, W, V)), (g) =>
          piG('x', pshSec(K, X, V), (x) =>
            eqG(
              pshSec(K, Y, W),
              pshRestr(K, Y, V, W, g, appG(m0, V, f, x)),
              appG(m0, W, compCell(K, W, V, U, f, g), pshRestr(K, X, V, W, g, x)),
            ),
          ),
        ),
      ),
    ),
  );
}

function pshExpLawIsPropInline(K: CatTerm, X: Term, Y: Term, isSetY: Term, U: Term, m0: Term): Term {
  const ObjK = objGrpd(K);
  const eqAt = (V: Term, W: Term, f: Term, g: Term, x: Term): Term =>
    eqG(
      pshSec(K, Y, W),
      pshRestr(K, Y, V, W, g, appG(m0, V, f, x)),
      appG(m0, W, compCell(K, W, V, U, f, g), pshRestr(K, X, V, W, g, x)),
    );
  return piOfPropIsProp(
    'V',
    ObjK,
    (V) =>
      piG('W', ObjK, (W) =>
        piG('f', objGrpd(homCat(K, V, U)), (f) =>
          piG('g', objGrpd(homCat(K, W, V)), (g) =>
            piG('x', pshSec(K, X, V), (x) => eqAt(V, W, f, g, x)),
          ),
        ),
      ),
    (V) =>
      piOfPropIsProp(
        'W',
        ObjK,
        (W) =>
          piG('f', objGrpd(homCat(K, V, U)), (f) =>
            piG('g', objGrpd(homCat(K, W, V)), (g) =>
              piG('x', pshSec(K, X, V), (x) => eqAt(V, W, f, g, x)),
            ),
          ),
        (W) =>
          piOfPropIsProp(
            'f',
            objGrpd(homCat(K, V, U)),
            (f) =>
              piG('g', objGrpd(homCat(K, W, V)), (g) =>
                piG('x', pshSec(K, X, V), (x) => eqAt(V, W, f, g, x)),
              ),
            (f) =>
              piOfPropIsProp(
                'g',
                objGrpd(homCat(K, W, V)),
                (g) => piG('x', pshSec(K, X, V), (x) => eqAt(V, W, f, g, x)),
                (g) =>
                  piOfPropIsProp(
                    'x',
                    pshSec(K, X, V),
                    (x) => eqAt(V, W, f, g, x),
                    (x) =>
                      eqInSetIsProp(
                        pshSec(K, Y, W),
                        appG(isSetY, W),
                        pshRestr(K, Y, V, W, g, appG(m0, V, f, x)),
                        appG(m0, W, compCell(K, W, V, U, f, g), pshRestr(K, X, V, W, g, x)),
                      ),
                  ),
              ),
          ),
      ),
  );
}

const pshExpLawIsPropGlobalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return piG('X', pshTypeG(K), (X) =>
    piG('Y', pshTypeG(K), (Y) =>
      piG('_isSetY', isSetPshG(K, Y), () =>
        piG('U', ObjK, (U) =>
          piG('m0', pshExpFamTy(K, X, Y, U), (m0) => isPropGrpdG(pshExpLawInlineG(K, X, Y, U, m0))),
        ),
      ),
    ),
  );
});

const pshExpLawIsPropGlobalProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('X', pshTypeG(K), (X) =>
    lamG('Y', pshTypeG(K), (Y) =>
      lamG('isSetY', isSetPshG(K, Y), (isSetY) =>
        lamG('U', ObjK, (U) =>
          lamG('m0', pshExpFamTy(K, X, Y, U), (m0) => pshExpLawIsPropInline(K, X, Y, isSetY, U, m0)),
        ),
      ),
    ),
  );
});

function pshExpLawIsProp(K: CatTerm, X: Term, Y: Term, isSetY: Term, U: Term, m0: Term): Term {
  return appG(globalRef('Sheaf.__pshExpLawIsProp'), catAsTerm(K), X, Y, isSetY, U, m0);
}

const pshExpIsSetGlobalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('X', pshTypeG(K), (X) =>
    piG('Y', pshTypeG(K), (Y) => arrG(isSetPshG(K, Y), isSetPshG(K, pshExp(K, X, Y)))),
  );
});

const pshExpIsSetGlobalProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('X', pshTypeG(K), (X) =>
    lamG('Y', pshTypeG(K), (Y) =>
      lamG('isSetY', isSetPshG(K, Y), (isSetY) =>
        lamG('U', ObjK, (U) => {
          const famTy = pshExpFamTy(K, X, Y, U);
          const piSetRef = globalRef('Sheaf.__piOfSetIsSet');
          const sigSetRef = globalRef('Sheaf.__sigmaOfSetIsSet');
          const propIsSetRef = globalRef('Sheaf.__isPropIsSet');
          const famIsSet = appG(
            piSetRef,
            ObjK,
            lamG('V', ObjK, (V) =>
              piG('f', objGrpd(homCat(K, V, U)), () => arrG(pshSec(K, X, V), pshSec(K, Y, V))),
            ),
            lamG('V', ObjK, (V) =>
              appG(
                piSetRef,
                objGrpd(homCat(K, V, U)),
                lamG('_f', objGrpd(homCat(K, V, U)), () => arrG(pshSec(K, X, V), pshSec(K, Y, V))),
                lamG('_f', objGrpd(homCat(K, V, U)), () =>
                  appG(
                    piSetRef,
                    pshSec(K, X, V),
                    lamG('_x', pshSec(K, X, V), () => pshSec(K, Y, V)),
                    lamG('_x', pshSec(K, X, V), () => appG(isSetY, V)),
                  ),
                ),
              ),
            ),
          );
          return appG(
            sigSetRef,
            famTy,
            lamG('m0', famTy, (m0) => pshExpLawInlineG(K, X, Y, U, m0)),
            famIsSet,
            lamG('m0', famTy, (m0) =>
              appG(
                propIsSetRef,
                pshExpLawInlineG(K, X, Y, U, m0),
                pshExpLawIsProp(K, X, Y, isSetY, U, m0),
              ),
            ),
          );
        }),
      ),
    ),
  );
});

function pshExpIsSetFn(K: CatTerm, X: Term, Y: Term, isSetY: Term): Term {
  return appG(globalRef('Sheaf.__pshExpIsSet'), catAsTerm(K), X, Y, isSetY);
}

function buildMYFamInline(
  K: CatTerm,
  X: Term,
  Y: Term,
  U: Term,
  R: Term,
  m: Term,
  V: Term,
  f: Term,
  x: Term,
): Term {
  const ObjK = objGrpd(K);
  return lamG('W', ObjK, (W) =>
    lamG('g', objGrpd(homCat(K, W, V)), (g) =>
      lamG('r', sieveR0(R, W, compCell(K, W, V, U, f, g)), (r) =>
        appG(
          fstG(appG(fstG(m), W, compCell(K, W, V, U, f, g), r)),
          W,
          idCell(K, W),
          pshRestr(K, X, V, W, g, x),
        ),
      ),
    ),
  );
}

const pshExpBuildMYLawTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return piG('X', pshTypeG(K), (X) =>
    piG('Y', pshTypeG(K), (Y) =>
      piG('U', ObjK, (U) =>
        piG('R', sieveG(K, U), (R) =>
          piG('m', pshMatchG(K, pshExp(K, X, Y), U, R), (m) =>
            piG('V', ObjK, (V) =>
              piG('f', objGrpd(homCat(K, V, U)), (f) =>
                piG('x', pshSec(K, X, V), (x) =>
                  pshMatchLawInlineG(
                    K,
                    Y,
                    V,
                    pullbackSieve(K, U, V, f, R),
                    buildMYFamInline(K, X, Y, U, R, m, V, f, x),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

const pshExpBuildMYLawProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('X', pshTypeG(K), (X) =>
    lamG('Y', pshTypeG(K), (Y) => {
      const YX = pshExp(K, X, Y);
      return lamG('U', ObjK, (U) =>
        lamG('R', sieveG(K, U), (R) =>
          lamG('m', pshMatchG(K, YX, U, R), (m) =>
            lamG('V', ObjK, (V) =>
              lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                lamG('x', pshSec(K, X, V), (x) =>
                  lamG('W', ObjK, (W) =>
                    lamG('Z', ObjK, (Z) =>
                      lamG('g', objGrpd(homCat(K, W, V)), (g) =>
                        lamG('k', objGrpd(homCat(K, Z, W)), (k) =>
                          lamG('r', sieveR0(R, W, compCell(K, W, V, U, f, g)), (r) => {
                            const fg = compCell(K, W, V, U, f, g);
                            const fgk = compCell(K, Z, W, U, fg, k);
                            const rClosed = sieveClosed(R, W, Z, fg, k, r);
                            const alphaW = appG(fstG(m), W, fg, r);
                            const xg = pshRestr(K, X, V, W, g, x);
                            const xgk = pshRestr(K, X, W, Z, k, xg);
                            const step1 = appG(sndG(alphaW), W, Z, idCell(K, W), k, xg);
                            const step2 = eqAp(
                              pshSec(K, YX, Z),
                              pshSec(K, Y, Z),
                              lamG('beta', pshSec(K, YX, Z), (beta) =>
                                appG(fstG(beta), Z, idCell(K, Z), xgk),
                              ),
                              pshRestr(K, YX, W, Z, k, alphaW),
                              appG(fstG(m), Z, fgk, rClosed),
                              appG(sndG(m), W, Z, fg, k, r),
                            );
                            return eqTrans(
                              pshSec(K, Y, Z),
                              pshRestr(K, Y, W, Z, k, appG(fstG(alphaW), W, idCell(K, W), xg)),
                              appG(fstG(alphaW), Z, k, xgk),
                              appG(fstG(appG(fstG(m), Z, fgk, rClosed)), Z, idCell(K, Z), xgk),
                              step2,
                              step1,
                            );
                          }),
                        ),
                      ),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      );
    }),
  );
});

function buildMYShared(
  K: CatTerm,
  X: Term,
  Y: Term,
  U: Term,
  R: Term,
  m: Term,
  V: Term,
  f: Term,
  x: Term,
): Term {
  const ObjK = objGrpd(K);
  const pbR = pullbackSieve(K, U, V, f, R);
  const famYTy = piG('W', ObjK, (W) =>
    piG('g', objGrpd(homCat(K, W, V)), (g) => arrG(sieveR0(pbR, W, g), pshSec(K, Y, W))),
  );
  return pairG(
    'my0',
    famYTy,
    (my0) => pshMatchLawInlineG(K, Y, V, pbR, my0),
    buildMYFamInline(K, X, Y, U, R, m, V, f, x),
    appG(globalRef('Sheaf.__pshExpBuildMYLaw'), catAsTerm(K), X, Y, U, R, m, V, f, x),
  );
}

function amalg0FamInline(
  K: CatTerm,
  cov: Term,
  X: Term,
  Y: Term,
  isSheafY: Term,
  U: Term,
  R: Term,
  c: Term,
  m: Term,
): Term {
  const ObjK = objGrpd(K);
  return lamG('V', ObjK, (V) =>
    lamG('f', objGrpd(homCat(K, V, U)), (f) =>
      lamG('x', pshSec(K, X, V), (x) => {
        const pbR = pullbackSieve(K, U, V, f, R);
        const pbCov = covPullback(cov, U, V, f, R, c);
        return appG(
          fstG(appG(isSheafY, V, pbR, pbCov)),
          buildMYShared(K, X, Y, U, R, m, V, f, x),
        );
      }),
    ),
  );
}

const pshExpAmalgLawTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('X', pshTypeG(K), (X) =>
      piG('Y', pshTypeG(K), (Y) =>
        piG('isSetY', isSetPshG(K, Y), () =>
          piG('isSheafY', isSheafG(K, cov, Y), (isSheafY) =>
            piG('U', ObjK, (U) =>
              piG('R', sieveG(K, U), (R) =>
                piG('c', covIsCov(cov, U, R), (c) =>
                  piG('m', pshMatchG(K, pshExp(K, X, Y), U, R), (m) =>
                    pshExpLawInlineG(
                      K,
                      X,
                      Y,
                      U,
                      amalg0FamInline(K, cov, X, Y, isSheafY, U, R, c, m),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

const pshExpAmalgLawProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('X', pshTypeG(K), (X) =>
      lamG('Y', pshTypeG(K), (Y) =>
        lamG('isSetY', isSetPshG(K, Y), (isSetY) =>
          lamG('isSheafY', isSheafG(K, cov, Y), (isSheafY) =>
            lamG('U', ObjK, (U) =>
              lamG('R', sieveG(K, U), (R) =>
                lamG('c', covIsCov(cov, U, R), (c) =>
                  lamG('m', pshMatchG(K, pshExp(K, X, Y), U, R), (m) =>
                    lamG('V', ObjK, (V) =>
                      lamG('W', ObjK, (W) =>
                        lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                          lamG('g', objGrpd(homCat(K, W, V)), (g) =>
                            lamG('x', pshSec(K, X, V), (x) => {
                              const fg = compCell(K, W, V, U, f, g);
                              const xg = pshRestr(K, X, V, W, g, x);
                              const pbRV = pullbackSieve(K, U, V, f, R);
                              const pbCovV = covPullback(cov, U, V, f, R, c);
                              const pbRW = pullbackSieve(K, U, W, fg, R);
                              const pbCovW = covPullback(cov, U, W, fg, R, c);
                              const myV = buildMYShared(K, X, Y, U, R, m, V, f, x);
                              const myW = buildMYShared(K, X, Y, U, R, m, W, fg, xg);
                              const yV = appG(fstG(appG(isSheafY, V, pbRV, pbCovV)), myV);
                              const yW = appG(fstG(appG(isSheafY, W, pbRW, pbCovW)), myW);
                              const rightV = appG(sndG(sndG(appG(isSheafY, V, pbRV, pbCovV))), myV);
                              const rightW = appG(sndG(sndG(appG(isSheafY, W, pbRW, pbCovW))), myW);
                              return isSheafUniqueByMatch(
                                K,
                                cov,
                                Y,
                                isSetY,
                                isSheafY,
                                W,
                                pbRW,
                                pbCovW,
                                pshRestr(K, Y, V, W, g, yV),
                                yW,
                                (Z, k, r) => {
                                  const gk = compCell(K, Z, W, V, g, k);
                                  const eqV = eqAp(
                                    pshMatchG(K, Y, V, pbRV),
                                    pshSec(K, Y, Z),
                                    lamG('mv', pshMatchG(K, Y, V, pbRV), (mv) =>
                                      appG(fstG(mv), Z, gk, r),
                                    ),
                                    pshToMatch(K, Y, V, pbRV, yV),
                                    myV,
                                    rightV,
                                  );
                                  const eqW = eqAp(
                                    pshMatchG(K, Y, W, pbRW),
                                    pshSec(K, Y, Z),
                                    lamG('mw', pshMatchG(K, Y, W, pbRW), (mw) =>
                                      appG(fstG(mw), Z, k, r),
                                    ),
                                    pshToMatch(K, Y, W, pbRW, yW),
                                    myW,
                                    rightW,
                                  );
                                  const midVal = appG(fstG(myW), Z, k, r);
                                  return eqTrans(
                                    pshSec(K, Y, Z),
                                    pshRestr(K, Y, W, Z, k, pshRestr(K, Y, V, W, g, yV)),
                                    midVal,
                                    pshRestr(K, Y, W, Z, k, yW),
                                    eqSym(pshSec(K, Y, Z), pshRestr(K, Y, W, Z, k, yW), midVal, eqW),
                                    eqV,
                                  );
                                },
                              );
                            }),
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

/**
 * **Exponential `Y^X` of a `J`-Sheaf `Y` by ANY Presheaf `X` Is a `J`-Sheaf (`pshExpIsSheafProof`, `0` axioms!)**.
 */
export const pshExpIsSheafTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('X', pshTypeG(K), (X) =>
      piG('Y', pshTypeG(K), (Y) =>
        piG('_isSetY', isSetPshG(K, Y), () =>
          piG('_isSheafY', isSheafG(K, cov, Y), () => isSheafG(K, cov, pshExp(K, X, Y))),
        ),
      ),
    ),
  );
});

export const pshExpIsSheafProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('X', pshTypeG(K), (X) =>
      lamG('Y', pshTypeG(K), (Y) =>
        lamG('isSetY', isSetPshG(K, Y), (isSetY) =>
          lamG('isSheafY', isSheafG(K, cov, Y), (isSheafY) => {
            const YX = pshExp(K, X, Y);
            const isSetYX = pshExpIsSetFn(K, X, Y, isSetY);
            return lamG('U', ObjK, (U) =>
              lamG('R', sieveG(K, U), (R) =>
                lamG('c', covIsCov(cov, U, R), (c) => {
                  const secU = pshSec(K, YX, U);
                  const matchYX = pshMatchG(K, YX, U, R);
                  const rhoFn = lamG('alpha', secU, (alpha) => pshToMatch(K, YX, U, R, alpha));
                  const famMatchYXTy = piG('V', ObjK, (V) =>
                    piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, YX, V))),
                  );

                  const buildMY = (m: Term, V: Term, f: Term, x: Term): Term =>
                    buildMYShared(K, X, Y, U, R, m, V, f, x);

                  const amalg0At = (m: Term, V: Term, f: Term, x: Term): Term => {
                    const pbR = pullbackSieve(K, U, V, f, R);
                    const pbCov = covPullback(cov, U, V, f, R, c);
                    return appG(fstG(appG(isSheafY, V, pbR, pbCov)), buildMY(m, V, f, x));
                  };

                  const amalgFn = lamG('m', matchYX, (m) =>
                    pairG(
                      'm0',
                      pshExpFamTy(K, X, Y, U),
                      (m0) => pshExpLawInlineG(K, X, Y, U, m0),
                      amalg0FamInline(K, cov, X, Y, isSheafY, U, R, c, m),
                      appG(
                        globalRef('Sheaf.__pshExpAmalgLaw'),
                        catAsTerm(K),
                        cov,
                        X,
                        Y,
                        isSetY,
                        isSheafY,
                        U,
                        R,
                        c,
                        m,
                      ),
                    ),
                  );

                  const leftLawTy = (h: Term): Term =>
                    piG('alpha', secU, (alpha) => eqG(secU, appG(h, appG(rhoFn, alpha)), alpha));
                  const rightLawTy = (h: Term): Term =>
                    piG('m', matchYX, (m) => eqG(matchYX, appG(rhoFn, appG(h, m)), m));

                  const leftInv = lamG('alpha', secU, (alpha) => {
                    const mRho = pshToMatch(K, YX, U, R, alpha);
                    const amalgAlpha = appG(amalgFn, mRho);
                    const eqFst = piFunext(
                      'V',
                      ObjK,
                      (V) => piG('f', objGrpd(homCat(K, V, U)), () => arrG(pshSec(K, X, V), pshSec(K, Y, V))),
                      fstG(amalgAlpha),
                      fstG(alpha),
                      lamG('V', ObjK, (V) =>
                        piFunext(
                          'f',
                          objGrpd(homCat(K, V, U)),
                          () => arrG(pshSec(K, X, V), pshSec(K, Y, V)),
                          appG(fstG(amalgAlpha), V),
                          appG(fstG(alpha), V),
                          lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                            piFunext(
                              'x',
                              pshSec(K, X, V),
                              () => pshSec(K, Y, V),
                              appG(fstG(amalgAlpha), V, f),
                              appG(fstG(alpha), V, f),
                              lamG('x', pshSec(K, X, V), (x) => {
                                const pbR = pullbackSieve(K, U, V, f, R);
                                const pbCov = covPullback(cov, U, V, f, R, c);
                                const myRho = buildMY(mRho, V, f, x);
                                const targetY = appG(fstG(alpha), V, f, x);
                                const rhoTarget = pshToMatch(K, Y, V, pbR, targetY);
                                const famYTy = piG('W', ObjK, (W) =>
                                  piG('g', objGrpd(homCat(K, W, V)), (g) =>
                                    arrG(sieveR0(pbR, W, g), pshSec(K, Y, W)),
                                  ),
                                );
                                const eqMyFst = piFunext(
                                  'W',
                                  ObjK,
                                  (W) =>
                                    piG('g', objGrpd(homCat(K, W, V)), (g) =>
                                      arrG(sieveR0(pbR, W, g), pshSec(K, Y, W)),
                                    ),
                                  fstG(myRho),
                                  fstG(rhoTarget),
                                  lamG('W', ObjK, (W) =>
                                    piFunext(
                                      'g',
                                      objGrpd(homCat(K, W, V)),
                                      (g) => arrG(sieveR0(pbR, W, g), pshSec(K, Y, W)),
                                      appG(fstG(myRho), W),
                                      appG(fstG(rhoTarget), W),
                                      lamG('g', objGrpd(homCat(K, W, V)), (g) =>
                                        piFunext(
                                          'r',
                                          sieveR0(pbR, W, g),
                                          () => pshSec(K, Y, W),
                                          appG(fstG(myRho), W, g),
                                          appG(fstG(rhoTarget), W, g),
                                          lamG('r', sieveR0(pbR, W, g), () =>
                                            eqSym(
                                              pshSec(K, Y, W),
                                              pshRestr(K, Y, V, W, g, targetY),
                                              appG(
                                                fstG(alpha),
                                                W,
                                                compCell(K, W, V, U, f, g),
                                                pshRestr(K, X, V, W, g, x),
                                              ),
                                              appG(sndG(alpha), V, W, f, g, x),
                                            ),
                                          ),
                                        ),
                                      ),
                                    ),
                                  ),
                                );
                                const eqMy = sigmaSubtypeEq(
                                  'my0',
                                  famYTy,
                                  (my0) => pshMatchLawInlineG(K, Y, V, pbR, my0),
                                  (my0) =>
                                    appG(
                                      globalRef('Sheaf.__matchLawIsProp'),
                                      catAsTerm(K),
                                      Y,
                                      isSetY,
                                      V,
                                      pbR,
                                      my0,
                                    ),
                                  myRho,
                                  rhoTarget,
                                  eqMyFst,
                                );
                                const eqvV = appG(isSheafY, V, pbR, pbCov);
                                return eqTrans(
                                  pshSec(K, Y, V),
                                  appG(fstG(eqvV), myRho),
                                  appG(fstG(eqvV), rhoTarget),
                                  targetY,
                                  appG(fstG(sndG(eqvV)), targetY),
                                  eqAp(
                                    pshMatchG(K, Y, V, pbR),
                                    pshSec(K, Y, V),
                                    fstG(eqvV),
                                    myRho,
                                    rhoTarget,
                                    eqMy,
                                  ),
                                );
                              }),
                            ),
                          ),
                        ),
                      ),
                    );
                    return sigmaSubtypeEq(
                      'm0',
                      pshExpFamTy(K, X, Y, U),
                      (m0) => pshExpLawInlineG(K, X, Y, U, m0),
                      (m0) => pshExpLawIsProp(K, X, Y, isSetY, U, m0),
                      amalgAlpha,
                      alpha,
                      eqFst,
                    );
                  });

                  const rightInv = lamG('m', matchYX, (m) => {
                    const am = appG(amalgFn, m);
                    const rhoAm = pshToMatch(K, YX, U, R, am);
                    const eqFst = piFunext(
                      'V',
                      ObjK,
                      (V) => piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, YX, V))),
                      fstG(rhoAm),
                      fstG(m),
                      lamG('V', ObjK, (V) =>
                        piFunext(
                          'f',
                          objGrpd(homCat(K, V, U)),
                          (f) => arrG(sieveR0(R, V, f), pshSec(K, YX, V)),
                          appG(fstG(rhoAm), V),
                          appG(fstG(m), V),
                          lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                            piFunext(
                              'r',
                              sieveR0(R, V, f),
                              () => pshSec(K, YX, V),
                              appG(fstG(rhoAm), V, f),
                              appG(fstG(m), V, f),
                              lamG('r', sieveR0(R, V, f), (r) => {
                                const lhsSec = appG(fstG(rhoAm), V, f, r);
                                const rhsSec = appG(fstG(m), V, f, r);
                                const eqSecFst = piFunext(
                                  'W',
                                  ObjK,
                                  (W) =>
                                    piG('g', objGrpd(homCat(K, W, V)), () =>
                                      arrG(pshSec(K, X, W), pshSec(K, Y, W)),
                                    ),
                                  fstG(lhsSec),
                                  fstG(rhsSec),
                                  lamG('W', ObjK, (W) =>
                                    piFunext(
                                      'g',
                                      objGrpd(homCat(K, W, V)),
                                      () => arrG(pshSec(K, X, W), pshSec(K, Y, W)),
                                      appG(fstG(lhsSec), W),
                                      appG(fstG(rhsSec), W),
                                      lamG('g', objGrpd(homCat(K, W, V)), (g) =>
                                        piFunext(
                                          'x',
                                          pshSec(K, X, W),
                                          () => pshSec(K, Y, W),
                                          appG(fstG(lhsSec), W, g),
                                          appG(fstG(rhsSec), W, g),
                                          lamG('x', pshSec(K, X, W), (x) => {
                                            const fg = compCell(K, W, V, U, f, g);
                                            const rClosed = sieveClosed(R, V, W, f, g, r);
                                            const pbRW = pullbackSieve(K, U, W, fg, R);
                                            const pbCovW = covPullback(cov, U, W, fg, R, c);
                                            const myW = buildMY(m, W, fg, x);
                                            const yW = amalg0At(m, W, fg, x);
                                            const rightW = appG(
                                              sndG(sndG(appG(isSheafY, W, pbRW, pbCovW))),
                                              myW,
                                            );
                                            const stepAmalg = eqAp(
                                              pshMatchG(K, Y, W, pbRW),
                                              pshSec(K, Y, W),
                                              lamG('mw', pshMatchG(K, Y, W, pbRW), (mw) =>
                                                appG(fstG(mw), W, idCell(K, W), rClosed),
                                              ),
                                              pshToMatch(K, Y, W, pbRW, yW),
                                              myW,
                                              rightW,
                                            );
                                            const stepMNat = eqAp(
                                              pshSec(K, YX, W),
                                              pshSec(K, Y, W),
                                              lamG('beta', pshSec(K, YX, W), (beta) =>
                                                appG(fstG(beta), W, idCell(K, W), x),
                                              ),
                                              pshRestr(K, YX, V, W, g, rhsSec),
                                              appG(fstG(m), W, fg, rClosed),
                                              appG(sndG(m), V, W, f, g, r),
                                            );
                                            const midVal = appG(
                                              fstG(appG(fstG(m), W, fg, rClosed)),
                                              W,
                                              idCell(K, W),
                                              x,
                                            );
                                            return eqTrans(
                                              pshSec(K, Y, W),
                                              yW,
                                              midVal,
                                              appG(fstG(rhsSec), W, g, x),
                                              eqSym(
                                                pshSec(K, Y, W),
                                                appG(fstG(rhsSec), W, g, x),
                                                midVal,
                                                stepMNat,
                                              ),
                                              stepAmalg,
                                            );
                                          }),
                                        ),
                                      ),
                                    ),
                                  ),
                                );
                                return sigmaSubtypeEq(
                                  'm0',
                                  pshExpFamTy(K, X, Y, V),
                                  (m0) => pshExpLawInlineG(K, X, Y, V, m0),
                                  (m0) => pshExpLawIsProp(K, X, Y, isSetY, V, m0),
                                  lhsSec,
                                  rhsSec,
                                  eqSecFst,
                                );
                              }),
                            ),
                          ),
                        ),
                      ),
                    );
                    return sigmaSubtypeEq(
                      'm0',
                      famMatchYXTy,
                      (m0) => pshMatchLawInlineG(K, YX, U, R, m0),
                      (m0) =>
                        appG(globalRef('Sheaf.__matchLawIsProp'), catAsTerm(K), YX, isSetYX, U, R, m0),
                      rhoAm,
                      m,
                      eqFst,
                    );
                  });

                  return pairG(
                    'inv',
                    arrG(matchYX, secU),
                    (h) => prodG(leftLawTy(h), rightLawTy(h)),
                    amalgFn,
                    pairNonDepG(leftLawTy(amalgFn), rightLawTy(amalgFn), leftInv, rightInv),
                  );
                }),
              ),
            );
          }),
        ),
      ),
    ),
  );
});

function pshCurryInnerFamInline(
  K: CatTerm,
  A: Term,
  B: Term,
  phi: Term,
  U: Term,
  a: Term,
): Term {
  const ObjK = objGrpd(K);
  return lamG('V', ObjK, (V) =>
    lamG('f', objGrpd(homCat(K, V, U)), (f) =>
      lamG('b', pshSec(K, B, V), (b) =>
        appG(
          fstG(phi),
          V,
          pairNonDepG(pshSec(K, A, V), pshSec(K, B, V), pshRestr(K, A, U, V, f, a), b),
        ),
      ),
    ),
  );
}

const pshCurryInnerLawGlobalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return piG('A', pshTypeG(K), (A) =>
    piG('B', pshTypeG(K), (B) =>
      piG('C', pshTypeG(K), (C) =>
        piG('phi', pshHomG(K, pshProd(K, A, B), C), (phi) =>
          piG('U', ObjK, (U) =>
            piG('a', pshSec(K, A, U), (a) =>
              pshExpLawInlineG(K, B, C, U, pshCurryInnerFamInline(K, A, B, phi, U, a)),
            ),
          ),
        ),
      ),
    ),
  );
});

const pshCurryInnerLawGlobalProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('A', pshTypeG(K), (A) =>
    lamG('B', pshTypeG(K), (B) =>
      lamG('C', pshTypeG(K), (C) =>
        lamG('phi', pshHomG(K, pshProd(K, A, B), C), (phi) =>
          lamG('U', ObjK, (U) =>
            lamG('a', pshSec(K, A, U), (a) =>
              lamG('V', ObjK, (V) =>
                lamG('W', ObjK, (W) =>
                  lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                    lamG('g', objGrpd(homCat(K, W, V)), (g) =>
                      lamG('b', pshSec(K, B, V), (b) =>
                        appG(
                          sndG(phi),
                          V,
                          W,
                          g,
                          pairNonDepG(pshSec(K, A, V), pshSec(K, B, V), pshRestr(K, A, U, V, f, a), b),
                        ),
                      ),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

function pshCurryMapInline(K: CatTerm, A: Term, B: Term, C: Term, phi: Term): Term {
  const ObjK = objGrpd(K);
  const CB = pshExp(K, B, C);
  void CB;
  return lamG('U', ObjK, (U) =>
    lamG('a', pshSec(K, A, U), (a) =>
      pairG(
        'm0',
        pshExpFamTy(K, B, C, U),
        (m0) => pshExpLawInlineG(K, B, C, U, m0),
        pshCurryInnerFamInline(K, A, B, phi, U, a),
        appG(globalRef('Sheaf.__pshCurryInnerLaw'), catAsTerm(K), A, B, C, phi, U, a),
      ),
    ),
  );
}

const pshCurryNatGlobalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('A', pshTypeG(K), (A) =>
    piG('B', pshTypeG(K), (B) =>
      piG('C', pshTypeG(K), (C) =>
        piG('_isSetC', isSetPshG(K, C), () =>
          piG('phi', pshHomG(K, pshProd(K, A, B), C), (phi) =>
            pshHomLawInlineG(K, A, pshExp(K, B, C), pshCurryMapInline(K, A, B, C, phi)),
          ),
        ),
      ),
    ),
  );
});

const pshCurryNatGlobalProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('A', pshTypeG(K), (A) =>
    lamG('B', pshTypeG(K), (B) =>
      lamG('C', pshTypeG(K), (C) => {
        const CB = pshExp(K, B, C);
        return lamG('isSetC', isSetPshG(K, C), (isSetC) =>
          lamG('phi', pshHomG(K, pshProd(K, A, B), C), (phi) => {
            const curriedMap = pshCurryMapInline(K, A, B, C, phi);
            return lamG('U', ObjK, (U) =>
              lamG('U1', ObjK, (U1) =>
                lamG('p', objGrpd(homCat(K, U1, U)), (p) =>
                  lamG('a', pshSec(K, A, U), (a) => {
                    const ap = pshRestr(K, A, U, U1, p, a);
                    return sigmaSubtypeEq(
                      'm0',
                      pshExpFamTy(K, B, C, U1),
                      (m0) => pshExpLawInlineG(K, B, C, U1, m0),
                      (m0) => pshExpLawIsProp(K, B, C, isSetC, U1, m0),
                      pshRestr(K, CB, U, U1, p, appG(curriedMap, U, a)),
                      appG(curriedMap, U1, ap),
                      refl(pshExpFamTy(K, B, C, U1), pshCurryInnerFamInline(K, A, B, phi, U1, ap)),
                    );
                  }),
                ),
              ),
            );
          }),
        );
      }),
    ),
  );
});

const pshCurryHomGlobalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('A', pshTypeG(K), (A) =>
    piG('B', pshTypeG(K), (B) =>
      piG('C', pshTypeG(K), (C) =>
        piG('_isSetC', isSetPshG(K, C), () =>
          arrG(pshHomG(K, pshProd(K, A, B), C), pshHomG(K, A, pshExp(K, B, C))),
        ),
      ),
    ),
  );
});

const pshCurryHomGlobalDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('A', pshTypeG(K), (A) =>
    lamG('B', pshTypeG(K), (B) =>
      lamG('C', pshTypeG(K), (C) =>
        lamG('isSetC', isSetPshG(K, C), (isSetC) =>
          lamG('phi', pshHomG(K, pshProd(K, A, B), C), (phi) => {
            const CB = pshExp(K, B, C);
            const mapTy = piG('U', ObjK, (U) => arrG(pshSec(K, A, U), pshSec(K, CB, U)));
            return pairG(
              'map',
              mapTy,
              (mp) => pshHomLawInlineG(K, A, CB, mp),
              pshCurryMapInline(K, A, B, C, phi),
              appG(globalRef('Sheaf.__pshCurryNat'), catAsTerm(K), A, B, C, isSetC, phi),
            );
          }),
        ),
      ),
    ),
  );
});

/** Curry `phi : PshHom(K, pshProd K A B, C)` to `PshHom(K, A, pshExp K B C)` (shared global!). */
function pshCurryHom(K: CatTerm, A: Term, B: Term, C: Term, isSetC: Term, phi: Term): Term {
  return appG(globalRef('Sheaf.__pshCurryHom'), catAsTerm(K), A, B, C, isSetC, phi);
}

const pshUncurryNatGlobalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return piG('A', pshTypeG(K), (A) =>
    piG('B', pshTypeG(K), (B) =>
      piG('C', pshTypeG(K), (C) =>
        piG('psi', pshHomG(K, A, pshExp(K, B, C)), (psi) =>
          pshHomLawInlineG(
            K,
            pshProd(K, A, B),
            C,
            lamG('U', ObjK, (U) =>
              lamG('ab', pshSec(K, pshProd(K, A, B), U), (ab) =>
                appG(fstG(appG(fstG(psi), U, fstG(ab))), U, idCell(K, U), sndG(ab)),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

const pshUncurryNatGlobalProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('A', pshTypeG(K), (A) =>
    lamG('B', pshTypeG(K), (B) =>
      lamG('C', pshTypeG(K), (C) => {
        const AB = pshProd(K, A, B);
        const CB = pshExp(K, B, C);
        return lamG('psi', pshHomG(K, A, CB), (psi) =>
          lamG('U', ObjK, (U) =>
            lamG('V', ObjK, (V) =>
              lamG('f', objGrpd(homCat(K, V, U)), (f) =>
                lamG('ab', pshSec(K, AB, U), (ab) => {
                  const a = fstG(ab);
                  const b = sndG(ab);
                  const psiUA = appG(fstG(psi), U, a);
                  const step1 = appG(sndG(psiUA), U, V, idCell(K, U), f, b);
                  const step2 = eqAp(
                    pshSec(K, CB, V),
                    pshSec(K, C, V),
                    lamG('beta', pshSec(K, CB, V), (beta) =>
                      appG(fstG(beta), V, idCell(K, V), pshRestr(K, B, U, V, f, b)),
                    ),
                    pshRestr(K, CB, U, V, f, psiUA),
                    appG(fstG(psi), V, pshRestr(K, A, U, V, f, a)),
                    appG(sndG(psi), U, V, f, a),
                  );
                  return eqTrans(
                    pshSec(K, C, V),
                    pshRestr(K, C, U, V, f, appG(fstG(psiUA), U, idCell(K, U), b)),
                    appG(fstG(psiUA), V, f, pshRestr(K, B, U, V, f, b)),
                    appG(
                      fstG(appG(fstG(psi), V, pshRestr(K, A, U, V, f, a))),
                      V,
                      idCell(K, V),
                      pshRestr(K, B, U, V, f, b),
                    ),
                    step2,
                    step1,
                  );
                }),
              ),
            ),
          ),
        );
      }),
    ),
  );
});

const pshUncurryHomGlobalTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('A', pshTypeG(K), (A) =>
    piG('B', pshTypeG(K), (B) =>
      piG('C', pshTypeG(K), (C) =>
        arrG(pshHomG(K, A, pshExp(K, B, C)), pshHomG(K, pshProd(K, A, B), C)),
      ),
    ),
  );
});

const pshUncurryHomGlobalDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('A', pshTypeG(K), (A) =>
    lamG('B', pshTypeG(K), (B) =>
      lamG('C', pshTypeG(K), (C) =>
        lamG('psi', pshHomG(K, A, pshExp(K, B, C)), (psi) => {
          const AB = pshProd(K, A, B);
          const mapTy = piG('U', ObjK, (U) => arrG(pshSec(K, AB, U), pshSec(K, C, U)));
          const uncurriedMap = lamG('U', ObjK, (U) =>
            lamG('ab', pshSec(K, AB, U), (ab) =>
              appG(fstG(appG(fstG(psi), U, fstG(ab))), U, idCell(K, U), sndG(ab)),
            ),
          );
          return pairG(
            'map',
            mapTy,
            (mp) => pshHomLawInlineG(K, AB, C, mp),
            uncurriedMap,
            appG(globalRef('Sheaf.__pshUncurryNat'), catAsTerm(K), A, B, C, psi),
          );
        }),
      ),
    ),
  );
});

/** Uncurry `psi : PshHom(K, A, pshExp K B C)` to `PshHom(K, pshProd K A B, C)` (shared global!). */
function pshUncurryHom(K: CatTerm, A: Term, B: Term, C: Term, psi: Term): Term {
  return appG(globalRef('Sheaf.__pshUncurryHom'), catAsTerm(K), A, B, C, psi);
}

/** Swap binary presheaf product factors `pshProd K A B -> pshProd K B A` (`nat` by `refl`!). */
function pshSwapHom(K: CatTerm, A: Term, B: Term): Term {
  const ObjK = objGrpd(K);
  const AB = pshProd(K, A, B);
  const BA = pshProd(K, B, A);
  const mapTy = piG('U', ObjK, (U) => arrG(pshSec(K, AB, U), pshSec(K, BA, U)));
  const swapMap = lamG('U', ObjK, (U) =>
    lamG('ab', pshSec(K, AB, U), (ab) =>
      pairNonDepG(pshSec(K, B, U), pshSec(K, A, U), sndG(ab), fstG(ab)),
    ),
  );
  const swapNat = lamG('U', ObjK, (U) =>
    lamG('V', ObjK, (V) =>
      lamG('f', objGrpd(homCat(K, V, U)), (f) =>
        lamG('ab', pshSec(K, AB, U), (ab) =>
          refl(pshSec(K, BA, V), appG(swapMap, V, pshRestr(K, AB, U, V, f, ab))),
        ),
      ),
    ),
  );
  return pairG('map', mapTy, (mp) => pshHomLawInlineG(K, AB, BA, mp), swapMap, swapNat);
}

/**
 * **Binary Product Preservation / Left-Exactness of `a_J` (`sheafifyPreservesBinaryProdProof`, `0` axioms!)**:
 * For EVERY site `(K, cov)`, presheaves `P, Q : Psh(K)`, and object `U : Obj K`:
 *   `TypeEquiv((a_J (P × Q))[U], (a_J P)[U] × (a_J Q)[U])`!
 * Together with `sheafifyPreservesTerminalProof`, this completes finite-limit left-exactness
 * of the Grothendieck sheafification reflector `a_J : Psh(K) -> Sh(K, J)`!
 */
export const sheafifyPreservesBinaryProdTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('P', pshTypeG(K), (P) =>
      piG('Q', pshTypeG(K), (Q) =>
        piG('U', objGrpd(K), (U) =>
          inverseDataG(
            pshSec(K, sheafifyFun(K, cov, pshProd(K, P, Q)), U),
            prodG(pshSec(K, sheafifyFun(K, cov, P), U), pshSec(K, sheafifyFun(K, cov, Q), U)),
          ),
        ),
      ),
    ),
  );
});

const binProdToHomTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('P', pshTypeG(K), (P) =>
      piG('Q', pshTypeG(K), (Q) =>
        pshHomG(
          K,
          sheafifyFun(K, cov, pshProd(K, P, Q)),
          pshProd(K, sheafifyFun(K, cov, P), sheafifyFun(K, cov, Q)),
        ),
      ),
    ),
  );
});

const binProdToHomDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('P', pshTypeG(K), (P) =>
      lamG('Q', pshTypeG(K), (Q) => {
        const PQ = pshProd(K, P, Q);
        const aP = sheafifyFun(K, cov, P);
        const aQ = sheafifyFun(K, cov, Q);
        const aPaQ = pshProd(K, aP, aQ);
        const isSetAP = lamG('X', ObjK, (X) => sheafIsSet(K, cov, P, X));
        const isSetAQ = lamG('X', ObjK, (X) => sheafIsSet(K, cov, Q, X));
        const isSetAPaQ = lamG('X', ObjK, (X) =>
          sharedProdOfSetIsSet(pshSec(K, aP, X), pshSec(K, aQ, X), appG(isSetAP, X), appG(isSetAQ, X)),
        );
        const isSheafAP = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, P);
        const isSheafAQ = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, Q);
        const isSheafAPaQ = appG(
          globalRef('Sheaf.psh_prod_is_sheaf'),
          catAsTerm(K),
          cov,
          aP,
          aQ,
          isSetAP,
          isSheafAP,
          isSetAQ,
          isSheafAQ,
        );
        const etaPairBaseHom = pairG(
          'map',
          piG('X', ObjK, (X) => arrG(pshSec(K, PQ, X), pshSec(K, aPaQ, X))),
          (mp) => pshHomLawInlineG(K, PQ, aPaQ, mp),
          lamG('X', ObjK, (X) =>
            lamG('pq', pshSec(K, PQ, X), (pq) =>
              pairNonDepG(
                pshSec(K, aP, X),
                pshSec(K, aQ, X),
                sheafRet(K, cov, P, X, fstG(pq)),
                sheafRet(K, cov, Q, X, sndG(pq)),
              ),
            ),
          ),
          lamG('X', ObjK, (X) =>
            lamG('Y', ObjK, (Y) =>
              lamG('f', objGrpd(homCat(K, Y, X)), (f) =>
                lamG('pq', pshSec(K, PQ, X), (pq) =>
                  refl(
                    pshSec(K, aPaQ, Y),
                    pairNonDepG(
                      pshSec(K, aP, Y),
                      pshSec(K, aQ, Y),
                      sheafRet(K, cov, P, Y, pshRestr(K, P, X, Y, f, fstG(pq))),
                      sheafRet(K, cov, Q, Y, pshRestr(K, Q, X, Y, f, sndG(pq))),
                    ),
                  ),
                ),
              ),
            ),
          ),
        );
        return fstG(sheafRec(K, cov, PQ, aPaQ, isSetAPaQ, isSheafAPaQ, etaPairBaseHom));
      }),
    ),
  );
});

const binProdFromHomTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('P', pshTypeG(K), (P) =>
      piG('Q', pshTypeG(K), (Q) =>
        pshHomG(
          K,
          pshProd(K, sheafifyFun(K, cov, P), sheafifyFun(K, cov, Q)),
          sheafifyFun(K, cov, pshProd(K, P, Q)),
        ),
      ),
    ),
  );
});

const binProdFromHomDefFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('P', pshTypeG(K), (P) =>
      lamG('Q', pshTypeG(K), (Q) => {
        const PQ = pshProd(K, P, Q);
        const aP = sheafifyFun(K, cov, P);
        const aQ = sheafifyFun(K, cov, Q);
        const aPQ = sheafifyFun(K, cov, PQ);
        const aPaQ = pshProd(K, aP, aQ);
        const isSetAPQ = lamG('X', ObjK, (X) => sheafIsSet(K, cov, PQ, X));
        const isSheafAPQ = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, PQ);

        const expQ_APQ = pshExp(K, Q, aPQ);
        const isSetExpQ = pshExpIsSetFn(K, Q, aPQ, isSetAPQ);
        const isSheafExpQ = appG(
          globalRef('Sheaf.psh_exp_is_sheaf'),
          catAsTerm(K),
          cov,
          Q,
          aPQ,
          isSetAPQ,
          isSheafAPQ,
        );
        const unitPQ = sheafUnitHom(K, cov, PQ);
        const curriedP = pshCurryHom(K, P, Q, aPQ, isSetAPQ, unitPQ);
        const liftedAP = fstG(sheafRec(K, cov, P, expQ_APQ, isSetExpQ, isSheafExpQ, curriedP));
        const halfUncurried = pshUncurryHom(K, aP, Q, aPQ, liftedAP);
        const swappedQ_AP = pshHomComp(
          K,
          pshProd(K, Q, aP),
          pshProd(K, aP, Q),
          aPQ,
          halfUncurried,
          pshSwapHom(K, Q, aP),
        );

        const expAP_APQ = pshExp(K, aP, aPQ);
        const isSetExpAP = pshExpIsSetFn(K, aP, aPQ, isSetAPQ);
        const isSheafExpAP = appG(
          globalRef('Sheaf.psh_exp_is_sheaf'),
          catAsTerm(K),
          cov,
          aP,
          aPQ,
          isSetAPQ,
          isSheafAPQ,
        );
        const curriedQ = pshCurryHom(K, Q, aP, aPQ, isSetAPQ, swappedQ_AP);
        const liftedAQ = fstG(sheafRec(K, cov, Q, expAP_APQ, isSetExpAP, isSheafExpAP, curriedQ));
        const uncurriedQA = pshUncurryHom(K, aQ, aP, aPQ, liftedAQ);
        return pshHomComp(K, aPaQ, pshProd(K, aQ, aP), aPQ, uncurriedQA, pshSwapHom(K, aP, aQ));
      }),
    ),
  );
});

const binProdLeftInvTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('P', pshTypeG(K), (P) =>
      piG('Q', pshTypeG(K), (Q) =>
        piG('U', objGrpd(K), (U) => {
          const PQ = pshProd(K, P, Q);
          const aPQ = sheafifyFun(K, cov, PQ);
          const secAPQ = pshSec(K, aPQ, U);
          const toHom = appG(globalRef('Sheaf.__binProdToHom'), catAsTerm(K), cov, P, Q);
          const fromHom = appG(globalRef('Sheaf.__binProdFromHom'), catAsTerm(K), cov, P, Q);
          return piG('w', secAPQ, (w) =>
            eqG(secAPQ, appG(fstG(fromHom), U, appG(fstG(toHom), U, w)), w),
          );
        }),
      ),
    ),
  );
});

const binProdLeftInvProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('P', pshTypeG(K), (P) =>
      lamG('Q', pshTypeG(K), (Q) => {
        const PQ = pshProd(K, P, Q);
        const aP = sheafifyFun(K, cov, P);
        const aQ = sheafifyFun(K, cov, Q);
        const aPQ = sheafifyFun(K, cov, PQ);
        const aPaQ = pshProd(K, aP, aQ);
        const isSetAPQ = lamG('X', ObjK, (X) => sheafIsSet(K, cov, PQ, X));
        const isSheafAPQ = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, PQ);
        const toHom = appG(globalRef('Sheaf.__binProdToHom'), catAsTerm(K), cov, P, Q);
        const fromHom = appG(globalRef('Sheaf.__binProdFromHom'), catAsTerm(K), cov, P, Q);
        const unitPQ = sheafUnitHom(K, cov, PQ);
        const fromAfterTo = pshHomComp(K, aPQ, aPaQ, aPQ, fromHom, toHom);
        const idAPQ = pairG(
          'map',
          piG('X', ObjK, (X) => arrG(pshSec(K, aPQ, X), pshSec(K, aPQ, X))),
          (mp) => pshHomLawInlineG(K, aPQ, aPQ, mp),
          lamG('X', ObjK, (X) => lamG('w', pshSec(K, aPQ, X), (w) => w)),
          lamG('X', ObjK, (X) =>
            lamG('Y', ObjK, (Y) =>
              lamG('f', objGrpd(homCat(K, Y, X)), (f) =>
                lamG('w', pshSec(K, aPQ, X), (w) =>
                  refl(pshSec(K, aPQ, Y), pshRestr(K, aPQ, X, Y, f, w)),
                ),
              ),
            ),
          ),
        );
        const recEndoAPQ = sheafRec(K, cov, PQ, aPQ, isSetAPQ, isSheafAPQ, unitPQ);
        const uniqAPQ = sndG(recEndoAPQ);
        const reflOnRetPQ = lamG('X', ObjK, (X) =>
          lamG('pq', pshSec(K, PQ, X), (pq) => refl(pshSec(K, aPQ, X), sheafRet(K, cov, PQ, X, pq))),
        );
        const ftEqExt = appG(uniqAPQ, fromAfterTo, reflOnRetPQ);
        const idAPQEqExt = appG(uniqAPQ, idAPQ, reflOnRetPQ);
        return lamG('U', ObjK, (U) => {
          const secAPQ = pshSec(K, aPQ, U);
          return lamG('w', secAPQ, (w) =>
            eqTrans(
              secAPQ,
              appG(fstG(fromAfterTo), U, w),
              appG(fstG(fstG(recEndoAPQ)), U, w),
              w,
              eqSym(secAPQ, w, appG(fstG(fstG(recEndoAPQ)), U, w), appG(idAPQEqExt, U, w)),
              appG(ftEqExt, U, w),
            ),
          );
        });
      }),
    ),
  );
});

const binProdEqOnRetPTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('P', pshTypeG(K), (P) =>
      piG('Q', pshTypeG(K), (Q) => {
        const aP = sheafifyFun(K, cov, P);
        const aQ = sheafifyFun(K, cov, Q);
        const aPaQ = pshProd(K, aP, aQ);
        const toHom = appG(globalRef('Sheaf.__binProdToHom'), catAsTerm(K), cov, P, Q);
        const fromHom = appG(globalRef('Sheaf.__binProdFromHom'), catAsTerm(K), cov, P, Q);
        return piG('V', objGrpd(K), (V) =>
          piG('p0', pshSec(K, P, V), (p0) =>
            piG('t', pshSec(K, aQ, V), (t) => {
              const pairPT = pairNonDepG(
                pshSec(K, aP, V),
                pshSec(K, aQ, V),
                sheafRet(K, cov, P, V, p0),
                t,
              );
              return eqG(
                pshSec(K, aPaQ, V),
                appG(fstG(toHom), V, appG(fstG(fromHom), V, pairPT)),
                pairPT,
              );
            }),
          ),
        );
      }),
    ),
  );
});

const binProdEqOnRetPProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('P', pshTypeG(K), (P) =>
      lamG('Q', pshTypeG(K), (Q) => {
        const PQ = pshProd(K, P, Q);
        const aP = sheafifyFun(K, cov, P);
        const aQ = sheafifyFun(K, cov, Q);
        const aPQ = sheafifyFun(K, cov, PQ);
        const aPaQ = pshProd(K, aP, aQ);
        const isSetAP = lamG('X', ObjK, (X) => sheafIsSet(K, cov, P, X));
        const isSetAQ = lamG('X', ObjK, (X) => sheafIsSet(K, cov, Q, X));
        const isSetAPaQ = lamG('X', ObjK, (X) =>
          sharedProdOfSetIsSet(pshSec(K, aP, X), pshSec(K, aQ, X), appG(isSetAP, X), appG(isSetAQ, X)),
        );
        const isSheafAP = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, P);
        const isSheafAQ = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, Q);
        const isSheafAPaQ = appG(
          globalRef('Sheaf.psh_prod_is_sheaf'),
          catAsTerm(K),
          cov,
          aP,
          aQ,
          isSetAP,
          isSheafAP,
          isSetAQ,
          isSheafAQ,
        );
        const toHom = appG(globalRef('Sheaf.__binProdToHom'), catAsTerm(K), cov, P, Q);
        const fromHom = appG(globalRef('Sheaf.__binProdFromHom'), catAsTerm(K), cov, P, Q);
        const toAfterFrom = pshHomComp(K, aPaQ, aPQ, aPaQ, toHom, fromHom);

        const expP_APaQ = pshExp(K, P, aPaQ);
        const isSetExpP = pshExpIsSetFn(K, P, aPaQ, isSetAPaQ);
        const isSheafExpP = appG(
          globalRef('Sheaf.psh_exp_is_sheaf'),
          catAsTerm(K),
          cov,
          P,
          aPaQ,
          isSetAPaQ,
          isSheafAPaQ,
        );
        const etaProdIdAQ = pairG(
          'map',
          piG('X', ObjK, (X) => arrG(pshSec(K, pshProd(K, P, aQ), X), pshSec(K, aPaQ, X))),
          (mp) => pshHomLawInlineG(K, pshProd(K, P, aQ), aPaQ, mp),
          lamG('X', ObjK, (X) =>
            lamG('pt', pshSec(K, pshProd(K, P, aQ), X), (pt) =>
              pairNonDepG(pshSec(K, aP, X), pshSec(K, aQ, X), sheafRet(K, cov, P, X, fstG(pt)), sndG(pt)),
            ),
          ),
          lamG('X', ObjK, (X) =>
            lamG('Y', ObjK, (Y) =>
              lamG('f', objGrpd(homCat(K, Y, X)), (f) =>
                lamG('pt', pshSec(K, pshProd(K, P, aQ), X), (pt) =>
                  refl(
                    pshSec(K, aPaQ, Y),
                    pairNonDepG(
                      pshSec(K, aP, Y),
                      pshSec(K, aQ, Y),
                      sheafRet(K, cov, P, Y, pshRestr(K, P, X, Y, f, fstG(pt))),
                      pshRestr(K, aQ, X, Y, f, sndG(pt)),
                    ),
                  ),
                ),
              ),
            ),
          ),
        );
        const tfOnRetP = pshCurryHom(
          K,
          aQ,
          P,
          aPaQ,
          isSetAPaQ,
          pshHomComp(
            K,
            pshProd(K, aQ, P),
            pshProd(K, P, aQ),
            aPaQ,
            pshHomComp(K, pshProd(K, P, aQ), aPaQ, aPaQ, toAfterFrom, etaProdIdAQ),
            pshSwapHom(K, aQ, P),
          ),
        );
        const idOnRetP = pshCurryHom(
          K,
          aQ,
          P,
          aPaQ,
          isSetAPaQ,
          pshHomComp(K, pshProd(K, aQ, P), pshProd(K, P, aQ), aPaQ, etaProdIdAQ, pshSwapHom(K, aQ, P)),
        );
        const baseQ = pshHomComp(K, Q, aQ, expP_APaQ, idOnRetP, sheafUnitHom(K, cov, Q));
        const recExpQ = sheafRec(K, cov, Q, expP_APaQ, isSetExpP, isSheafExpP, baseQ);
        const uniqExpQ = sndG(recExpQ);
        const agreeQ_TF = lamG('X', ObjK, (X) =>
          lamG('q', pshSec(K, Q, X), (q) =>
            sigmaSubtypeEq(
              'm0',
              pshExpFamTy(K, P, aPaQ, X),
              (m0) => pshExpLawInlineG(K, P, aPaQ, X, m0),
              (m0) => pshExpLawIsProp(K, P, aPaQ, isSetAPaQ, X, m0),
              appG(fstG(tfOnRetP), X, sheafRet(K, cov, Q, X, q)),
              appG(fstG(baseQ), X, q),
              refl(pshExpFamTy(K, P, aPaQ, X), fstG(appG(fstG(baseQ), X, q))),
            ),
          ),
        );
        const agreeQ_Id = lamG('X', ObjK, (X) =>
          lamG('q', pshSec(K, Q, X), (q) =>
            refl(pshSec(K, expP_APaQ, X), appG(fstG(baseQ), X, q)),
          ),
        );
        const tfQEqExt = appG(uniqExpQ, tfOnRetP, agreeQ_TF);
        const idQEqExt = appG(uniqExpQ, idOnRetP, agreeQ_Id);

        return lamG('V', ObjK, (V) =>
          lamG('p0', pshSec(K, P, V), (p0) =>
            lamG('t', pshSec(K, aQ, V), (t) => {
              const alphaTF = appG(fstG(tfOnRetP), V, t);
              const alphaExt = appG(fstG(fstG(recExpQ)), V, t);
              const alphaId = appG(fstG(idOnRetP), V, t);
              const alphaEq = eqTrans(
                pshSec(K, expP_APaQ, V),
                alphaTF,
                alphaExt,
                alphaId,
                eqSym(pshSec(K, expP_APaQ, V), alphaId, alphaExt, appG(idQEqExt, V, t)),
                appG(tfQEqExt, V, t),
              );
              return eqAp(
                pshSec(K, expP_APaQ, V),
                pshSec(K, aPaQ, V),
                lamG('beta', pshSec(K, expP_APaQ, V), (beta) =>
                  appG(fstG(beta), V, idCell(K, V), p0),
                ),
                alphaTF,
                alphaId,
                alphaEq,
              );
            }),
          ),
        );
      }),
    ),
  );
});

const binProdRightInvTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('P', pshTypeG(K), (P) =>
      piG('Q', pshTypeG(K), (Q) =>
        piG('U', objGrpd(K), (U) => {
          const aP = sheafifyFun(K, cov, P);
          const aQ = sheafifyFun(K, cov, Q);
          const aPaQ = pshProd(K, aP, aQ);
          const secAPaQ = pshSec(K, aPaQ, U);
          const toHom = appG(globalRef('Sheaf.__binProdToHom'), catAsTerm(K), cov, P, Q);
          const fromHom = appG(globalRef('Sheaf.__binProdFromHom'), catAsTerm(K), cov, P, Q);
          return piG('st', secAPaQ, (st) =>
            eqG(secAPaQ, appG(fstG(toHom), U, appG(fstG(fromHom), U, st)), st),
          );
        }),
      ),
    ),
  );
});

const binProdRightInvProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('P', pshTypeG(K), (P) =>
      lamG('Q', pshTypeG(K), (Q) => {
        const PQ = pshProd(K, P, Q);
        const aP = sheafifyFun(K, cov, P);
        const aQ = sheafifyFun(K, cov, Q);
        const aPQ = sheafifyFun(K, cov, PQ);
        const aPaQ = pshProd(K, aP, aQ);
        const isSetAP = lamG('X', ObjK, (X) => sheafIsSet(K, cov, P, X));
        const isSetAQ = lamG('X', ObjK, (X) => sheafIsSet(K, cov, Q, X));
        const isSetAPaQ = lamG('X', ObjK, (X) =>
          sharedProdOfSetIsSet(pshSec(K, aP, X), pshSec(K, aQ, X), appG(isSetAP, X), appG(isSetAQ, X)),
        );
        const isSheafAP = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, P);
        const isSheafAQ = appG(globalRef('Sheaf.sheafify_is_sheaf'), catAsTerm(K), cov, Q);
        const isSheafAPaQ = appG(
          globalRef('Sheaf.psh_prod_is_sheaf'),
          catAsTerm(K),
          cov,
          aP,
          aQ,
          isSetAP,
          isSheafAP,
          isSetAQ,
          isSheafAQ,
        );

        const toHom = appG(globalRef('Sheaf.__binProdToHom'), catAsTerm(K), cov, P, Q);
        const fromHom = appG(globalRef('Sheaf.__binProdFromHom'), catAsTerm(K), cov, P, Q);
        const toAfterFrom = pshHomComp(K, aPaQ, aPQ, aPaQ, toHom, fromHom);
        const idAPaQ = pairG(
          'map',
          piG('X', ObjK, (X) => arrG(pshSec(K, aPaQ, X), pshSec(K, aPaQ, X))),
          (mp) => pshHomLawInlineG(K, aPaQ, aPaQ, mp),
          lamG('X', ObjK, (X) => lamG('st', pshSec(K, aPaQ, X), (st) => st)),
          lamG('X', ObjK, (X) =>
            lamG('Y', ObjK, (Y) =>
              lamG('f', objGrpd(homCat(K, Y, X)), (f) =>
                lamG('st', pshSec(K, aPaQ, X), (st) =>
                  refl(pshSec(K, aPaQ, Y), pshRestr(K, aPaQ, X, Y, f, st)),
                ),
              ),
            ),
          ),
        );
        const expAQ_APaQ = pshExp(K, aQ, aPaQ);
        const isSetExpAQ = pshExpIsSetFn(K, aQ, aPaQ, isSetAPaQ);
        const isSheafExpAQ = appG(
          globalRef('Sheaf.psh_exp_is_sheaf'),
          catAsTerm(K),
          cov,
          aQ,
          aPaQ,
          isSetAPaQ,
          isSheafAPaQ,
        );
        const curriedTF = pshCurryHom(K, aP, aQ, aPaQ, isSetAPaQ, toAfterFrom);
        const curriedId = pshCurryHom(K, aP, aQ, aPaQ, isSetAPaQ, idAPaQ);
        const baseCurriedP = pshHomComp(K, P, aP, expAQ_APaQ, curriedId, sheafUnitHom(K, cov, P));
        const recExpP = sheafRec(K, cov, P, expAQ_APaQ, isSetExpAQ, isSheafExpAQ, baseCurriedP);
        const uniqExpP = sndG(recExpP);

        const agreeP_TF = lamG('X', ObjK, (X) =>
          lamG('p', pshSec(K, P, X), (p) => {
            const lhsAlpha = appG(fstG(curriedTF), X, sheafRet(K, cov, P, X, p));
            const rhsAlpha = appG(fstG(baseCurriedP), X, p);
            const eqAlphaFst = piFunext(
              'V',
              ObjK,
              (V) => piG('f', objGrpd(homCat(K, V, X)), () => arrG(pshSec(K, aQ, V), pshSec(K, aPaQ, V))),
              fstG(lhsAlpha),
              fstG(rhsAlpha),
              lamG('V', ObjK, (V) =>
                piFunext(
                  'f',
                  objGrpd(homCat(K, V, X)),
                  () => arrG(pshSec(K, aQ, V), pshSec(K, aPaQ, V)),
                  appG(fstG(lhsAlpha), V),
                  appG(fstG(rhsAlpha), V),
                  lamG('f', objGrpd(homCat(K, V, X)), (f) =>
                    piFunext(
                      't',
                      pshSec(K, aQ, V),
                      () => pshSec(K, aPaQ, V),
                      appG(fstG(lhsAlpha), V, f),
                      appG(fstG(rhsAlpha), V, f),
                      lamG('t', pshSec(K, aQ, V), (t) =>
                        appG(
                          globalRef('Sheaf.__binProdEqOnRetP'),
                          catAsTerm(K),
                          cov,
                          P,
                          Q,
                          V,
                          pshRestr(K, P, X, V, f, p),
                          t,
                        ),
                      ),
                    ),
                  ),
                ),
              ),
            );
            return sigmaSubtypeEq(
              'm0',
              pshExpFamTy(K, aQ, aPaQ, X),
              (m0) => pshExpLawInlineG(K, aQ, aPaQ, X, m0),
              (m0) => pshExpLawIsProp(K, aQ, aPaQ, isSetAPaQ, X, m0),
              lhsAlpha,
              rhsAlpha,
              eqAlphaFst,
            );
          }),
        );
        const agreeP_Id = lamG('X', ObjK, (X) =>
          lamG('p', pshSec(K, P, X), (p) =>
            refl(pshSec(K, expAQ_APaQ, X), appG(fstG(baseCurriedP), X, p)),
          ),
        );
        const tfPEqExt = appG(uniqExpP, curriedTF, agreeP_TF);
        const idPEqExt = appG(uniqExpP, curriedId, agreeP_Id);

        return lamG('U', ObjK, (U) => {
          const secAPaQ = pshSec(K, aPaQ, U);
          return lamG('st', secAPaQ, (st) => {
            const s = fstG(st);
            const t = sndG(st);
            const alphaTF = appG(fstG(curriedTF), U, s);
            const alphaExt = appG(fstG(fstG(recExpP)), U, s);
            const alphaId = appG(fstG(curriedId), U, s);
            const alphaEq = eqTrans(
              pshSec(K, expAQ_APaQ, U),
              alphaTF,
              alphaExt,
              alphaId,
              eqSym(pshSec(K, expAQ_APaQ, U), alphaId, alphaExt, appG(idPEqExt, U, s)),
              appG(tfPEqExt, U, s),
            );
            return eqAp(
              pshSec(K, expAQ_APaQ, U),
              secAPaQ,
              lamG('beta', pshSec(K, expAQ_APaQ, U), (beta) => appG(fstG(beta), U, idCell(K, U), t)),
              alphaTF,
              alphaId,
              alphaEq,
            );
          });
        });
      }),
    ),
  );
});

export const sheafifyPreservesBinaryProdProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('P', pshTypeG(K), (P) =>
      lamG('Q', pshTypeG(K), (Q) => {
        const PQ = pshProd(K, P, Q);
        const aP = sheafifyFun(K, cov, P);
        const aQ = sheafifyFun(K, cov, Q);
        const aPQ = sheafifyFun(K, cov, PQ);
        const aPaQ = pshProd(K, aP, aQ);
        const toHom = appG(globalRef('Sheaf.__binProdToHom'), catAsTerm(K), cov, P, Q);
        const fromHom = appG(globalRef('Sheaf.__binProdFromHom'), catAsTerm(K), cov, P, Q);
        return lamG('U', ObjK, (U) => {
          const secAPQ = pshSec(K, aPQ, U);
          const secAPaQ = pshSec(K, aPaQ, U);
          return mkInverseData(
            secAPQ,
            secAPaQ,
            lamG('w', secAPQ, (w) => appG(fstG(toHom), U, w)),
            lamG('st', secAPaQ, (st) => appG(fstG(fromHom), U, st)),
            appG(globalRef('Sheaf.__binProdLeftInv'), catAsTerm(K), cov, P, Q, U),
            appG(globalRef('Sheaf.__binProdRightInv'), catAsTerm(K), cov, P, Q, U),
          );
        });
      }),
    ),
  );
});

/** `NonDegenerateSite(K, cov)`: every covering sieve `R ∈ J(U)` contains at least one arrow `(V, f, r)`. */
export function nonDegenerateSiteG(K: CatTerm, cov: Term): Term {
  const ObjK = objGrpd(K);
  return piG('U', ObjK, (U) =>
    piG('R', sieveG(K, U), (R) =>
      arrG(
        covIsCov(cov, U, R),
        sigmaG('V', ObjK, (V) =>
          sigmaG('f', objGrpd(homCat(K, V, U)), (f) => sieveR0(R, V, f)),
        ),
      ),
    ),
  );
}

/**
 * **`NC-11b` Consistency Theorem 1 (`nonDegenerateEmptySheafifyConsistentProof`, `0` axioms!)**:
 * On ANY non-degenerate site `(K, cov)` (where no empty sieve is covering),
 * `(a_J EmptyPsh)[U] -> Empty` holds at every object `U : Obj K` — proving that the
 * `Sheafify` HIT preserves logical consistency (`Empty` remains uninhabited)!
 */
export const nonDegenerateEmptySheafifyConsistentTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    arrG(
      nonDegenerateSiteG(K, cov),
      piG('U', objGrpd(K), (U) =>
        arrG(pshSec(K, sheafifyFun(K, cov, constPsh(K, emptyG)), U), emptyG),
      ),
    ),
  );
});

export const nonDegenerateEmptySheafifyConsistentProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  const empPsh = constPsh(K, emptyG);
  return lamG('cov', siteCovDataG(K), (cov) =>
    lamG('nonDeg', nonDegenerateSiteG(K, cov), (nonDeg) => {
      const isSetEmp = lamG('_X', ObjK, () => emptyIsSetTerm);
      const isSheafEmp = lamG('X', ObjK, (X) =>
        lamG('R', sieveG(K, X), (R) =>
          lamG('c', covIsCov(cov, X, R), (c) => {
            const matchTy = pshMatchG(K, empPsh, X, R);
            const rhoFn = lamG('e', emptyG, (e) => pshToMatch(K, empPsh, X, R, e));
            const amalgFn = lamG('m', matchTy, (m) => {
              const wit = appG(nonDeg, X, R, c);
              const V = fstG(wit);
              const f = fstG(sndG(wit));
              const r = sndG(sndG(wit));
              return appG(fstG(m), V, f, r);
            });
            const leftTy = (g: Term): Term => piG('e', emptyG, (e) => eqG(emptyG, appG(g, appG(rhoFn, e)), e));
            const rightTy = (g: Term): Term => piG('m', matchTy, (m) => eqG(matchTy, appG(rhoFn, appG(g, m)), m));
            return pairG(
              'inv',
              arrG(matchTy, emptyG),
              (g) => prodG(leftTy(g), rightTy(g)),
              amalgFn,
              pairNonDepG(
                leftTy(amalgFn),
                rightTy(amalgFn),
                lamG('e', emptyG, (e) => emptyExFalso(eqG(emptyG, appG(amalgFn, appG(rhoFn, e)), e), e)),
                lamG('m', matchTy, (m) =>
                  emptyExFalso(eqG(matchTy, appG(rhoFn, appG(amalgFn, m)), m), appG(amalgFn, m)),
                ),
              ),
            );
          }),
        ),
      );
      const idEmpHom = pairG(
        'map',
        piG('_X', ObjK, () => arrG(emptyG, emptyG)),
        (mp) => pshHomLawInlineG(K, empPsh, empPsh, mp),
        lamG('_X', ObjK, () => lamG('e', emptyG, (e) => e)),
        lamG('X', ObjK, (X) =>
          lamG('Y', ObjK, (Y) =>
            lamG('_f', objGrpd(homCat(K, Y, X)), () =>
              lamG('e', emptyG, (e) => emptyExFalso(eqG(emptyG, e, e), e)),
            ),
          ),
        ),
      );
      const recEmp = sheafRec(K, cov, empPsh, empPsh, isSetEmp, isSheafEmp, idEmpHom);
      return fstG(fstG(recEmp));
    }),
  );
});

/**
 * **`NC-11b` Degenerate-Locus Contrast Theorem 2 (`degenerateEmptyCoverCollapsesToUnitProof`, `0` axioms!)**:
 * Conversely, at an inconsistent / empty Zariski locus `U0` (such as `D(0) = ∅`) where the
 * empty sieve `∅_{U0}` IS `J`-covering (`c0 : isCov(U0, emptySieve(K, U0))`), the sheafification
 * `(a_J EmptyPsh)[U0]` canonically collapses to `Unit` (`(a_J EmptyPsh)[U0] ≃ Unit`)!
 */
export const degenerateEmptyCoverCollapsesToUnitTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  return piG('cov', siteCovDataG(K), (cov) =>
    piG('U0', objGrpd(K), (U0) =>
      arrG(
        covIsCov(cov, U0, emptySieve(K, U0)),
        inverseDataG(pshSec(K, sheafifyFun(K, cov, constPsh(K, emptyG)), U0), unitG),
      ),
    ),
  );
});

export const degenerateEmptyCoverCollapsesToUnitProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = localCoreCat(catVar(sK));
  const ObjK = objGrpd(K);
  const empPsh = constPsh(K, emptyG);
  return lamG('cov', siteCovDataG(K), (cov) => {
    const aEmp = sheafifyFun(K, cov, empPsh);
    const isSetAEmp = lamG('X', ObjK, (X) => sheafIsSet(K, cov, empPsh, X));
    return lamG('U0', ObjK, (U0) =>
      lamG('c0', covIsCov(cov, U0, emptySieve(K, U0)), (c0) => {
        const empS = emptySieve(K, U0);
        const secU0 = pshSec(K, aEmp, U0);
        const famTy = piG('V', ObjK, (V) =>
          piG('f', objGrpd(homCat(K, V, U0)), () => arrG(emptyG, pshSec(K, aEmp, V))),
        );
        const emptyMatch = pairG(
          'm0',
          famTy,
          (m0v) => pshMatchLawInlineG(K, aEmp, U0, empS, m0v),
          lamG('V', ObjK, (V) =>
            lamG('_f', objGrpd(homCat(K, V, U0)), () =>
              lamG('r', emptyG, (r) => emptyExFalso(pshSec(K, aEmp, V), r)),
            ),
          ),
          lamG('V', ObjK, (V) =>
            lamG('W', ObjK, (W) =>
              lamG('f', objGrpd(homCat(K, V, U0)), (f) =>
                lamG('g', objGrpd(homCat(K, W, V)), (g) =>
                  lamG('r', emptyG, (r) =>
                    emptyExFalso(
                      eqG(
                        pshSec(K, aEmp, W),
                        pshRestr(K, aEmp, V, W, g, emptyExFalso(pshSec(K, aEmp, V), r)),
                        emptyExFalso(pshSec(K, aEmp, W), r),
                      ),
                      r,
                    ),
                  ),
                ),
              ),
            ),
          ),
        );
        const glueEmpty = sheafGlueAtU(K, cov, empPsh, U0, empS, c0, emptyMatch);

        return mkInverseData(
          secU0,
          unitG,
          lamG('_s', secU0, () => tt),
          lamG('_u', unitG, () => glueEmpty),
          lamG('s', secU0, (s) => {
            const rhoS = pshToMatch(K, aEmp, U0, empS, s);
            const eqFst = piFunext(
              'V',
              ObjK,
              (V) => piG('f', objGrpd(homCat(K, V, U0)), () => arrG(emptyG, pshSec(K, aEmp, V))),
              fstG(emptyMatch),
              fstG(rhoS),
              lamG('V', ObjK, (V) =>
                piFunext(
                  'f',
                  objGrpd(homCat(K, V, U0)),
                  () => arrG(emptyG, pshSec(K, aEmp, V)),
                  appG(fstG(emptyMatch), V),
                  appG(fstG(rhoS), V),
                  lamG('f', objGrpd(homCat(K, V, U0)), (f) =>
                    piFunext(
                      'r',
                      emptyG,
                      () => pshSec(K, aEmp, V),
                      appG(fstG(emptyMatch), V, f),
                      appG(fstG(rhoS), V, f),
                      lamG('r', emptyG, (r) =>
                        emptyExFalso(
                          eqG(
                            pshSec(K, aEmp, V),
                            emptyExFalso(pshSec(K, aEmp, V), r),
                            pshRestr(K, aEmp, U0, V, f, s),
                          ),
                          r,
                        ),
                      ),
                    ),
                  ),
                ),
              ),
            );
            const eqMatch = sigmaSubtypeEq(
              'm0',
              famTy,
              (m0v) => pshMatchLawInlineG(K, aEmp, U0, empS, m0v),
              (m0v) => appG(globalRef('Sheaf.__matchLawIsProp'), catAsTerm(K), aEmp, isSetAEmp, U0, empS, m0v),
              emptyMatch,
              rhoS,
              eqFst,
            );
            const matchTy = pshMatchG(K, aEmp, U0, empS);
            const stepCong = eqAp(
              matchTy,
              secU0,
              lamG('mm', matchTy, (mm) => sheafGlueAtU(K, cov, empPsh, U0, empS, c0, mm)),
              emptyMatch,
              rhoS,
              eqMatch,
            );
            const stepSilent = sheafSilent(K, cov, empPsh, U0, empS, c0, s);
            return eqTrans(
              secU0,
              glueEmpty,
              sheafGlueAtU(K, cov, empPsh, U0, empS, c0, rhoS),
              s,
              stepSilent,
              stepCong,
            );
          }),
          lamG('_u', unitG, () => refl(unitG, tt)),
        );
      }),
    );
  });
});

// ============================================================================
// 4. `GlobalEnv` & `ElabEnv` Installers for `Topos.Sheaf`
// ============================================================================

const sieveFnTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) =>
  arrG(objGrpd(catVar(sK)), grpdU(1)),
);

const pbSieveFnTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return piG('U0', ObjK, (U0) =>
    piG('V', ObjK, (V) =>
      arrG(objGrpd(homCat(K, V, U0)), arrG(sieveG(K, U0), sieveG(K, V))),
    ),
  );
});

const siteCovDataFnTy: Term = arrG(strictCatU(0), grpdU(1));

const pshMatchFnTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return piG('_F', pshTypeG(K), () =>
    piG('U', objGrpd(K), (U) => arrG(sieveG(K, U), grpdU(0))),
  );
});

const matchLawIsPropFnTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return piG('F', pshTypeG(K), (F) =>
    piG('_isSetF', isSetPshG(K, F), () =>
      piG('U', ObjK, (U) =>
        piG('R', sieveG(K, U), (R) =>
          piG(
            'm0',
            piG('V', ObjK, (V) =>
              piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(sieveR0(R, V, f), pshSec(K, F, V))),
            ),
            (m0) => isPropGrpdG(pshMatchLawInlineG(K, F, U, R, m0)),
          ),
        ),
      ),
    ),
  );
});

const isSheafFnTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return arrG(siteCovDataG(K), arrG(pshTypeG(K), grpdU(1)));
});

const pshHomFnTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return arrG(pshTypeG(K), arrG(pshTypeG(K), grpdU(0)));
});

const pshHomLawIsPropFnTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return piG('F', pshTypeG(K), (F) =>
    piG('G', pshTypeG(K), (G) =>
      piG('_isSetG', isSetPshG(K, G), () =>
        piG(
          'mp',
          piG('U', ObjK, (U) => arrG(pshSec(K, F, U), pshSec(K, G, U))),
          (mp) => isPropGrpdG(pshHomLawInlineG(K, F, G, mp)),
        ),
      ),
    ),
  );
});

let cachedDefaultSheafGlobals: GlobalEnv | undefined;

export function ensureSheafGlobals(globals: GlobalEnv = GlobalEnv.empty()): GlobalEnv {
  if (globals.size === 0 && cachedDefaultSheafGlobals) {
    return cachedDefaultSheafGlobals;
  }
  if (globals.has('Sheaf.__binProdRightInv')) {
    return globals;
  }
  let g = globals;
  if (!g.has('Sheaf.Sieve')) {
    g = declareDef(g, 'Sheaf.Sieve', sieveFnTy, sieveDefFn);
    g = declareDef(g, 'Sheaf.pullbackSieve', pbSieveFnTy, pullbackSieveDefFn);
    g = declareDef(g, 'Sheaf.SiteCovData', siteCovDataFnTy, siteCovDataDefFn);
    g = declareDef(g, 'Sheaf.Match', pshMatchFnTy, pshMatchDefFn);
    g = declareTheorem(g, 'Sheaf.__matchLawIsProp', matchLawIsPropFnTy, pshMatchLawIsPropDefFn);
    g = declareDef(g, 'Sheaf.IsSheaf', isSheafFnTy, isSheafDefFn);
    g = declareDef(g, 'Sheaf.PshHom', pshHomFnTy, pshHomDefFn);
    g = declareTheorem(g, 'Sheaf.__pshHomLawIsProp', pshHomLawIsPropFnTy, pshHomLawIsPropDefFn);
    g = declareTheorem(g, 'Sheaf.__pshHomCompNat', pshHomCompNatGlobalTy, pshHomCompNatGlobalProof);
    g = declareDef(g, 'Sheaf.__pshHomComp', pshHomCompGlobalTy, pshHomCompGlobalDefFn);
    g = declareTheorem(
      g,
      'Sheaf.sheafify_locality_pointwise',
      sheafifyLocalityPointwiseTy,
      sheafifyLocalityPointwiseProof,
    );
    g = declareDef(g, 'Sheaf.sheafify_is_sheaf', sheafifyIsSheafTy, sheafifyIsSheafProof);
  }
  g = declareTheorem(g, 'Sheaf.__isPropIsSet', isPropIsSetGlobalTy, isPropIsSetGlobalProof);
  g = declareTheorem(g, 'Sheaf.__piOfSetIsSet', piOfSetIsSetGlobalTy, piOfSetIsSetGlobalProof);
  g = declareTheorem(
    g,
    'Sheaf.__sigmaOfSetIsSet',
    sigmaOfSetIsSetGlobalTy,
    sigmaOfSetIsSetGlobalProof,
  );
  g = declareTheorem(
    g,
    'Sheaf.__prodOfSetIsSet',
    prodOfSetIsSetGlobalTy,
    prodOfSetIsSetGlobalProof,
  );
  g = declareTheorem(
    g,
    'Sheaf.__pshExpLawIsProp',
    pshExpLawIsPropGlobalTy,
    pshExpLawIsPropGlobalProof,
  );
  g = declareTheorem(g, 'Sheaf.__pshExpIsSet', pshExpIsSetGlobalTy, pshExpIsSetGlobalProof);
  g = declareTheorem(
    g,
    'Sheaf.__pshExpBuildMYLaw',
    pshExpBuildMYLawTy,
    pshExpBuildMYLawProof,
  );
  g = declareTheorem(g, 'Sheaf.__pshExpAmalgLaw', pshExpAmalgLawTy, pshExpAmalgLawProof);
  g = declareTheorem(
    g,
    'Sheaf.__pshCurryInnerLaw',
    pshCurryInnerLawGlobalTy,
    pshCurryInnerLawGlobalProof,
  );
  g = declareTheorem(g, 'Sheaf.__pshCurryNat', pshCurryNatGlobalTy, pshCurryNatGlobalProof);
  g = declareDef(g, 'Sheaf.__pshCurryHom', pshCurryHomGlobalTy, pshCurryHomGlobalDefFn);
  g = declareTheorem(
    g,
    'Sheaf.__pshUncurryNat',
    pshUncurryNatGlobalTy,
    pshUncurryNatGlobalProof,
  );
  g = declareDef(g, 'Sheaf.__pshUncurryHom', pshUncurryHomGlobalTy, pshUncurryHomGlobalDefFn);
  g = declareDef(g, 'Sheaf.psh_prod_is_sheaf', pshProdIsSheafTy, pshProdIsSheafProof);
  g = declareDef(g, 'Sheaf.psh_exp_is_sheaf', pshExpIsSheafTy, pshExpIsSheafProof);
  g = declareDef(g, 'Sheaf.__binProdToHom', binProdToHomTy, binProdToHomDefFn);
  g = declareDef(g, 'Sheaf.__binProdFromHom', binProdFromHomTy, binProdFromHomDefFn);
  g = declareTheorem(g, 'Sheaf.__binProdLeftInv', binProdLeftInvTy, binProdLeftInvProof);
  g = declareTheorem(g, 'Sheaf.__binProdEqOnRetP', binProdEqOnRetPTy, binProdEqOnRetPProof);
  g = declareTheorem(g, 'Sheaf.__binProdRightInv', binProdRightInvTy, binProdRightInvProof);
  if (globals.size === 0) {
    cachedDefaultSheafGlobals = g;
  }
  return g;
}

export function installSitesAndSheafification(env: ElabEnv): ElabEnv {
  const defCore = (fullName: string, ty: Term, body: Term): void => {
    const nextG = declareDef(env.globals, fullName, ty, body);
    env.commitVerifiedDecl(nextG, {
      fullName,
      kind: 'def',
      binders: [],
      typeTerm: ty,
      valueTerm: body,
    });
  };
  const thmCore = (fullName: string, ty: Term, proof: Term): void => {
    const nextG = declareTheorem(env.globals, fullName, ty, proof);
    env.commitVerifiedDecl(nextG, {
      fullName,
      kind: 'theorem',
      binders: [],
      typeTerm: ty,
      valueTerm: proof,
    });
  };

  if (!env.tryGetDeclExact('Sheaf.Sieve')) {
    defCore('Sheaf.Sieve', sieveFnTy, sieveDefFn);
    defCore('Sheaf.pullbackSieve', pbSieveFnTy, pullbackSieveDefFn);
    defCore('Sheaf.SiteCovData', siteCovDataFnTy, siteCovDataDefFn);
    defCore('Sheaf.Match', pshMatchFnTy, pshMatchDefFn);
    thmCore('Sheaf.__matchLawIsProp', matchLawIsPropFnTy, pshMatchLawIsPropDefFn);
    defCore('Sheaf.IsSheaf', isSheafFnTy, isSheafDefFn);
    defCore('Sheaf.PshHom', pshHomFnTy, pshHomDefFn);
    thmCore('Sheaf.__pshHomLawIsProp', pshHomLawIsPropFnTy, pshHomLawIsPropDefFn);
    thmCore('Sheaf.__pshHomCompNat', pshHomCompNatGlobalTy, pshHomCompNatGlobalProof);
    defCore('Sheaf.__pshHomComp', pshHomCompGlobalTy, pshHomCompGlobalDefFn);
    thmCore('Sheaf.pullback_sieve_id', pullbackSieveIdTy, pullbackSieveIdProof);
    thmCore('Sheaf.pullback_sieve_comp', pullbackSieveCompTy, pullbackSieveCompProof);
    thmCore('Sheaf.member_pullback_is_maximal', memberPullbackIsMaximalTy, memberPullbackIsMaximalProof);
    thmCore(
      'Sheaf.sheafify_locality_pointwise',
      sheafifyLocalityPointwiseTy,
      sheafifyLocalityPointwiseProof,
    );
    // IsSheaf includes the chosen gluing function. The recursor
    // consumes that function even when its two laws are opaque.
    defCore('Sheaf.sheafify_is_sheaf', sheafifyIsSheafTy, sheafifyIsSheafProof);
    thmCore('Sheaf.sheafify_universal_equiv', sheafifyUniversalEquivTy, sheafifyUniversalEquivProof);
    thmCore('Sheaf.__isPropIsSet', isPropIsSetGlobalTy, isPropIsSetGlobalProof);
    thmCore('Sheaf.__piOfSetIsSet', piOfSetIsSetGlobalTy, piOfSetIsSetGlobalProof);
    thmCore('Sheaf.__sigmaOfSetIsSet', sigmaOfSetIsSetGlobalTy, sigmaOfSetIsSetGlobalProof);
    thmCore('Sheaf.__prodOfSetIsSet', prodOfSetIsSetGlobalTy, prodOfSetIsSetGlobalProof);
    thmCore('Sheaf.__pshExpLawIsProp', pshExpLawIsPropGlobalTy, pshExpLawIsPropGlobalProof);
    thmCore('Sheaf.__pshExpIsSet', pshExpIsSetGlobalTy, pshExpIsSetGlobalProof);
    thmCore('Sheaf.__pshExpBuildMYLaw', pshExpBuildMYLawTy, pshExpBuildMYLawProof);
    thmCore('Sheaf.__pshExpAmalgLaw', pshExpAmalgLawTy, pshExpAmalgLawProof);
    thmCore('Sheaf.__pshCurryInnerLaw', pshCurryInnerLawGlobalTy, pshCurryInnerLawGlobalProof);
    thmCore('Sheaf.__pshCurryNat', pshCurryNatGlobalTy, pshCurryNatGlobalProof);
    defCore('Sheaf.__pshCurryHom', pshCurryHomGlobalTy, pshCurryHomGlobalDefFn);
    thmCore('Sheaf.__pshUncurryNat', pshUncurryNatGlobalTy, pshUncurryNatGlobalProof);
    defCore('Sheaf.__pshUncurryHom', pshUncurryHomGlobalTy, pshUncurryHomGlobalDefFn);
    thmCore('Sheaf.sheafify_idempotent_equiv', sheafifyIdempotentEquivTy, sheafifyIdempotentEquivProof);
    defCore('Sheaf.psh_prod_is_sheaf', pshProdIsSheafTy, pshProdIsSheafProof);
    defCore('Sheaf.psh_exp_is_sheaf', pshExpIsSheafTy, pshExpIsSheafProof);
    defCore('Sheaf.__binProdToHom', binProdToHomTy, binProdToHomDefFn);
    defCore('Sheaf.__binProdFromHom', binProdFromHomTy, binProdFromHomDefFn);
    thmCore('Sheaf.__binProdLeftInv', binProdLeftInvTy, binProdLeftInvProof);
    thmCore('Sheaf.__binProdEqOnRetP', binProdEqOnRetPTy, binProdEqOnRetPProof);
    thmCore('Sheaf.__binProdRightInv', binProdRightInvTy, binProdRightInvProof);
    thmCore(
      'Sheaf.sheafify_preserves_binary_prod',
      sheafifyPreservesBinaryProdTy,
      sheafifyPreservesBinaryProdProof,
    );
    thmCore('Sheaf.sheafify_preserves_terminal', sheafifyPreservesTerminalTy, sheafifyPreservesTerminalProof);
    thmCore(
      'Sheaf.non_degenerate_empty_sheafify_consistent',
      nonDegenerateEmptySheafifyConsistentTy,
      nonDegenerateEmptySheafifyConsistentProof,
    );
    thmCore(
      'Sheaf.degenerate_empty_cover_collapses_to_unit',
      degenerateEmptyCoverCollapsesToUnitTy,
      degenerateEmptyCoverCollapsesToUnitProof,
    );
  }
  return env;
}
