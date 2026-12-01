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

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  eqAp,
  eqG,
  eqSym,
  fstG,
  lamG,
  pairG,
  pairNonDepG,
  piG,
  prodG,
  sigmaG,
  sndG,
} from '../../prebuilt/types/builders';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  additiveCatG,
  cat1Assoc,
  cat1Comp,
  cat1Hom,
  cat1Id,
  cat1Obj,
  eqChain,
  iso1G,
  preCat,
  preCompZeroLeft,
  preCompZeroRight,
  preZeroMor,
  preadditiveCatG,
  projAt,
} from './cat1_additive';

// ============================================================================
// 1. Kernel & Cokernel Universal Structures in any `PreadditiveCat`
// ============================================================================

export function kernelDataG(P: Term, A: Term, B: Term, f: Term): Term {
  const C = preCat(P);
  const Obj = cat1Obj(C);
  return sigmaG('kerObj', Obj, (K) =>
    sigmaG('incl', cat1Hom(C, K, A), (incl) =>
      sigmaG('ann', eqG(cat1Hom(C, K, B), cat1Comp(C, K, A, B, f, incl), preZeroMor(P, K, B)), () =>
        sigmaG(
          'lift',
          piG('T', Obj, (T) =>
            piG('u', cat1Hom(C, T, A), (u) =>
              arrG(
                eqG(cat1Hom(C, T, B), cat1Comp(C, T, A, B, f, u), preZeroMor(P, T, B)),
                cat1Hom(C, T, K),
              ),
            ),
          ),
          (lift) =>
            prodG(
              piG('T', Obj, (T) =>
                piG('u', cat1Hom(C, T, A), (u) =>
                  piG(
                    'h',
                    eqG(cat1Hom(C, T, B), cat1Comp(C, T, A, B, f, u), preZeroMor(P, T, B)),
                    (h) =>
                      eqG(
                        cat1Hom(C, T, A),
                        cat1Comp(C, T, K, A, incl, appG(lift, T, u, h)),
                        u,
                      ),
                  ),
                ),
              ),
              piG('T', Obj, (T) =>
                piG('u', cat1Hom(C, T, A), (u) =>
                  piG(
                    'h',
                    eqG(cat1Hom(C, T, B), cat1Comp(C, T, A, B, f, u), preZeroMor(P, T, B)),
                    (h) =>
                      piG('w', cat1Hom(C, T, K), (w) =>
                        arrG(
                          eqG(cat1Hom(C, T, A), cat1Comp(C, T, K, A, incl, w), u),
                          eqG(cat1Hom(C, T, K), w, appG(lift, T, u, h)),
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
}

export const kerObj = (kd: Term): Term => projAt(kd, 0, 6);
export const kerIncl = (kd: Term): Term => projAt(kd, 1, 6);
export const kerAnn = (kd: Term): Term => projAt(kd, 2, 6);
export const kerLift = (kd: Term, T: Term, u: Term, h: Term): Term =>
  appG(projAt(kd, 3, 6), T, u, h);
export const kerLiftFac = (kd: Term, T: Term, u: Term, h: Term): Term =>
  appG(projAt(kd, 4, 6), T, u, h);
export const kerLiftUniq = (kd: Term, T: Term, u: Term, h: Term, w: Term, eqW: Term): Term =>
  appG(projAt(kd, 5, 6), T, u, h, w, eqW);

export function cokernelDataG(P: Term, A: Term, B: Term, f: Term): Term {
  const C = preCat(P);
  const Obj = cat1Obj(C);
  return sigmaG('cokerObj', Obj, (Q) =>
    sigmaG('proj', cat1Hom(C, B, Q), (proj) =>
      sigmaG('ann', eqG(cat1Hom(C, A, Q), cat1Comp(C, A, B, Q, proj, f), preZeroMor(P, A, Q)), () =>
        sigmaG(
          'desc',
          piG('T', Obj, (T) =>
            piG('v', cat1Hom(C, B, T), (v) =>
              arrG(
                eqG(cat1Hom(C, A, T), cat1Comp(C, A, B, T, v, f), preZeroMor(P, A, T)),
                cat1Hom(C, Q, T),
              ),
            ),
          ),
          (desc) =>
            prodG(
              piG('T', Obj, (T) =>
                piG('v', cat1Hom(C, B, T), (v) =>
                  piG(
                    'h',
                    eqG(cat1Hom(C, A, T), cat1Comp(C, A, B, T, v, f), preZeroMor(P, A, T)),
                    (h) =>
                      eqG(
                        cat1Hom(C, B, T),
                        cat1Comp(C, B, Q, T, appG(desc, T, v, h), proj),
                        v,
                      ),
                  ),
                ),
              ),
              piG('T', Obj, (T) =>
                piG('v', cat1Hom(C, B, T), (v) =>
                  piG(
                    'h',
                    eqG(cat1Hom(C, A, T), cat1Comp(C, A, B, T, v, f), preZeroMor(P, A, T)),
                    (h) =>
                      piG('w', cat1Hom(C, Q, T), (w) =>
                        arrG(
                          eqG(cat1Hom(C, B, T), cat1Comp(C, B, Q, T, w, proj), v),
                          eqG(cat1Hom(C, Q, T), w, appG(desc, T, v, h)),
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
}

export const cokerObj = (cd: Term): Term => projAt(cd, 0, 6);
export const cokerProj = (cd: Term): Term => projAt(cd, 1, 6);
export const cokerAnn = (cd: Term): Term => projAt(cd, 2, 6);
export const cokerDesc = (cd: Term, T: Term, v: Term, h: Term): Term =>
  appG(projAt(cd, 3, 6), T, v, h);
export const cokerDescFac = (cd: Term, T: Term, v: Term, h: Term): Term =>
  appG(projAt(cd, 4, 6), T, v, h);
export const cokerDescUniq = (cd: Term, T: Term, v: Term, h: Term, w: Term, eqW: Term): Term =>
  appG(projAt(cd, 5, 6), T, v, h, w, eqW);

// ============================================================================
// 2. Proved Categorical Monicness of Kernels & Epicness of Cokernels (`0` Axioms)
// ============================================================================

export function proveKernelInclMonic(
  P: Term,
  A: Term,
  B: Term,
  f: Term,
  kd: Term,
  T: Term,
  w1: Term,
  w2: Term,
  eqIncl: Term,
): Term {
  const C = preCat(P);
  const K = kerObj(kd);
  const incl = kerIncl(kd);
  const u = cat1Comp(C, T, K, A, incl, w1);
  const homTB = cat1Hom(C, T, B);
  const homKB = cat1Hom(C, K, B);
  const homTA = cat1Hom(C, T, A);
  const homTK = cat1Hom(C, T, K);

  // `f o (incl o w1) = (f o incl) o w1 = 0 o w1 = 0`!
  const fuZero = eqChain(homTB, [
    {
      lhs: cat1Comp(C, T, A, B, f, u),
      rhs: cat1Comp(C, T, K, B, cat1Comp(C, K, A, B, f, incl), w1),
      proof: cat1Assoc(C, T, K, A, B, f, incl, w1),
    },
    {
      lhs: cat1Comp(C, T, K, B, cat1Comp(C, K, A, B, f, incl), w1),
      rhs: cat1Comp(C, T, K, B, preZeroMor(P, K, B), w1),
      proof: eqAp(
        homKB,
        homTB,
        lamG('z', homKB, (z) => cat1Comp(C, T, K, B, z, w1)),
        cat1Comp(C, K, A, B, f, incl),
        preZeroMor(P, K, B),
        kerAnn(kd),
      ),
    },
    {
      lhs: cat1Comp(C, T, K, B, preZeroMor(P, K, B), w1),
      rhs: preZeroMor(P, T, B),
      proof: preCompZeroRight(P, T, K, B, w1),
    },
  ]);

  const w1EqLift = kerLiftUniq(kd, T, u, fuZero, w1, { tag: 'refl', ty: homTA, val: u });
  const w2EqLift = kerLiftUniq(
    kd,
    T,
    u,
    fuZero,
    w2,
    eqSym(homTA, u, cat1Comp(C, T, K, A, incl, w2), eqIncl),
  );
  const lft = kerLift(kd, T, u, fuZero);
  return eqChain(homTK, [
    { lhs: w1, rhs: lft, proof: w1EqLift },
    { lhs: lft, rhs: w2, proof: eqSym(homTK, w2, lft, w2EqLift) },
  ]);
}

export const kernelInclMonicTy: Term = piG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return piG('A', cat1Obj(C), (A) =>
    piG('B', cat1Obj(C), (B) =>
      piG('f', cat1Hom(C, A, B), (f) =>
        piG('kd', kernelDataG(P, A, B, f), (kd) => {
          const K = kerObj(kd);
          const incl = kerIncl(kd);
          return piG('T', cat1Obj(C), (T) =>
            piG('w1', cat1Hom(C, T, K), (w1) =>
              piG('w2', cat1Hom(C, T, K), (w2) =>
                arrG(
                  eqG(
                    cat1Hom(C, T, A),
                    cat1Comp(C, T, K, A, incl, w1),
                    cat1Comp(C, T, K, A, incl, w2),
                  ),
                  eqG(cat1Hom(C, T, K), w1, w2),
                ),
              ),
            ),
          );
        }),
      ),
    ),
  );
});

export const kernelInclMonicProof: Term = lamG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return lamG('A', cat1Obj(C), (A) =>
    lamG('B', cat1Obj(C), (B) =>
      lamG('f', cat1Hom(C, A, B), (f) =>
        lamG('kd', kernelDataG(P, A, B, f), (kd) => {
          const K = kerObj(kd);
          const incl = kerIncl(kd);
          return lamG('T', cat1Obj(C), (T) =>
            lamG('w1', cat1Hom(C, T, K), (w1) =>
              lamG('w2', cat1Hom(C, T, K), (w2) =>
                lamG(
                  'eqIncl',
                  eqG(
                    cat1Hom(C, T, A),
                    cat1Comp(C, T, K, A, incl, w1),
                    cat1Comp(C, T, K, A, incl, w2),
                  ),
                  (eqIncl) => proveKernelInclMonic(P, A, B, f, kd, T, w1, w2, eqIncl),
                ),
              ),
            ),
          );
        }),
      ),
    ),
  );
});

export function proveCokernelProjEpic(
  P: Term,
  A: Term,
  B: Term,
  f: Term,
  cd: Term,
  T: Term,
  w1: Term,
  w2: Term,
  eqProj: Term,
): Term {
  const C = preCat(P);
  const Q = cokerObj(cd);
  const proj = cokerProj(cd);
  const v = cat1Comp(C, B, Q, T, w1, proj);
  const homAT = cat1Hom(C, A, T);
  const homAQ = cat1Hom(C, A, Q);
  const homBT = cat1Hom(C, B, T);
  const homQT = cat1Hom(C, Q, T);

  // `(w1 o proj) o f = w1 o (proj o f) = w1 o 0 = 0`!
  const vfZero = eqChain(homAT, [
    {
      lhs: cat1Comp(C, A, B, T, v, f),
      rhs: cat1Comp(C, A, Q, T, w1, cat1Comp(C, A, B, Q, proj, f)),
      proof: eqSym(
        homAT,
        cat1Comp(C, A, Q, T, w1, cat1Comp(C, A, B, Q, proj, f)),
        cat1Comp(C, A, B, T, v, f),
        cat1Assoc(C, A, B, Q, T, w1, proj, f),
      ),
    },
    {
      lhs: cat1Comp(C, A, Q, T, w1, cat1Comp(C, A, B, Q, proj, f)),
      rhs: cat1Comp(C, A, Q, T, w1, preZeroMor(P, A, Q)),
      proof: eqAp(
        homAQ,
        homAT,
        lamG('z', homAQ, (z) => cat1Comp(C, A, Q, T, w1, z)),
        cat1Comp(C, A, B, Q, proj, f),
        preZeroMor(P, A, Q),
        cokerAnn(cd),
      ),
    },
    {
      lhs: cat1Comp(C, A, Q, T, w1, preZeroMor(P, A, Q)),
      rhs: preZeroMor(P, A, T),
      proof: preCompZeroLeft(P, A, Q, T, w1),
    },
  ]);

  const w1EqDesc = cokerDescUniq(cd, T, v, vfZero, w1, { tag: 'refl', ty: homBT, val: v });
  const w2EqDesc = cokerDescUniq(
    cd,
    T,
    v,
    vfZero,
    w2,
    eqSym(homBT, v, cat1Comp(C, B, Q, T, w2, proj), eqProj),
  );
  const dsc = cokerDesc(cd, T, v, vfZero);
  return eqChain(homQT, [
    { lhs: w1, rhs: dsc, proof: w1EqDesc },
    { lhs: dsc, rhs: w2, proof: eqSym(homQT, w2, dsc, w2EqDesc) },
  ]);
}

export const cokernelProjEpicTy: Term = piG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return piG('A', cat1Obj(C), (A) =>
    piG('B', cat1Obj(C), (B) =>
      piG('f', cat1Hom(C, A, B), (f) =>
        piG('cd', cokernelDataG(P, A, B, f), (cd) => {
          const Q = cokerObj(cd);
          const proj = cokerProj(cd);
          return piG('T', cat1Obj(C), (T) =>
            piG('w1', cat1Hom(C, Q, T), (w1) =>
              piG('w2', cat1Hom(C, Q, T), (w2) =>
                arrG(
                  eqG(
                    cat1Hom(C, B, T),
                    cat1Comp(C, B, Q, T, w1, proj),
                    cat1Comp(C, B, Q, T, w2, proj),
                  ),
                  eqG(cat1Hom(C, Q, T), w1, w2),
                ),
              ),
            ),
          );
        }),
      ),
    ),
  );
});

export const cokernelProjEpicProof: Term = lamG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return lamG('A', cat1Obj(C), (A) =>
    lamG('B', cat1Obj(C), (B) =>
      lamG('f', cat1Hom(C, A, B), (f) =>
        lamG('cd', cokernelDataG(P, A, B, f), (cd) => {
          const Q = cokerObj(cd);
          const proj = cokerProj(cd);
          return lamG('T', cat1Obj(C), (T) =>
            lamG('w1', cat1Hom(C, Q, T), (w1) =>
              lamG('w2', cat1Hom(C, Q, T), (w2) =>
                lamG(
                  'eqProj',
                  eqG(
                    cat1Hom(C, B, T),
                    cat1Comp(C, B, Q, T, w1, proj),
                    cat1Comp(C, B, Q, T, w2, proj),
                  ),
                  (eqProj) => proveCokernelProjEpic(P, A, B, f, cd, T, w1, w2, eqProj),
                ),
              ),
            ),
          );
        }),
      ),
    ),
  );
});

// ============================================================================
// 3. Whole Arrow-Category Adjunction Bijections (`J ⊣ K` & `Q ⊣ I`)
// ============================================================================

/**
 * Arrow-cone `Hom_Arrow(J(T), (A, B, f))` := `Σ (u : Hom(T, A)), f o u = 0`
 * (since the bottom leg `0 -> B` is uniquely `0`!).
 * Proves the whole `J ⊣ K` adjunction bijection:
 *   `to : (Σ u : Hom(T, A), f o u = 0) -> Hom(T, K(f))`
 *   `from : Hom(T, K(f)) -> (Σ u : Hom(T, A), f o u = 0)`
 *   with `fst(from(to(u, h))) = u` and `to(from(w)) = w`!
 */
export function kernelConeG(P: Term, A: Term, B: Term, f: Term, T: Term): Term {
  const C = preCat(P);
  return sigmaG('u', cat1Hom(C, T, A), (u) =>
    eqG(cat1Hom(C, T, B), cat1Comp(C, T, A, B, f, u), preZeroMor(P, T, B)),
  );
}

export const kernelAdjunctionUnivTy: Term = piG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return piG('A', cat1Obj(C), (A) =>
    piG('B', cat1Obj(C), (B) =>
      piG('f', cat1Hom(C, A, B), (f) =>
        piG('kd', kernelDataG(P, A, B, f), (kd) => {
          const K = kerObj(kd);
          return piG('T', cat1Obj(C), (T) => {
            const coneTy = kernelConeG(P, A, B, f, T);
            const homTK = cat1Hom(C, T, K);
            return sigmaG('to', arrG(coneTy, homTK), (to) =>
              sigmaG('from', arrG(homTK, coneTy), (from) =>
                prodG(
                  piG('c', coneTy, (c) =>
                    eqG(cat1Hom(C, T, A), fstG(appG(from, appG(to, c))), fstG(c)),
                  ),
                  piG('w', homTK, (w) => eqG(homTK, appG(to, appG(from, w)), w)),
                ),
              ),
            );
          });
        }),
      ),
    ),
  );
});

export const kernelAdjunctionUnivProof: Term = lamG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return lamG('A', cat1Obj(C), (A) =>
    lamG('B', cat1Obj(C), (B) =>
      lamG('f', cat1Hom(C, A, B), (f) =>
        lamG('kd', kernelDataG(P, A, B, f), (kd) => {
          const K = kerObj(kd);
          const incl = kerIncl(kd);
          return lamG('T', cat1Obj(C), (T) => {
            const coneTy = kernelConeG(P, A, B, f, T);
            const homTK = cat1Hom(C, T, K);
            const homTA = cat1Hom(C, T, A);
            const homTB = cat1Hom(C, T, B);
            const homKB = cat1Hom(C, K, B);

            const toFn = lamG('c', coneTy, (c) => kerLift(kd, T, fstG(c), sndG(c)));
            const fromFn = lamG('w', homTK, (w) => {
              const u = cat1Comp(C, T, K, A, incl, w);
              const annProof = eqChain(homTB, [
                {
                  lhs: cat1Comp(C, T, A, B, f, u),
                  rhs: cat1Comp(C, T, K, B, cat1Comp(C, K, A, B, f, incl), w),
                  proof: cat1Assoc(C, T, K, A, B, f, incl, w),
                },
                {
                  lhs: cat1Comp(C, T, K, B, cat1Comp(C, K, A, B, f, incl), w),
                  rhs: cat1Comp(C, T, K, B, preZeroMor(P, K, B), w),
                  proof: eqAp(
                    homKB,
                    homTB,
                    lamG('z', homKB, (z) => cat1Comp(C, T, K, B, z, w)),
                    cat1Comp(C, K, A, B, f, incl),
                    preZeroMor(P, K, B),
                    kerAnn(kd),
                  ),
                },
                {
                  lhs: cat1Comp(C, T, K, B, preZeroMor(P, K, B), w),
                  rhs: preZeroMor(P, T, B),
                  proof: preCompZeroRight(P, T, K, B, w),
                },
              ]);
              return pairG(
                'u',
                homTA,
                (u0) => eqG(homTB, cat1Comp(C, T, A, B, f, u0), preZeroMor(P, T, B)),
                u,
                annProof,
              );
            });

            const retr = lamG('c', coneTy, (c) => kerLiftFac(kd, T, fstG(c), sndG(c)));
            const sect = lamG('w', homTK, (w) => {
              const fw = appG(fromFn, w);
              return eqSym(
                homTK,
                w,
                appG(toFn, fw),
                kerLiftUniq(kd, T, fstG(fw), sndG(fw), w, {
                  tag: 'refl',
                  ty: homTA,
                  val: fstG(fw),
                }),
              );
            });

            return pairG(
              'to',
              arrG(coneTy, homTK),
              (to) =>
                sigmaG('from', arrG(homTK, coneTy), (fr) =>
                  prodG(
                    piG('c', coneTy, (c) => eqG(homTA, fstG(appG(fr, appG(to, c))), fstG(c))),
                    piG('w', homTK, (w) => eqG(homTK, appG(to, appG(fr, w)), w)),
                  ),
                ),
              toFn,
              pairG(
                'from',
                arrG(homTK, coneTy),
                (fr) =>
                  prodG(
                    piG('c', coneTy, (c) => eqG(homTA, fstG(appG(fr, appG(toFn, c))), fstG(c))),
                    piG('w', homTK, (w) => eqG(homTK, appG(toFn, appG(fr, w)), w)),
                  ),
                fromFn,
                pairNonDepG(
                  piG('c', coneTy, (c) => eqG(homTA, fstG(appG(fromFn, appG(toFn, c))), fstG(c))),
                  piG('w', homTK, (w) => eqG(homTK, appG(toFn, appG(fromFn, w)), w)),
                  retr,
                  sect,
                ),
              ),
            );
          });
        }),
      ),
    ),
  );
});

/** Dual `Q ⊣ I` Cokernel Adjunction Universal Bijection (`Hom(Q(f), T) ≃ Σ v : Hom(B, T), v o f = 0`). */
export function cokernelCoconeG(P: Term, A: Term, B: Term, f: Term, T: Term): Term {
  const C = preCat(P);
  return sigmaG('v', cat1Hom(C, B, T), (v) =>
    eqG(cat1Hom(C, A, T), cat1Comp(C, A, B, T, v, f), preZeroMor(P, A, T)),
  );
}

export const cokernelAdjunctionUnivTy: Term = piG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return piG('A', cat1Obj(C), (A) =>
    piG('B', cat1Obj(C), (B) =>
      piG('f', cat1Hom(C, A, B), (f) =>
        piG('cd', cokernelDataG(P, A, B, f), (cd) => {
          const Q = cokerObj(cd);
          return piG('T', cat1Obj(C), (T) => {
            const coconeTy = cokernelCoconeG(P, A, B, f, T);
            const homQT = cat1Hom(C, Q, T);
            return sigmaG('to', arrG(coconeTy, homQT), (to) =>
              sigmaG('from', arrG(homQT, coconeTy), (from) =>
                prodG(
                  piG('c', coconeTy, (c) =>
                    eqG(cat1Hom(C, B, T), fstG(appG(from, appG(to, c))), fstG(c)),
                  ),
                  piG('w', homQT, (w) => eqG(homQT, appG(to, appG(from, w)), w)),
                ),
              ),
            );
          });
        }),
      ),
    ),
  );
});

export const cokernelAdjunctionUnivProof: Term = lamG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return lamG('A', cat1Obj(C), (A) =>
    lamG('B', cat1Obj(C), (B) =>
      lamG('f', cat1Hom(C, A, B), (f) =>
        lamG('cd', cokernelDataG(P, A, B, f), (cd) => {
          const Q = cokerObj(cd);
          const proj = cokerProj(cd);
          return lamG('T', cat1Obj(C), (T) => {
            const coconeTy = cokernelCoconeG(P, A, B, f, T);
            const homQT = cat1Hom(C, Q, T);
            const homBT = cat1Hom(C, B, T);
            const homAT = cat1Hom(C, A, T);
            const homAQ = cat1Hom(C, A, Q);

            const toFn = lamG('c', coconeTy, (c) => cokerDesc(cd, T, fstG(c), sndG(c)));
            const fromFn = lamG('w', homQT, (w) => {
              const v = cat1Comp(C, B, Q, T, w, proj);
              const annProof = eqChain(homAT, [
                {
                  lhs: cat1Comp(C, A, B, T, v, f),
                  rhs: cat1Comp(C, A, Q, T, w, cat1Comp(C, A, B, Q, proj, f)),
                  proof: eqSym(
                    homAT,
                    cat1Comp(C, A, Q, T, w, cat1Comp(C, A, B, Q, proj, f)),
                    cat1Comp(C, A, B, T, v, f),
                    cat1Assoc(C, A, B, Q, T, w, proj, f),
                  ),
                },
                {
                  lhs: cat1Comp(C, A, Q, T, w, cat1Comp(C, A, B, Q, proj, f)),
                  rhs: cat1Comp(C, A, Q, T, w, preZeroMor(P, A, Q)),
                  proof: eqAp(
                    homAQ,
                    homAT,
                    lamG('z', homAQ, (z) => cat1Comp(C, A, Q, T, w, z)),
                    cat1Comp(C, A, B, Q, proj, f),
                    preZeroMor(P, A, Q),
                    cokerAnn(cd),
                  ),
                },
                {
                  lhs: cat1Comp(C, A, Q, T, w, preZeroMor(P, A, Q)),
                  rhs: preZeroMor(P, A, T),
                  proof: preCompZeroLeft(P, A, Q, T, w),
                },
              ]);
              return pairG(
                'v',
                homBT,
                (v0) => eqG(homAT, cat1Comp(C, A, B, T, v0, f), preZeroMor(P, A, T)),
                v,
                annProof,
              );
            });

            const retr = lamG('c', coconeTy, (c) => cokerDescFac(cd, T, fstG(c), sndG(c)));
            const sect = lamG('w', homQT, (w) => {
              const fw = appG(fromFn, w);
              return eqSym(
                homQT,
                w,
                appG(toFn, fw),
                cokerDescUniq(cd, T, fstG(fw), sndG(fw), w, {
                  tag: 'refl',
                  ty: homBT,
                  val: fstG(fw),
                }),
              );
            });

            return pairG(
              'to',
              arrG(coconeTy, homQT),
              (to) =>
                sigmaG('from', arrG(homQT, coconeTy), (fr) =>
                  prodG(
                    piG('c', coconeTy, (c) => eqG(homBT, fstG(appG(fr, appG(to, c))), fstG(c))),
                    piG('w', homQT, (w) => eqG(homQT, appG(to, appG(fr, w)), w)),
                  ),
                ),
              toFn,
              pairG(
                'from',
                arrG(homQT, coconeTy),
                (fr) =>
                  prodG(
                    piG('c', coconeTy, (c) => eqG(homBT, fstG(appG(fr, appG(toFn, c))), fstG(c))),
                    piG('w', homQT, (w) => eqG(homQT, appG(toFn, appG(fr, w)), w)),
                  ),
                fromFn,
                pairNonDepG(
                  piG('c', coconeTy, (c) => eqG(homBT, fstG(appG(fromFn, appG(toFn, c))), fstG(c))),
                  piG('w', homQT, (w) => eqG(homQT, appG(toFn, appG(fromFn, w)), w)),
                  retr,
                  sect,
                ),
              ),
            );
          });
        }),
      ),
    ),
  );
});

// ============================================================================
// 4. Derived `Coim(f) -> Im(f)` Canonical Comparison & Factorization + `AbelianCat`
// ============================================================================

/**
 * Construct the canonical comparison morphism `c(f) : Coim(f) -> Im(f)` purely
 * categorically from:
 *   - `kerF : KernelData(P, A, B, f)` (`K = kerObj(kerF)`, `kappa : K -> A`)
 *   - `cokerF : CokernelData(P, A, B, f)` (`Q = cokerObj(cokerF)`, `pi : B -> Q`)
 *   - `coimF : CokernelData(P, K, A, kappa)` (`Coim = cokerObj(coimF)`, `coimProj : A -> Coim`)
 *   - `imF : KernelData(P, B, Q, pi)` (`Im = kerObj(imF)`, `imIncl : Im -> B`)
 * and prove `imIncl o (c(f) o coimProj) = f`!
 */
export function buildCoimToImComparison(
  P: Term,
  A: Term,
  B: Term,
  f: Term,
  kerF: Term,
  cokerF: Term,
  coimF: Term,
  imF: Term,
): { readonly map: Term; readonly factorizationProof: Term } {
  const C = preCat(P);
  const K = kerObj(kerF);
  const kappa = kerIncl(kerF);
  const Q = cokerObj(cokerF);
  const pi = cokerProj(cokerF);
  const Coim = cokerObj(coimF);
  const coimProj = cokerProj(coimF);
  const Im = kerObj(imF);
  const imIncl = kerIncl(imF);

  // 1. Since `pi o f = 0` (`cokerAnn(cokerF)`), lift `f : A -> B` into `Im = ker(pi)`!
  const fTilde = kerLift(imF, A, f, cokerAnn(cokerF));
  const fTildeFac = kerLiftFac(imF, A, f, cokerAnn(cokerF)); // `imIncl o fTilde = f`

  // 2. Show `fTilde o kappa = 0 : Hom(K, Im)` by cancelling monic `imIncl`:
  //    `imIncl o (fTilde o kappa) = (imIncl o fTilde) o kappa = f o kappa = 0 = imIncl o 0`!
  const homKB = cat1Hom(C, K, B);
  const homAB = cat1Hom(C, A, B);
  const imInclCompEq = eqChain(homKB, [
    {
      lhs: cat1Comp(C, K, Im, B, imIncl, cat1Comp(C, K, A, Im, fTilde, kappa)),
      rhs: cat1Comp(C, K, A, B, cat1Comp(C, A, Im, B, imIncl, fTilde), kappa),
      proof: cat1Assoc(C, K, A, Im, B, imIncl, fTilde, kappa),
    },
    {
      lhs: cat1Comp(C, K, A, B, cat1Comp(C, A, Im, B, imIncl, fTilde), kappa),
      rhs: cat1Comp(C, K, A, B, f, kappa),
      proof: eqAp(
        homAB,
        homKB,
        lamG('u', homAB, (u) => cat1Comp(C, K, A, B, u, kappa)),
        cat1Comp(C, A, Im, B, imIncl, fTilde),
        f,
        fTildeFac,
      ),
    },
    {
      lhs: cat1Comp(C, K, A, B, f, kappa),
      rhs: preZeroMor(P, K, B),
      proof: kerAnn(kerF),
    },
    {
      lhs: preZeroMor(P, K, B),
      rhs: cat1Comp(C, K, Im, B, imIncl, preZeroMor(P, K, Im)),
      proof: eqSym(
        homKB,
        cat1Comp(C, K, Im, B, imIncl, preZeroMor(P, K, Im)),
        preZeroMor(P, K, B),
        preCompZeroLeft(P, K, Im, B, imIncl),
      ),
    },
  ]);

  const fTildeKappaZero = proveKernelInclMonic(
    P,
    B,
    Q,
    pi,
    imF,
    K,
    cat1Comp(C, K, A, Im, fTilde, kappa),
    preZeroMor(P, K, Im),
    imInclCompEq,
  );

  // 3. Descend `fTilde : A -> Im` along `coimProj : A -> Coim`!
  const compMap = cokerDesc(coimF, Im, fTilde, fTildeKappaZero);
  const descFac = cokerDescFac(coimF, Im, fTilde, fTildeKappaZero); // `compMap o coimProj = fTilde`

  // 4. Prove `imIncl o (compMap o coimProj) = imIncl o fTilde = f`!
  const homAIm = cat1Hom(C, A, Im);
  const factorizationProof = eqChain(homAB, [
    {
      lhs: cat1Comp(C, A, Im, B, imIncl, cat1Comp(C, A, Coim, Im, compMap, coimProj)),
      rhs: cat1Comp(C, A, Im, B, imIncl, fTilde),
      proof: eqAp(
        homAIm,
        homAB,
        lamG('u', homAIm, (u) => cat1Comp(C, A, Im, B, imIncl, u)),
        cat1Comp(C, A, Coim, Im, compMap, coimProj),
        fTilde,
        descFac,
      ),
    },
    {
      lhs: cat1Comp(C, A, Im, B, imIncl, fTilde),
      rhs: f,
      proof: fTildeFac,
    },
  ]);

  return { map: compMap, factorizationProof };
}

export const coimToImFactorizationTy: Term = piG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return piG('A', cat1Obj(C), (A) =>
    piG('B', cat1Obj(C), (B) =>
      piG('f', cat1Hom(C, A, B), (f) =>
        piG('kerF', kernelDataG(P, A, B, f), (kerF) =>
          piG('cokerF', cokernelDataG(P, A, B, f), (cokerF) =>
            piG(
              'coimF',
              cokernelDataG(P, kerObj(kerF), A, kerIncl(kerF)),
              (coimF) =>
                piG(
                  'imF',
                  kernelDataG(P, B, cokerObj(cokerF), cokerProj(cokerF)),
                  (imF) => {
                    const { map } = buildCoimToImComparison(
                      P,
                      A,
                      B,
                      f,
                      kerF,
                      cokerF,
                      coimF,
                      imF,
                    );
                    return eqG(
                      cat1Hom(C, A, B),
                      cat1Comp(
                        C,
                        A,
                        kerObj(imF),
                        B,
                        kerIncl(imF),
                        cat1Comp(C, A, cokerObj(coimF), kerObj(imF), map, cokerProj(coimF)),
                      ),
                      f,
                    );
                  },
                ),
            ),
          ),
        ),
      ),
    ),
  );
});

export const coimToImFactorizationProof: Term = lamG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return lamG('A', cat1Obj(C), (A) =>
    lamG('B', cat1Obj(C), (B) =>
      lamG('f', cat1Hom(C, A, B), (f) =>
        lamG('kerF', kernelDataG(P, A, B, f), (kerF) =>
          lamG('cokerF', cokernelDataG(P, A, B, f), (cokerF) =>
            lamG('coimF', cokernelDataG(P, kerObj(kerF), A, kerIncl(kerF)), (coimF) =>
              lamG('imF', kernelDataG(P, B, cokerObj(cokerF), cokerProj(cokerF)), (imF) => {
                const { factorizationProof } = buildCoimToImComparison(
                  P,
                  A,
                  B,
                  f,
                  kerF,
                  cokerF,
                  coimF,
                  imF,
                );
                return factorizationProof;
              }),
            ),
          ),
        ),
      ),
    ),
  );
});

/**
 * `AbelianCat : Grpd 1`:
 * An `AdditiveCat` equipped with all kernels, all cokernels, and canonical isomorphism
 * `Coim(f) ≃ Im(f)` (`coimToImIso`).
 */
export const abelianCatG: Term = sigmaG('addCat', additiveCatG, (Add) => {
  const P = fstG(Add);
  const C = preCat(P);
  const Obj = cat1Obj(C);
  return sigmaG(
    'kernels',
    piG('A', Obj, (A) => piG('B', Obj, (B) => piG('f', cat1Hom(C, A, B), (f) => kernelDataG(P, A, B, f)))),
    (kernels) =>
      sigmaG(
        'cokernels',
        piG('A', Obj, (A) => piG('B', Obj, (B) => piG('f', cat1Hom(C, A, B), (f) => cokernelDataG(P, A, B, f)))),
        (cokernels) =>
          piG('A', Obj, (A) =>
            piG('B', Obj, (B) =>
              piG('f', cat1Hom(C, A, B), (f) => {
                const kerF = appG(kernels, A, B, f);
                const cokerF = appG(cokernels, A, B, f);
                const coimF = appG(cokernels, kerObj(kerF), A, kerIncl(kerF));
                const imF = appG(kernels, B, cokerObj(cokerF), cokerProj(cokerF));
                return iso1G(C, cokerObj(coimF), kerObj(imF));
              }),
            ),
          ),
      ),
  );
});

// ============================================================================
// 5. `ElabEnv` Registration (`installAbelianAdjunctions`)
// ============================================================================

export function installAbelianAdjunctions(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('Kernel.incl_monic')) {
    elabTheorem(env, {
      name: 'Kernel.incl_monic',
      ty: E.core(kernelInclMonicTy),
      proof: E.core(kernelInclMonicProof),
    });
  }
  if (!env.tryGetDeclExact('Cokernel.proj_epic')) {
    elabTheorem(env, {
      name: 'Cokernel.proj_epic',
      ty: E.core(cokernelProjEpicTy),
      proof: E.core(cokernelProjEpicProof),
    });
  }
  if (!env.tryGetDeclExact('Kernel.adjunction_univ')) {
    elabTheorem(env, {
      name: 'Kernel.adjunction_univ',
      ty: E.core(kernelAdjunctionUnivTy),
      proof: E.core(kernelAdjunctionUnivProof),
    });
  }
  if (!env.tryGetDeclExact('Cokernel.adjunction_univ')) {
    elabTheorem(env, {
      name: 'Cokernel.adjunction_univ',
      ty: E.core(cokernelAdjunctionUnivTy),
      proof: E.core(cokernelAdjunctionUnivProof),
    });
  }
  if (!env.tryGetDeclExact('AbelianCat.coim_to_im_factorization')) {
    elabTheorem(env, {
      name: 'AbelianCat.coim_to_im_factorization',
      ty: E.core(coimToImFactorizationTy),
      proof: E.core(coimToImFactorizationProof),
    });
  }
  if (!env.tryGetDeclExact('AbelianCat')) {
    elabDef(env, {
      name: 'AbelianCat',
      ty: E.grpd(1),
      body: E.core(abelianCatG),
    });
  }
  return env;
}
