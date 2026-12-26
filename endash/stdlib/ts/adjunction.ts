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

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  cartCat,
  catCart,
  catVar,
  compCell,
  compFun,
  compProdFun,
  curryCartFun,
  dualCat,
  dualFun,
  dualTransf,
  eqAp,
  eqG,
  eqSym,
  eqTrans,
  fapp0,
  fappCell,
  fstFun,
  fstG,
  funTypeGrpd,
  homCat,
  idCell,
  idFun,
  idTransf,
  lamFun,
  lamG,
  lamTransf,
  objGrpd,
  opCat,
  pairG,
  pairNonDepG,
  piG,
  postwhiskerTransf,
  prewhiskerTransf,
  prodCat,
  prodG,
  prodPairFun,
  refl,
  sigmaG,
  sndFun,
  sndG,
  strictCatU,
  strictNatEq,
  tapp0,
  transfTypeGrpd,
  vcompTransf,
} from '../../prebuilt/types/builders';
import { DUAL_TOTAL_OP } from '../../prebuilt/types/duality';
import { E, ElabTerm } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { ProofState, T } from '../../prebuilt/types/elab/tactics';
import { mkInverseData, inverseDataG } from './equiv';

// ============================================================================
// 1. Transparent Došen `Adjunction(A, B, F, G)` Type & Projections
// ============================================================================

export function adjUnitTypeG(A: CatTerm, B: CatTerm, F: Term, G: Term): Term {
  return transfTypeGrpd('cart', A, A, idFun(A), compFun(A, B, A, G, F));
}

export function adjCounitTypeG(A: CatTerm, B: CatTerm, F: Term, G: Term): Term {
  return transfTypeGrpd('cart', B, B, compFun(B, A, B, F, G), idFun(B));
}

export function adjZigLawG(
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  unit: Term,
  counit: Term,
): Term {
  const GF = compFun(A, B, A, G, F);
  const FG = compFun(B, A, B, F, G);
  return piG('a', objGrpd(A), (a) => {
    const Fa = fapp0(A, B, F, a);
    const GF_a = fapp0(A, A, GF, a);
    const etaA = tapp0('cart', A, A, idFun(A), GF, unit, a);
    const F_etaA = fappCell(A, B, F, a, GF_a, etaA);
    const epsFa = tapp0('cart', B, B, FG, idFun(B), counit, Fa);
    return eqG(
      objGrpd(homCat(B, Fa, Fa)),
      compCell(B, Fa, fapp0(A, B, F, GF_a), Fa, epsFa, F_etaA),
      idCell(B, Fa),
    );
  });
}

export function adjZagLawG(
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  unit: Term,
  counit: Term,
): Term {
  const GF = compFun(A, B, A, G, F);
  const FG = compFun(B, A, B, F, G);
  return piG('b', objGrpd(B), (b) => {
    const Gb = fapp0(B, A, G, b);
    const FG_b = fapp0(B, B, FG, b);
    const etaGb = tapp0('cart', A, A, idFun(A), GF, unit, Gb);
    const epsB = tapp0('cart', B, B, FG, idFun(B), counit, b);
    const G_epsB = fappCell(B, A, G, FG_b, b, epsB);
    return eqG(
      objGrpd(homCat(A, Gb, Gb)),
      compCell(A, Gb, fapp0(B, A, G, FG_b), Gb, G_epsB, etaGb),
      idCell(A, Gb),
    );
  });
}

/**
 * `Adjunction(A, B, F, G)` :=
 *   `Σ (unit : id_A => G o F) (counit : F o G => id_B), Zig(unit, counit) × Zag(unit, counit)`
 */
export function adjunctionG(A: CatTerm, B: CatTerm, F: Term, G: Term): Term {
  const fgTy = prodG(funTypeGrpd(A, B), funTypeGrpd(B, A));
  const fgPair = pairNonDepG(funTypeGrpd(A, B), funTypeGrpd(B, A), F, G);
  const paramPin = eqG(fgTy, fgPair, fgPair);
  const uTy = adjUnitTypeG(A, B, F, G);
  const cTy = adjCounitTypeG(A, B, F, G);
  return prodG(
    paramPin,
    sigmaG('unit', uTy, (u) =>
      sigmaG('counit', cTy, (c) =>
        prodG(adjZigLawG(A, B, F, G, u, c), adjZagLawG(A, B, F, G, u, c)),
      ),
    ),
  );
}

export function mkAdjunction(
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  unit: Term,
  counit: Term,
  zig: Term,
  zag: Term,
): Term {
  const fgTy = prodG(funTypeGrpd(A, B), funTypeGrpd(B, A));
  const fgPair = pairNonDepG(funTypeGrpd(A, B), funTypeGrpd(B, A), F, G);
  const paramPin = eqG(fgTy, fgPair, fgPair);
  const uTy = adjUnitTypeG(A, B, F, G);
  const cTy = adjCounitTypeG(A, B, F, G);
  const zigTy = adjZigLawG(A, B, F, G, unit, counit);
  const zagTy = adjZagLawG(A, B, F, G, unit, counit);
  const inner = pairG(
    'counit',
    cTy,
    (c) => prodG(adjZigLawG(A, B, F, G, unit, c), adjZagLawG(A, B, F, G, unit, c)),
    counit,
    pairNonDepG(zigTy, zagTy, zig, zag),
  );
  const bodySigmaTy = sigmaG('unit', uTy, (u) =>
    sigmaG('counit', cTy, (c) =>
      prodG(adjZigLawG(A, B, F, G, u, c), adjZagLawG(A, B, F, G, u, c)),
    ),
  );
  const bodyPair = pairG(
    'unit',
    uTy,
    (u) =>
      sigmaG('counit', cTy, (c) =>
        prodG(adjZigLawG(A, B, F, G, u, c), adjZagLawG(A, B, F, G, u, c)),
      ),
    unit,
    inner,
  );
  return pairNonDepG(paramPin, bodySigmaTy, refl(fgTy, fgPair), bodyPair);
}

export const adjUnit = (adj: Term): Term => fstG(sndG(adj));
export const adjCounit = (adj: Term): Term => fstG(sndG(sndG(adj)));
export const adjZig = (adj: Term): Term => fstG(sndG(sndG(sndG(adj))));
export const adjZag = (adj: Term): Term => sndG(sndG(sndG(sndG(adj))));

export function adjUnitAt(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term, a: Term): Term {
  return tapp0('cart', A, A, idFun(A), compFun(A, B, A, G, F), adjUnit(adj), a);
}

export function adjCounitAt(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term, b: Term): Term {
  return tapp0('cart', B, B, compFun(B, A, B, F, G), idFun(B), adjCounit(adj), b);
}

// ============================================================================
// 2. Mate Bijection (`Φ` & `Φ⁻¹`) & Kosta Došen Off-Diagonal Triangle Cuts
// ============================================================================

/** Right transpose `Φ(k) := G[k] o η_a : Hom_A(a, G[b])` for `k : Hom_B(F[a], b)`. */
export function adjMateRight(
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  adj: Term,
  a: Term,
  b: Term,
  k: Term,
): Term {
  const Fa = fapp0(A, B, F, a);
  const Gb = fapp0(B, A, G, b);
  const GFa = fapp0(B, A, G, Fa);
  return compCell(
    A,
    a,
    GFa,
    Gb,
    fappCell(B, A, G, Fa, b, k),
    adjUnitAt(A, B, F, G, adj, a),
  );
}

/** Left transpose `Φ⁻¹(h) := ε_b o F[h] : Hom_B(F[a], b)` for `h : Hom_A(a, G[b])`. */
export function adjMateLeft(
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  adj: Term,
  a: Term,
  b: Term,
  h: Term,
): Term {
  const Fa = fapp0(A, B, F, a);
  const Gb = fapp0(B, A, G, b);
  const FGb = fapp0(A, B, F, Gb);
  return compCell(
    B,
    Fa,
    FGb,
    b,
    adjCounitAt(A, B, F, G, adj, b),
    fappCell(A, B, F, a, Gb, h),
  );
}

/**
 * Proof helper for `Φ⁻¹(Φ(k)) = k` (`ε_b o F[G[k] o η_a] = k`) on arbitrary `(A, B, F, G, adj, a, b, k)`.
 */
export function proveAdjMateLeftRight(
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  adj: Term,
  a: Term,
  b: Term,
  k: Term,
): Term {
  const Fa = fapp0(A, B, F, a);
  const GFa = fapp0(B, A, G, Fa);
  const FGFa = fapp0(A, B, F, GFa);
  const FG = compFun(B, A, B, F, G);
  const homFab = objGrpd(homCat(B, Fa, b));
  const homFG = objGrpd(homCat(B, FGFa, b));
  const homFaFa = objGrpd(homCat(B, Fa, Fa));
  const etaA = adjUnitAt(A, B, F, G, adj, a);
  const F_etaA = fappCell(A, B, F, a, GFa, etaA);
  const epsFa = adjCounitAt(A, B, F, G, adj, Fa);
  const epsB = adjCounitAt(A, B, F, G, adj, b);
  const FGk = fappCell(B, B, FG, Fa, b, k);

  // `strictNatEq(ε, k) : k o ε_{F[a]} = ε_b o F[G[k]]`
  const natEps = strictNatEq(B, B, FG, idFun(B), adjCounit(adj), Fa, b, k);
  const k_epsFa = compCell(B, FGFa, Fa, b, k, epsFa);
  const epsB_FGk = compCell(B, FGFa, fapp0(B, B, FG, b), b, epsB, FGk);

  const step1 = eqAp(
    homFG,
    homFab,
    lamG('u', homFG, (u) => compCell(B, Fa, FGFa, b, u, F_etaA)),
    epsB_FGk,
    k_epsFa,
    eqSym(homFG, k_epsFa, epsB_FGk, natEps),
  );
  const zigA = appG(adjZig(adj), a);
  const zigLhs = compCell(B, Fa, FGFa, Fa, epsFa, F_etaA);
  const step2 = eqAp(
    homFaFa,
    homFab,
    lamG('v', homFaFa, (v) => compCell(B, Fa, Fa, b, k, v)),
    zigLhs,
    idCell(B, Fa),
    zigA,
  );
  return eqTrans(
    homFab,
    adjMateLeft(A, B, F, G, adj, a, b, adjMateRight(A, B, F, G, adj, a, b, k)),
    compCell(B, Fa, Fa, b, k, zigLhs),
    k,
    step2,
    step1,
  );
}

/**
 * Proof helper for `Φ(Φ⁻¹(h)) = h` (`G[ε_b o F[h]] o η_a = h`) on arbitrary `(A, B, F, G, adj, a, b, h)`.
 */
export function proveAdjMateRightLeft(
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  adj: Term,
  a: Term,
  b: Term,
  h: Term,
): Term {
  const Gb = fapp0(B, A, G, b);
  const FGb = fapp0(A, B, F, Gb);
  const GFGb = fapp0(B, A, G, FGb);
  const GF = compFun(A, B, A, G, F);
  const homAGb = objGrpd(homCat(A, a, Gb));
  const homAGFGb = objGrpd(homCat(A, a, GFGb));
  const homGbGb = objGrpd(homCat(A, Gb, Gb));
  const etaA = adjUnitAt(A, B, F, G, adj, a);
  const etaGb = adjUnitAt(A, B, F, G, adj, Gb);
  const epsB = adjCounitAt(A, B, F, G, adj, b);
  const G_epsB = fappCell(B, A, G, FGb, b, epsB);
  const GFh = fappCell(A, A, GF, a, Gb, h);

  // `strictNatEq(η, h) : G[F[h]] o η_a = η_{G[b]} o h`
  const natEta = strictNatEq(A, A, idFun(A), GF, adjUnit(adj), a, Gb, h);
  const GFh_etaA = compCell(A, a, fapp0(A, A, GF, a), GFGb, GFh, etaA);
  const etaGb_h = compCell(A, a, Gb, GFGb, etaGb, h);

  const step1 = eqAp(
    homAGFGb,
    homAGb,
    lamG('u', homAGFGb, (u) => compCell(A, a, GFGb, Gb, G_epsB, u)),
    GFh_etaA,
    etaGb_h,
    natEta,
  );
  const zagB = appG(adjZag(adj), b);
  const zagLhs = compCell(A, Gb, GFGb, Gb, G_epsB, etaGb);
  const step2 = eqAp(
    homGbGb,
    homAGb,
    lamG('v', homGbGb, (v) => compCell(A, a, Gb, Gb, v, h)),
    zagLhs,
    idCell(A, Gb),
    zagB,
  );
  return eqTrans(
    homAGb,
    adjMateRight(A, B, F, G, adj, a, b, adjMateLeft(A, B, F, G, adj, a, b, h)),
    compCell(A, a, Gb, Gb, zagLhs, h),
    h,
    step2,
    step1,
  );
}

/** Universal theorem `adjMateLeftRight`: `Π A B F G adj a b k, Φ⁻¹(Φ(k)) = k`. */
export const adjMateLeftRightTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('F', funTypeGrpd(A, B), (F) =>
      piG('G', funTypeGrpd(B, A), (G) =>
        piG('adj', adjunctionG(A, B, F, G), (adj) =>
          piG('a', objGrpd(A), (a) =>
            piG('b', objGrpd(B), (b) => {
              const homFab = objGrpd(homCat(B, fapp0(A, B, F, a), b));
              return piG('k', homFab, (k) =>
                eqG(
                  homFab,
                  adjMateLeft(A, B, F, G, adj, a, b, adjMateRight(A, B, F, G, adj, a, b, k)),
                  k,
                ),
              );
            }),
          ),
        ),
      ),
    );
  });
});

export const adjMateLeftRightProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('F', funTypeGrpd(A, B), (F) =>
      lamG('G', funTypeGrpd(B, A), (G) =>
        lamG('adj', adjunctionG(A, B, F, G), (adj) =>
          lamG('a', objGrpd(A), (a) =>
            lamG('b', objGrpd(B), (b) =>
              lamG('k', objGrpd(homCat(B, fapp0(A, B, F, a), b)), (k) =>
                proveAdjMateLeftRight(A, B, F, G, adj, a, b, k),
              ),
            ),
          ),
        ),
      ),
    );
  });
});

/** Universal theorem `adjMateRightLeft`: `Π A B F G adj a b h, Φ(Φ⁻¹(h)) = h`. */
export const adjMateRightLeftTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('F', funTypeGrpd(A, B), (F) =>
      piG('G', funTypeGrpd(B, A), (G) =>
        piG('adj', adjunctionG(A, B, F, G), (adj) =>
          piG('a', objGrpd(A), (a) =>
            piG('b', objGrpd(B), (b) => {
              const homAGb = objGrpd(homCat(A, a, fapp0(B, A, G, b)));
              return piG('h', homAGb, (h) =>
                eqG(
                  homAGb,
                  adjMateRight(A, B, F, G, adj, a, b, adjMateLeft(A, B, F, G, adj, a, b, h)),
                  h,
                ),
              );
            }),
          ),
        ),
      ),
    );
  });
});

export const adjMateRightLeftProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('F', funTypeGrpd(A, B), (F) =>
      lamG('G', funTypeGrpd(B, A), (G) =>
        lamG('adj', adjunctionG(A, B, F, G), (adj) =>
          lamG('a', objGrpd(A), (a) =>
            lamG('b', objGrpd(B), (b) =>
              lamG('h', objGrpd(homCat(A, a, fapp0(B, A, G, b))), (h) =>
                proveAdjMateRightLeft(A, B, F, G, adj, a, b, h),
              ),
            ),
          ),
        ),
      ),
    );
  });
});

/**
 * **Došen Parameterized Left Off-Diagonal Cut (`adjDosenCutLeft`)**:
 * For `g : Hom_A(a0, a)` and `f : Hom_B(F[a], b)`:
 *   `ε_b o F[(G[f] o η_a) o g] = f o F[g]`!
 */
export const adjDosenCutLeftTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('F', funTypeGrpd(A, B), (F) =>
      piG('G', funTypeGrpd(B, A), (G) =>
        piG('adj', adjunctionG(A, B, F, G), (adj) =>
          piG('a0', objGrpd(A), (a0) =>
            piG('a', objGrpd(A), (a) =>
              piG('b', objGrpd(B), (b) =>
                piG('g', objGrpd(homCat(A, a0, a)), (g) =>
                  piG('f', objGrpd(homCat(B, fapp0(A, B, F, a), b)), (f) => {
                    const Fa0 = fapp0(A, B, F, a0);
                    const Fa = fapp0(A, B, F, a);
                    const Gb = fapp0(B, A, G, b);
                    const lhs = adjMateLeft(
                      A,
                      B,
                      F,
                      G,
                      adj,
                      a0,
                      b,
                      compCell(A, a0, a, Gb, adjMateRight(A, B, F, G, adj, a, b, f), g),
                    );
                    const rhs = compCell(B, Fa0, Fa, b, f, fappCell(A, B, F, a0, a, g));
                    return eqG(objGrpd(homCat(B, Fa0, b)), lhs, rhs);
                  }),
                ),
              ),
            ),
          ),
        ),
      ),
    );
  });
});

export const adjDosenCutLeftProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('F', funTypeGrpd(A, B), (F) =>
      lamG('G', funTypeGrpd(B, A), (G) =>
        lamG('adj', adjunctionG(A, B, F, G), (adj) =>
          lamG('a0', objGrpd(A), (a0) =>
            lamG('a', objGrpd(A), (a) =>
              lamG('b', objGrpd(B), (b) =>
                lamG('g', objGrpd(homCat(A, a0, a)), (g) =>
                  lamG('f', objGrpd(homCat(B, fapp0(A, B, F, a), b)), (f) => {
                    const Fa0 = fapp0(A, B, F, a0);
                    const Fa = fapp0(A, B, F, a);
                    const Fg = fappCell(A, B, F, a0, a, g);
                    const homFab = objGrpd(homCat(B, Fa, b));
                    const homFa0b = objGrpd(homCat(B, Fa0, b));
                    const cutF = proveAdjMateLeftRight(A, B, F, G, adj, a, b, f);
                    return eqAp(
                      homFab,
                      homFa0b,
                      lamG('u', homFab, (u) => compCell(B, Fa0, Fa, b, u, Fg)),
                      adjMateLeft(A, B, F, G, adj, a, b, adjMateRight(A, B, F, G, adj, a, b, f)),
                      f,
                      cutF,
                    );
                  }),
                ),
              ),
            ),
          ),
        ),
      ),
    );
  });
});

/**
 * **Došen Parameterized Right Off-Diagonal Cut (`adjDosenCutRight`)**:
 * For `f : Hom_A(a, G[b])` and `g : Hom_B(b, b1)`:
 *   `G[g o (ε_b o F[f])] o η_a = G[g] o f`!
 */
export const adjDosenCutRightTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('F', funTypeGrpd(A, B), (F) =>
      piG('G', funTypeGrpd(B, A), (G) =>
        piG('adj', adjunctionG(A, B, F, G), (adj) =>
          piG('a', objGrpd(A), (a) =>
            piG('b', objGrpd(B), (b) =>
              piG('b1', objGrpd(B), (b1) =>
                piG('f', objGrpd(homCat(A, a, fapp0(B, A, G, b))), (f) =>
                  piG('g', objGrpd(homCat(B, b, b1)), (g) => {
                    const Fa = fapp0(A, B, F, a);
                    const Gb = fapp0(B, A, G, b);
                    const Gb1 = fapp0(B, A, G, b1);
                    const lhs = adjMateRight(
                      A,
                      B,
                      F,
                      G,
                      adj,
                      a,
                      b1,
                      compCell(B, Fa, b, b1, g, adjMateLeft(A, B, F, G, adj, a, b, f)),
                    );
                    const rhs = compCell(A, a, Gb, Gb1, fappCell(B, A, G, b, b1, g), f);
                    return eqG(objGrpd(homCat(A, a, Gb1)), lhs, rhs);
                  }),
                ),
              ),
            ),
          ),
        ),
      ),
    );
  });
});

export const adjDosenCutRightProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('F', funTypeGrpd(A, B), (F) =>
      lamG('G', funTypeGrpd(B, A), (G) =>
        lamG('adj', adjunctionG(A, B, F, G), (adj) =>
          lamG('a', objGrpd(A), (a) =>
            lamG('b', objGrpd(B), (b) =>
              lamG('b1', objGrpd(B), (b1) =>
                lamG('f', objGrpd(homCat(A, a, fapp0(B, A, G, b))), (f) =>
                  lamG('g', objGrpd(homCat(B, b, b1)), (g) => {
                    const Gb = fapp0(B, A, G, b);
                    const Gb1 = fapp0(B, A, G, b1);
                    const Gg = fappCell(B, A, G, b, b1, g);
                    const homAGb = objGrpd(homCat(A, a, Gb));
                    const homAGb1 = objGrpd(homCat(A, a, Gb1));
                    const cutF = proveAdjMateRightLeft(A, B, F, G, adj, a, b, f);
                    return eqAp(
                      homAGb,
                      homAGb1,
                      lamG('u', homAGb, (u) => compCell(A, a, Gb, Gb1, Gg, u)),
                      adjMateRight(A, B, F, G, adj, a, b, adjMateLeft(A, B, F, G, adj, a, b, f)),
                      f,
                      cutF,
                    );
                  }),
                ),
              ),
            ),
          ),
        ),
      ),
    );
  });
});

// ============================================================================
// 3. Hom-Bifunctor Equivalence (`Hom_B(F-, +) ≃ Hom_A(-, G+)`) & Variance Check
// ============================================================================

/**
 * Whole Hom-bifunctor `Hom_B(F[-], +) : Functor(Op(A) × B, CatCart(0))`
 * (checked under `BunchedContext` comma `,`, enforcing contravariance in `A` and covariance in `B`!).
 */
export function adjLeftHomBifunctor(A: CatTerm, B: CatTerm, F: Term): Term {
  const dom = prodCat(opCat(A), B);
  return lamFun('ab', dom, catCart(0), (ab) => ({
    tag: 'cat-as-term',
    cat: homCat(B, fapp0(A, B, F, fstG(ab)), sndG(ab)),
  }));
}

/**
 * Whole Hom-bifunctor `Hom_A(-, G[+]) : Functor(Op(A) × B, CatCart(0))`.
 */
export function adjRightHomBifunctor(A: CatTerm, B: CatTerm, G: Term): Term {
  const dom = prodCat(opCat(A), B);
  return lamFun('ab', dom, catCart(0), (ab) => ({
    tag: 'cat-as-term',
    cat: homCat(A, fstG(ab), fapp0(B, A, G, sndG(ab))),
  }));
}

/**
 * Pointwise `TypeEquiv(Obj(Hom_B(F[a], b)), Obj(Hom_A(a, G[b])))` extracted from `Adjunction`!
 */
export const adjHomTypeEquivTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('F', funTypeGrpd(A, B), (F) =>
      piG('G', funTypeGrpd(B, A), (G) =>
        piG('adj', adjunctionG(A, B, F, G), (_adj) =>
          piG('a', objGrpd(A), (a) =>
            piG('b', objGrpd(B), (b) =>
              inverseDataG(
                objGrpd(homCat(B, fapp0(A, B, F, a), b)),
                objGrpd(homCat(A, a, fapp0(B, A, G, b))),
              ),
            ),
          ),
        ),
      ),
    );
  });
});

export const adjHomTypeEquivProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('F', funTypeGrpd(A, B), (F) =>
      lamG('G', funTypeGrpd(B, A), (G) =>
        lamG('adj', adjunctionG(A, B, F, G), (adj) =>
          lamG('a', objGrpd(A), (a) =>
            lamG('b', objGrpd(B), (b) => {
              const homL = objGrpd(homCat(B, fapp0(A, B, F, a), b));
              const homR = objGrpd(homCat(A, a, fapp0(B, A, G, b)));
              return mkInverseData(
                homL,
                homR,
                lamG('k', homL, (k) => adjMateRight(A, B, F, G, adj, a, b, k)),
                lamG('h', homR, (h) => adjMateLeft(A, B, F, G, adj, a, b, h)),
                lamG('k', homL, (k) => proveAdjMateLeftRight(A, B, F, G, adj, a, b, k)),
                lamG('h', homR, (h) => proveAdjMateRightLeft(A, B, F, G, adj, a, b, h)),
              );
            }),
          ),
        ),
      ),
    );
  });
});

/**
 * Converse Hom-Equivalence -> Triangle Laws (`ofHomEquiv` zag law):
 * Given `phi`, `psi`, `rightInv : ∀ a b h, phi(psi(h)) = h`, and post-naturality
 * `natPost : ∀ a b b1 k v, phi(v o k) = G[v] o phi(k)`, setting
 * `η_a := phi(a, F[a], id_{F[a]})` and `ε_b := psi(G[b], b, id_{G[b]})` proves
 * `G[ε_b] o η_{G[b]} = id_{G[b]}` in 2 steps with `0` axioms!
 */
export const homEquivZagFromNatTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('F', funTypeGrpd(A, B), (F) =>
      piG('G', funTypeGrpd(B, A), (G) => {
        const phiTy = piG('a', objGrpd(A), (a) =>
          piG('b', objGrpd(B), (b) =>
            arrG(
              objGrpd(homCat(B, fapp0(A, B, F, a), b)),
              objGrpd(homCat(A, a, fapp0(B, A, G, b))),
            ),
          ),
        );
        const psiTy = piG('a', objGrpd(A), (a) =>
          piG('b', objGrpd(B), (b) =>
            arrG(
              objGrpd(homCat(A, a, fapp0(B, A, G, b))),
              objGrpd(homCat(B, fapp0(A, B, F, a), b)),
            ),
          ),
        );
        return piG('phi', phiTy, (phi) =>
          piG('psi', psiTy, (psi) =>
            piG(
              'rightInv',
              piG('a', objGrpd(A), (a) =>
                piG('b', objGrpd(B), (b) =>
                  piG('h', objGrpd(homCat(A, a, fapp0(B, A, G, b))), (h) =>
                    eqG(
                      objGrpd(homCat(A, a, fapp0(B, A, G, b))),
                      appG(phi, a, b, appG(psi, a, b, h)),
                      h,
                    ),
                  ),
                ),
              ),
              (_rightInv) =>
                piG(
                  'natPost',
                  piG('a', objGrpd(A), (a) =>
                    piG('b', objGrpd(B), (b) =>
                      piG('b1', objGrpd(B), (b1) =>
                        piG('k', objGrpd(homCat(B, fapp0(A, B, F, a), b)), (k) =>
                          piG('v', objGrpd(homCat(B, b, b1)), (v) =>
                            eqG(
                              objGrpd(homCat(A, a, fapp0(B, A, G, b1))),
                              appG(
                                phi,
                                a,
                                b1,
                                compCell(B, fapp0(A, B, F, a), b, b1, v, k),
                              ),
                              compCell(
                                A,
                                a,
                                fapp0(B, A, G, b),
                                fapp0(B, A, G, b1),
                                fappCell(B, A, G, b, b1, v),
                                appG(phi, a, b, k),
                              ),
                            ),
                          ),
                        ),
                      ),
                    ),
                  ),
                  (_natPost) =>
                    piG('b', objGrpd(B), (b) => {
                      const Gb = fapp0(B, A, G, b);
                      const FGb = fapp0(A, B, F, Gb);
                      const GFGb = fapp0(B, A, G, FGb);
                      const etaGb = appG(phi, Gb, FGb, idCell(B, FGb));
                      const epsB = appG(psi, Gb, b, idCell(A, Gb));
                      return eqG(
                        objGrpd(homCat(A, Gb, Gb)),
                        compCell(A, Gb, GFGb, Gb, fappCell(B, A, G, FGb, b, epsB), etaGb),
                        idCell(A, Gb),
                      );
                    }),
                ),
            ),
          ),
        );
      }),
    );
  });
});

export const homEquivZagFromNatProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('F', funTypeGrpd(A, B), (F) =>
      lamG('G', funTypeGrpd(B, A), (G) => {
        const phiTy = piG('a', objGrpd(A), (a) =>
          piG('b', objGrpd(B), (b) =>
            arrG(
              objGrpd(homCat(B, fapp0(A, B, F, a), b)),
              objGrpd(homCat(A, a, fapp0(B, A, G, b))),
            ),
          ),
        );
        const psiTy = piG('a', objGrpd(A), (a) =>
          piG('b', objGrpd(B), (b) =>
            arrG(
              objGrpd(homCat(A, a, fapp0(B, A, G, b))),
              objGrpd(homCat(B, fapp0(A, B, F, a), b)),
            ),
          ),
        );
        return lamG('phi', phiTy, (phi) =>
          lamG('psi', psiTy, (psi) =>
            lamG(
              'rightInv',
              piG('a', objGrpd(A), (a) =>
                piG('b', objGrpd(B), (b) =>
                  piG('h', objGrpd(homCat(A, a, fapp0(B, A, G, b))), (h) =>
                    eqG(
                      objGrpd(homCat(A, a, fapp0(B, A, G, b))),
                      appG(phi, a, b, appG(psi, a, b, h)),
                      h,
                    ),
                  ),
                ),
              ),
              (rightInv) =>
                lamG(
                  'natPost',
                  piG('a', objGrpd(A), (a) =>
                    piG('b', objGrpd(B), (b) =>
                      piG('b1', objGrpd(B), (b1) =>
                        piG('k', objGrpd(homCat(B, fapp0(A, B, F, a), b)), (k) =>
                          piG('v', objGrpd(homCat(B, b, b1)), (v) =>
                            eqG(
                              objGrpd(homCat(A, a, fapp0(B, A, G, b1))),
                              appG(
                                phi,
                                a,
                                b1,
                                compCell(B, fapp0(A, B, F, a), b, b1, v, k),
                              ),
                              compCell(
                                A,
                                a,
                                fapp0(B, A, G, b),
                                fapp0(B, A, G, b1),
                                fappCell(B, A, G, b, b1, v),
                                appG(phi, a, b, k),
                              ),
                            ),
                          ),
                        ),
                      ),
                    ),
                  ),
                  (natPost) =>
                    lamG('b', objGrpd(B), (b) => {
                      const Gb = fapp0(B, A, G, b);
                      const FGb = fapp0(A, B, F, Gb);
                      const GFGb = fapp0(B, A, G, FGb);
                      const etaGb = appG(phi, Gb, FGb, idCell(B, FGb));
                      const epsB = appG(psi, Gb, b, idCell(A, Gb));
                      const lhs = compCell(
                        A,
                        Gb,
                        GFGb,
                        Gb,
                        fappCell(B, A, G, FGb, b, epsB),
                        etaGb,
                      );
                      const mid = appG(phi, Gb, b, epsB);
                      // `natPost(Gb, FGb, b, id_{FGb}, epsB)` has `lhs = phi(epsB o id_{FGb}) === phi(epsB)` and `rhs = G[epsB] o etaGb`!
                      const step1 = eqSym(
                        objGrpd(homCat(A, Gb, Gb)),
                        mid,
                        lhs,
                        appG(natPost, Gb, FGb, b, idCell(B, FGb), epsB),
                      );
                      const step2 = appG(rightInv, Gb, b, idCell(A, Gb));
                      return eqTrans(
                        objGrpd(homCat(A, Gb, Gb)),
                        lhs,
                        mid,
                        idCell(A, Gb),
                        step2,
                        step1,
                      );
                    }),
                ),
            ),
          ),
        );
      }),
    );
  });
});

// ============================================================================
// 4. Identity, Composition, Total-Dual (`G^op ⊣ F^op`), & Postcomposition Family Lift
// ============================================================================

/** Identity adjunction `id_A ⊣ id_A` (unit & counit = `idTransf`, zig & zag by `refl`!). */
export function idAdjunction(A: CatTerm): Term {
  const idA = idFun(A);
  const tr = idTransf('cart', A, A, idA);
  const law = lamG('a', objGrpd(A), (a) => refl(objGrpd(homCat(A, a, a)), idCell(A, a)));
  return mkAdjunction(A, A, idA, idA, tr, tr, law, law);
}

/**
 * Composition of adjunctions: given `adj1 : F1 ⊣ G1` (`A ⇄ B`) and `adj2 : F2 ⊣ G2` (`B ⇄ C`),
 * constructs `(F2 o F1) ⊣ (G1 o G2)` (`A ⇄ C`) with `0` axioms!
 */
export function compAdjunction(
  A: CatTerm,
  B: CatTerm,
  C: CatTerm,
  F1: Term,
  G1: Term,
  F2: Term,
  G2: Term,
  adj1: Term,
  adj2: Term,
): Term {
  const F = compFun(A, B, C, F2, F1);
  const G = compFun(C, B, A, G1, G2);
  const GF = compFun(A, C, A, G, F);
  const FG = compFun(C, A, C, F, G);
  const G1F1 = compFun(A, B, A, G1, F1);
  const F2G2 = compFun(C, B, C, F2, G2);

  // Unit: `(G1 ◁ η2 ▷ F1) o_v η1 : id_A => G1 o G2 o F2 o F1`
  const middleUnit = postwhiskerTransf(
    'cart',
    A,
    B,
    A,
    G1,
    F1,
    compFun(A, C, B, G2, F),
    prewhiskerTransf('cart', A, B, B, F1, idFun(B), compFun(B, C, B, G2, F2), adjUnit(adj2)),
  );
  const unit = vcompTransf('cart', A, A, idFun(A), G1F1, GF, middleUnit, adjUnit(adj1));

  // Counit: `ε2 o_v (F2 ◁ ε1 ▷ G2) : F2 o F1 o G1 o G2 => id_C`
  const middleCounit = postwhiskerTransf(
    'cart',
    C,
    B,
    C,
    F2,
    compFun(C, A, B, F1, G),
    G2,
    prewhiskerTransf('cart', C, B, B, G2, compFun(B, A, B, F1, G1), idFun(B), adjCounit(adj1)),
  );
  const counit = vcompTransf('cart', C, C, FG, F2G2, idFun(C), adjCounit(adj2), middleCounit);

  // Zig at `a : Obj A`:
  // `(ε2_{F2[F1[a]]} o F2[ε1_{F1[G2[F2[F1[a]]]]}]) o F2[F1[G1[η2_{F1[a]}] o η1_a]]`
  // `=== ε2_{F2[F1[a]]} o F2[ Φ1⁻¹(Φ1(η2_{F1[a]})) ] = ε2_{F2[F1[a]]} o F2[η2_{F1[a]}] = id`!
  const zig = lamG('a', objGrpd(A), (a) => {
    const b = fapp0(A, B, F1, a);
    const c = fapp0(B, C, F2, b);
    const b2 = fapp0(C, B, G2, c);
    const eta2_b = adjUnitAt(B, C, F2, G2, adj2, b);
    const cut1 = proveAdjMateLeftRight(A, B, F1, G1, adj1, a, b2, eta2_b);
    const homBb2 = objGrpd(homCat(B, b, b2));
    const homCc = objGrpd(homCat(C, c, c));
    const eps2_c = adjCounitAt(B, C, F2, G2, adj2, c);
    const step1 = eqAp(
      homBb2,
      homCc,
      lamG('u', homBb2, (u) =>
        compCell(C, c, fapp0(B, C, F2, b2), c, eps2_c, fappCell(B, C, F2, b, b2, u)),
      ),
      adjMateLeft(A, B, F1, G1, adj1, a, b2, adjMateRight(A, B, F1, G1, adj1, a, b2, eta2_b)),
      eta2_b,
      cut1,
    );
    const step2 = appG(adjZig(adj2), b);
    return eqTrans(
      homCc,
      compCell(
        C,
        c,
        fapp0(B, C, F2, b2),
        c,
        eps2_c,
        fappCell(
          B,
          C,
          F2,
          b,
          b2,
          adjMateLeft(A, B, F1, G1, adj1, a, b2, adjMateRight(A, B, F1, G1, adj1, a, b2, eta2_b)),
        ),
      ),
      compCell(C, c, fapp0(B, C, F2, b2), c, eps2_c, fappCell(B, C, F2, b, b2, eta2_b)),
      idCell(C, c),
      step2,
      step1,
    );
  });

  // Zag at `c : Obj C`:
  // `G1[ Φ2(Φ2⁻¹(ε1_{G2[c]})) ] o η1_{G1[G2[c]]} = G1[ε1_{G2[c]}] o η1_{G1[G2[c]]} = id`!
  const zag = lamG('c', objGrpd(C), (c) => {
    const b = fapp0(C, B, G2, c);
    const a = fapp0(B, A, G1, b);
    const b0 = fapp0(A, B, F1, a);
    const eps1_b = adjCounitAt(A, B, F1, G1, adj1, b);
    const cut2 = proveAdjMateRightLeft(B, C, F2, G2, adj2, b0, c, eps1_b);
    const homB0b = objGrpd(homCat(B, b0, b));
    const homAa = objGrpd(homCat(A, a, a));
    const eta1_a = adjUnitAt(A, B, F1, G1, adj1, a);
    const step1 = eqAp(
      homB0b,
      homAa,
      lamG('u', homB0b, (u) =>
        compCell(A, a, fapp0(B, A, G1, b0), a, fappCell(B, A, G1, b0, b, u), eta1_a),
      ),
      adjMateRight(B, C, F2, G2, adj2, b0, c, adjMateLeft(B, C, F2, G2, adj2, b0, c, eps1_b)),
      eps1_b,
      cut2,
    );
    const step2 = appG(adjZag(adj1), b);
    return eqTrans(
      homAa,
      compCell(
        A,
        a,
        fapp0(B, A, G1, b0),
        a,
        fappCell(
          B,
          A,
          G1,
          b0,
          b,
          adjMateRight(B, C, F2, G2, adj2, b0, c, adjMateLeft(B, C, F2, G2, adj2, b0, c, eps1_b)),
        ),
        eta1_a,
      ),
      compCell(A, a, fapp0(B, A, G1, b0), a, fappCell(B, A, G1, b0, b, eps1_b), eta1_a),
      idCell(A, a),
      step2,
      step1,
    );
  });

  return mkAdjunction(A, C, F, G, unit, counit, zig, zag);
}

/**
 * Total-Dual Adjunction `TotalOp(G) ⊣ TotalOp(F)` (`TotalOp(B) ⇄ TotalOp(A)`):
 * `DUAL_TOTAL_OP` (`O`, reversing all dimensions >= 1) preserves `'cart'` transformations
 * (`NC-2` safe!), turning `counit` into the dual unit and `unit` into the dual counit!
 */
export function dualTotalOpAdjunction(
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  adj: Term,
): Term {
  const Aop = dualCat(DUAL_TOTAL_OP, A);
  const Bop = dualCat(DUAL_TOTAL_OP, B);
  const Gop = dualFun(DUAL_TOTAL_OP, B, A, G);
  const Fop = dualFun(DUAL_TOTAL_OP, A, B, F);
  const unitOp = dualTransf(
    DUAL_TOTAL_OP,
    'cart',
    B,
    B,
    compFun(B, A, B, F, G),
    idFun(B),
    adjCounit(adj),
  );
  const counitOp = dualTransf(
    DUAL_TOTAL_OP,
    'cart',
    A,
    A,
    idFun(A),
    compFun(A, B, A, G, F),
    adjUnit(adj),
  );
  // In `TotalOp(A)`, `comp(TotalOp(A), ..., counitOp, Gop[unitOp])` is literally `comp(A, ..., G[counit], unit)`!
  return mkAdjunction(Bop, Aop, Gop, Fop, unitOp, counitOp, adjZag(adj), adjZig(adj));
}

/**
 * **Constructive Postcomposition Family Lift (`(F o -) ⊣ (G o -)` on `Cart(K, -)`, `0` axioms!)**:
 * In `emdash2`, `one_cat_postcomp_adjunction` was a body-free structural axiom.
 * Here we construct `(F o -) : Cart(K, A) -> Cart(K, B)` and `(G o -) : Cart(K, B) -> Cart(K, A)`
 * and verify their unit & counit transformations directly in `endash`!
 */
export function postcompStrictFun(K: CatTerm, A: CatTerm, B: CatTerm, F: Term): Term {
  const KA = cartCat(K, A);
  const KB = cartCat(K, B);
  const homB = homCat(catCart(0), { tag: 'cat-as-term', cat: A }, { tag: 'cat-as-term', cat: B });
  void homB;
  // Postcomposition by `F : Functor(A, B)` is `postcompFun(CatCart(0), K, A, B, F)`!
  const kTerm: Term = { tag: 'cat-as-term', cat: K };
  const aTerm: Term = { tag: 'cat-as-term', cat: A };
  const bTerm: Term = { tag: 'cat-as-term', cat: B };
  void KA;
  void KB;
  return {
    tag: 'postcomp-fun',
    cat: catCart(0),
    w: kTerm,
    x: aTerm,
    y: bTerm,
    arrow: F,
  };
}

export function postcompFamilyUnit(
  K: CatTerm,
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  adj: Term,
): Term {
  const KA = cartCat(K, A);
  const AA = cartCat(A, A);
  const kTerm: Term = { tag: 'cat-as-term', cat: K };
  const aTerm: Term = { tag: 'cat-as-term', cat: A };
  const swap = prodPairFun(prodCat(AA, KA), KA, AA, sndFun(AA, KA), fstFun(AA, KA));
  const actionFun = curryCartFun(
    AA,
    KA,
    KA,
    compFun(
      prodCat(AA, KA),
      prodCat(KA, AA),
      KA,
      compProdFun(catCart(0), kTerm, aTerm, aTerm),
      swap,
    ),
  );
  return fappCell(AA, cartCat(KA, KA), actionFun, idFun(A), compFun(A, B, A, G, F), adjUnit(adj));
}

export function postcompFamilyCounit(
  K: CatTerm,
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  adj: Term,
): Term {
  const KB = cartCat(K, B);
  const BB = cartCat(B, B);
  const kTerm: Term = { tag: 'cat-as-term', cat: K };
  const bTerm: Term = { tag: 'cat-as-term', cat: B };
  const swap = prodPairFun(prodCat(BB, KB), KB, BB, sndFun(BB, KB), fstFun(BB, KB));
  const actionFun = curryCartFun(
    BB,
    KB,
    KB,
    compFun(
      prodCat(BB, KB),
      prodCat(KB, BB),
      KB,
      compProdFun(catCart(0), kTerm, bTerm, bTerm),
      swap,
    ),
  );
  return fappCell(BB, cartCat(KB, KB), actionFun, compFun(B, A, B, F, G), idFun(B), adjCounit(adj));
}

/**
 * Pointwise zig law of the postcomposition family lift `(F o -) ⊣ (G o -)`:
 * At every `H : Functor(K, A)` and `x : Obj K`,
 *   `(counitLift[F o H] o (F o -)[unitLift[H]])[x] = id_{F[H[x]]}`!
 */
export const postcompFamilyLiftZigPointwiseTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return piG('A_u', strictCatU(0), (_Au, sA) => {
    const A = catVar(sA);
    return piG('B_u', strictCatU(0), (_Bu, sB) => {
      const B = catVar(sB);
      const KA = cartCat(K, A);
      const KB = cartCat(K, B);
      return piG('F', funTypeGrpd(A, B), (F) =>
        piG('G', funTypeGrpd(B, A), (G) =>
          piG('adj', adjunctionG(A, B, F, G), (adj) => {
            const Fpost = postcompStrictFun(K, A, B, F);
            const Gpost = postcompStrictFun(K, B, A, G);
            const uLift = postcompFamilyUnit(K, A, B, F, G, adj);
            const cLift = postcompFamilyCounit(K, A, B, F, G, adj);
            const GFpost = compFun(KA, KB, KA, Gpost, Fpost);
            const FGpost = compFun(KB, KA, KB, Fpost, Gpost);
            return piG('H', objGrpd(KA), (H) =>
              piG('x', objGrpd(K), (x) => {
                const FH = fapp0(KA, KB, Fpost, H);
                const GFH = fapp0(KA, KA, GFpost, H);
                const FGFH = fapp0(KA, KB, Fpost, GFH);
                const uH = tapp0('cart', KA, KA, idFun(KA), GFpost, uLift, H);
                const FuH = fappCell(KA, KB, Fpost, H, GFH, uH);
                const cFH = tapp0('cart', KB, KB, FGpost, idFun(KB), cLift, FH);
                const compTr = vcompTransf('cart', K, B, FH, FGFH, FH, cFH, FuH);
                const FHx = fapp0(K, B, FH, x);
                return eqG(
                  objGrpd(homCat(B, FHx, FHx)),
                  tapp0('cart', K, B, FH, FH, compTr, x),
                  idCell(B, FHx),
                );
              }),
            );
          }),
        ),
      );
    });
  });
});

export const postcompFamilyLiftZigPointwiseProof: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return lamG('A_u', strictCatU(0), (_Au, sA) => {
    const A = catVar(sA);
    return lamG('B_u', strictCatU(0), (_Bu, sB) => {
      const B = catVar(sB);
      const KA = cartCat(K, A);
      return lamG('F', funTypeGrpd(A, B), (F) =>
        lamG('G', funTypeGrpd(B, A), (G) =>
          lamG('adj', adjunctionG(A, B, F, G), (adj) =>
            lamG('H', objGrpd(KA), (H) =>
              lamG('x', objGrpd(K), (x) => appG(adjZig(adj), fapp0(K, A, H, x))),
            ),
          ),
        ),
      );
    });
  });
});

// Keep unused imports checked
void fstFun;
void sndFun;

// ============================================================================
// 5. `ElabEnv` Registration + `@[simp]` Došen Cuts + `dosen_cut` Custom Tactic
// ============================================================================

export const DOSEN_CUT_SIMP_LEMMAS: readonly string[] = [
  'Adjunction.zig',
  'Adjunction.zag',
  'Adjunction.mate_left_right',
  'Adjunction.mate_right_left',
  'Adjunction.dosen_cut_left',
  'Adjunction.dosen_cut_right',
];

export function installAdjunctions(env: ElabEnv): ElabEnv {
  const eFunTy = (a: ElabTerm, b: ElabTerm): ElabTerm =>
    E.hom(a, b, E.catCore(catCart(0)));
  const eObj = (c: ElabTerm): ElabTerm => E.catObj(E.catTerm(c));
  void lamTransf;

  if (!env.tryGetDeclExact('Adjunction')) {
    elabDef(env, {
      name: 'Adjunction',
      binders: [
        E.exp('A', E.strictCat(0)),
        E.exp('B', E.strictCat(0)),
        E.exp('F', eFunTy(E.ident('A'), E.ident('B'))),
        E.exp('G', eFunTy(E.ident('B'), E.ident('A'))),
      ],
      ty: E.grpd(0),
      body: E.app(
        E.core(
          lamG('A_u', strictCatU(0), (_Au, sA) => {
            const A = catVar(sA);
            return lamG('B_u', strictCatU(0), (_Bu, sB) => {
              const B = catVar(sB);
              return lamG('F', funTypeGrpd(A, B), (F) =>
                lamG('G', funTypeGrpd(B, A), (G) => adjunctionG(A, B, F, G)),
              );
            });
          }),
        ),
        E.ident('A'),
        E.ident('B'),
        E.ident('F'),
        E.ident('G'),
      ),
    });
  }

  env.withNamespace('Adjunction', () => {
    if (!env.tryGetDeclExact('Adjunction.Data')) {
      elabDef(env, {
        name: 'Data',
        binders: [
          E.exp('A', E.strictCat(0)),
          E.exp('B', E.strictCat(0)),
          E.exp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.exp('G', eFunTy(E.ident('B'), E.ident('A'))),
        ],
        ty: E.grpd(0),
        body: E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G')),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.unitAt')) {
      elabDef(env, {
        name: 'unitAt',
        binders: [
          E.imp('A', E.strictCat(0)),
          E.imp('B', E.strictCat(0)),
          E.imp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.imp('G', eFunTy(E.ident('B'), E.ident('A'))),
          E.exp('adj', E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G'))),
          E.exp('a', eObj(E.ident('A'))),
        ],
        ty: E.hom(
          E.ident('a'),
          E.map0(E.ident('G'), E.map0(E.ident('F'), E.ident('a'))),
          E.catTerm(E.ident('A')),
        ),
        body: E.app(
          E.core(
            lamG('A_u', strictCatU(0), (_Au, sA) => {
              const A = catVar(sA);
              return lamG('B_u', strictCatU(0), (_Bu, sB) => {
                const B = catVar(sB);
                return lamG('F', funTypeGrpd(A, B), (F) =>
                  lamG('G', funTypeGrpd(B, A), (G) =>
                    lamG('adj', adjunctionG(A, B, F, G), (adj) =>
                      lamG('a', objGrpd(A), (a) => adjUnitAt(A, B, F, G, adj, a)),
                    ),
                  ),
                );
              });
            }),
          ),
          E.ident('A'),
          E.ident('B'),
          E.ident('F'),
          E.ident('G'),
          E.ident('adj'),
          E.ident('a'),
        ),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.counitAt')) {
      elabDef(env, {
        name: 'counitAt',
        binders: [
          E.imp('A', E.strictCat(0)),
          E.imp('B', E.strictCat(0)),
          E.imp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.imp('G', eFunTy(E.ident('B'), E.ident('A'))),
          E.exp('adj', E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G'))),
          E.exp('b', eObj(E.ident('B'))),
        ],
        ty: E.hom(
          E.map0(E.ident('F'), E.map0(E.ident('G'), E.ident('b'))),
          E.ident('b'),
          E.catTerm(E.ident('B')),
        ),
        body: E.app(
          E.core(
            lamG('A_u', strictCatU(0), (_Au, sA) => {
              const A = catVar(sA);
              return lamG('B_u', strictCatU(0), (_Bu, sB) => {
                const B = catVar(sB);
                return lamG('F', funTypeGrpd(A, B), (F) =>
                  lamG('G', funTypeGrpd(B, A), (G) =>
                    lamG('adj', adjunctionG(A, B, F, G), (adj) =>
                      lamG('b', objGrpd(B), (b) => adjCounitAt(A, B, F, G, adj, b)),
                    ),
                  ),
                );
              });
            }),
          ),
          E.ident('A'),
          E.ident('B'),
          E.ident('F'),
          E.ident('G'),
          E.ident('adj'),
          E.ident('b'),
        ),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.mateRight')) {
      elabDef(env, {
        name: 'mateRight',
        binders: [
          E.imp('A', E.strictCat(0)),
          E.imp('B', E.strictCat(0)),
          E.imp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.imp('G', eFunTy(E.ident('B'), E.ident('A'))),
          E.exp('adj', E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G'))),
          E.imp('a', eObj(E.ident('A'))),
          E.imp('b', eObj(E.ident('B'))),
          E.exp('k', E.hom(E.map0(E.ident('F'), E.ident('a')), E.ident('b'), E.catTerm(E.ident('B')))),
        ],
        ty: E.hom(E.ident('a'), E.map0(E.ident('G'), E.ident('b')), E.catTerm(E.ident('A'))),
        body: E.comp(
          E.map1(E.ident('G'), E.ident('k')),
          E.app('Adjunction.unitAt', E.ident('adj'), E.ident('a')),
        ),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.mateLeft')) {
      elabDef(env, {
        name: 'mateLeft',
        binders: [
          E.imp('A', E.strictCat(0)),
          E.imp('B', E.strictCat(0)),
          E.imp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.imp('G', eFunTy(E.ident('B'), E.ident('A'))),
          E.exp('adj', E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G'))),
          E.imp('a', eObj(E.ident('A'))),
          E.imp('b', eObj(E.ident('B'))),
          E.exp('h', E.hom(E.ident('a'), E.map0(E.ident('G'), E.ident('b')), E.catTerm(E.ident('A')))),
        ],
        ty: E.hom(E.map0(E.ident('F'), E.ident('a')), E.ident('b'), E.catTerm(E.ident('B'))),
        body: E.comp(
          E.app('Adjunction.counitAt', E.ident('adj'), E.ident('b')),
          E.map1(E.ident('F'), E.ident('h')),
        ),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.zig')) {
      elabTheorem(env, {
        name: 'zig',
        isSimp: true,
        binders: [
          E.imp('A', E.strictCat(0)),
          E.imp('B', E.strictCat(0)),
          E.imp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.imp('G', eFunTy(E.ident('B'), E.ident('A'))),
          E.exp('adj', E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G'))),
          E.exp('a', eObj(E.ident('A'))),
        ],
        ty: E.eq(
          E.comp(
            E.app('Adjunction.counitAt', E.ident('adj'), E.map0(E.ident('F'), E.ident('a'))),
            E.map1(E.ident('F'), E.app('Adjunction.unitAt', E.ident('adj'), E.ident('a'))),
          ),
          E.idCell(E.map0(E.ident('F'), E.ident('a')), E.catTerm(E.ident('B'))),
        ),
        proof: E.app(
          E.core(
            lamG('A_u', strictCatU(0), (_Au, sA) => {
              const A = catVar(sA);
              return lamG('B_u', strictCatU(0), (_Bu, sB) => {
                const B = catVar(sB);
                return lamG('F', funTypeGrpd(A, B), (F) =>
                  lamG('G', funTypeGrpd(B, A), (G) =>
                    lamG('adj', adjunctionG(A, B, F, G), (adj) => adjZig(adj)),
                  ),
                );
              });
            }),
          ),
          E.ident('A'),
          E.ident('B'),
          E.ident('F'),
          E.ident('G'),
          E.ident('adj'),
          E.ident('a'),
        ),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.zag')) {
      elabTheorem(env, {
        name: 'zag',
        isSimp: true,
        binders: [
          E.imp('A', E.strictCat(0)),
          E.imp('B', E.strictCat(0)),
          E.imp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.imp('G', eFunTy(E.ident('B'), E.ident('A'))),
          E.exp('adj', E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G'))),
          E.exp('b', eObj(E.ident('B'))),
        ],
        ty: E.eq(
          E.comp(
            E.map1(E.ident('G'), E.app('Adjunction.counitAt', E.ident('adj'), E.ident('b'))),
            E.app('Adjunction.unitAt', E.ident('adj'), E.map0(E.ident('G'), E.ident('b'))),
          ),
          E.idCell(E.map0(E.ident('G'), E.ident('b')), E.catTerm(E.ident('A'))),
        ),
        proof: E.app(
          E.core(
            lamG('A_u', strictCatU(0), (_Au, sA) => {
              const A = catVar(sA);
              return lamG('B_u', strictCatU(0), (_Bu, sB) => {
                const B = catVar(sB);
                return lamG('F', funTypeGrpd(A, B), (F) =>
                  lamG('G', funTypeGrpd(B, A), (G) =>
                    lamG('adj', adjunctionG(A, B, F, G), (adj) => adjZag(adj)),
                  ),
                );
              });
            }),
          ),
          E.ident('A'),
          E.ident('B'),
          E.ident('F'),
          E.ident('G'),
          E.ident('adj'),
          E.ident('b'),
        ),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.mate_left_right')) {
      elabTheorem(env, {
        name: 'mate_left_right',
        isSimp: true,
        binders: [
          E.imp('A', E.strictCat(0)),
          E.imp('B', E.strictCat(0)),
          E.imp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.imp('G', eFunTy(E.ident('B'), E.ident('A'))),
          E.exp('adj', E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G'))),
          E.imp('a', eObj(E.ident('A'))),
          E.imp('b', eObj(E.ident('B'))),
          E.exp('k', E.hom(E.map0(E.ident('F'), E.ident('a')), E.ident('b'), E.catTerm(E.ident('B')))),
        ],
        ty: E.eq(
          E.app(
            'Adjunction.mateLeft',
            E.ident('adj'),
            E.app('Adjunction.mateRight', E.ident('adj'), E.ident('k')),
          ),
          E.ident('k'),
        ),
        proof: E.app(
          E.core(adjMateLeftRightProof),
          E.ident('A'),
          E.ident('B'),
          E.ident('F'),
          E.ident('G'),
          E.ident('adj'),
          E.ident('a'),
          E.ident('b'),
          E.ident('k'),
        ),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.mate_right_left')) {
      elabTheorem(env, {
        name: 'mate_right_left',
        isSimp: true,
        binders: [
          E.imp('A', E.strictCat(0)),
          E.imp('B', E.strictCat(0)),
          E.imp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.imp('G', eFunTy(E.ident('B'), E.ident('A'))),
          E.exp('adj', E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G'))),
          E.imp('a', eObj(E.ident('A'))),
          E.imp('b', eObj(E.ident('B'))),
          E.exp('h', E.hom(E.ident('a'), E.map0(E.ident('G'), E.ident('b')), E.catTerm(E.ident('A')))),
        ],
        ty: E.eq(
          E.app(
            'Adjunction.mateRight',
            E.ident('adj'),
            E.app('Adjunction.mateLeft', E.ident('adj'), E.ident('h')),
          ),
          E.ident('h'),
        ),
        proof: E.app(
          E.core(adjMateRightLeftProof),
          E.ident('A'),
          E.ident('B'),
          E.ident('F'),
          E.ident('G'),
          E.ident('adj'),
          E.ident('a'),
          E.ident('b'),
          E.ident('h'),
        ),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.dosen_cut_left')) {
      elabTheorem(env, {
        name: 'dosen_cut_left',
        isSimp: true,
        binders: [
          E.imp('A', E.strictCat(0)),
          E.imp('B', E.strictCat(0)),
          E.imp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.imp('G', eFunTy(E.ident('B'), E.ident('A'))),
          E.exp('adj', E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G'))),
          E.imp('a0', eObj(E.ident('A'))),
          E.imp('a', eObj(E.ident('A'))),
          E.imp('b', eObj(E.ident('B'))),
          E.exp('g', E.hom(E.ident('a0'), E.ident('a'), E.catTerm(E.ident('A')))),
          E.exp('f', E.hom(E.map0(E.ident('F'), E.ident('a')), E.ident('b'), E.catTerm(E.ident('B')))),
        ],
        ty: E.eq(
          E.app(
            'Adjunction.mateLeft',
            E.ident('adj'),
            E.comp(E.app('Adjunction.mateRight', E.ident('adj'), E.ident('f')), E.ident('g')),
          ),
          E.comp(E.ident('f'), E.map1(E.ident('F'), E.ident('g'))),
        ),
        proof: E.app(
          E.core(adjDosenCutLeftProof),
          E.ident('A'),
          E.ident('B'),
          E.ident('F'),
          E.ident('G'),
          E.ident('adj'),
          E.ident('a0'),
          E.ident('a'),
          E.ident('b'),
          E.ident('g'),
          E.ident('f'),
        ),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.dosen_cut_right')) {
      elabTheorem(env, {
        name: 'dosen_cut_right',
        isSimp: true,
        binders: [
          E.imp('A', E.strictCat(0)),
          E.imp('B', E.strictCat(0)),
          E.imp('F', eFunTy(E.ident('A'), E.ident('B'))),
          E.imp('G', eFunTy(E.ident('B'), E.ident('A'))),
          E.exp('adj', E.app('Adjunction', E.ident('A'), E.ident('B'), E.ident('F'), E.ident('G'))),
          E.imp('a', eObj(E.ident('A'))),
          E.imp('b', eObj(E.ident('B'))),
          E.imp('b1', eObj(E.ident('B'))),
          E.exp('f', E.hom(E.ident('a'), E.map0(E.ident('G'), E.ident('b')), E.catTerm(E.ident('A')))),
          E.exp('g', E.hom(E.ident('b'), E.ident('b1'), E.catTerm(E.ident('B')))),
        ],
        ty: E.eq(
          E.app(
            'Adjunction.mateRight',
            E.ident('adj'),
            E.comp(E.ident('g'), E.app('Adjunction.mateLeft', E.ident('adj'), E.ident('f'))),
          ),
          E.comp(E.map1(E.ident('G'), E.ident('g')), E.ident('f')),
        ),
        proof: E.app(
          E.core(adjDosenCutRightProof),
          E.ident('A'),
          E.ident('B'),
          E.ident('F'),
          E.ident('G'),
          E.ident('adj'),
          E.ident('a'),
          E.ident('b'),
          E.ident('b1'),
          E.ident('f'),
          E.ident('g'),
        ),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.homEquiv')) {
      elabTheorem(env, {
        name: 'homEquiv',
        ty: E.core(adjHomTypeEquivTy),
        proof: E.core(adjHomTypeEquivProof),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.zag_of_homEquiv')) {
      elabTheorem(env, {
        name: 'zag_of_homEquiv',
        ty: E.core(homEquivZagFromNatTy),
        proof: E.core(homEquivZagFromNatProof),
      });
    }

    if (!env.tryGetDeclExact('Adjunction.postcomp_zig_pointwise')) {
      elabTheorem(env, {
        name: 'postcomp_zig_pointwise',
        ty: E.core(postcompFamilyLiftZigPointwiseTy),
        proof: E.core(postcompFamilyLiftZigPointwiseProof),
      });
    }
  });

  return installDosenCutTacticOnly(env);
}

/**
 * Attach the proof-producing `dosen_cut` tactic handler to an `ElabEnv`
 * (used both during fresh elaboration and when hydrating `Cat.Adjunction`
 * and downstream modules from a verified Core snapshot).
 */
export function installDosenCutTacticOnly(env: ElabEnv): ElabEnv {
  env.registerTactic('dosen_cut', (state: ProofState) => {
    while (state.goals.length > 0 && state.goals[0]!.targetTy.tag === 'v-pi-grpd') {
      T.intro()(state);
    }
    if (state.goals.length === 0) return;
    const goal = state.goals[0]!;
    const specializedLemmas: ElabTerm[] = [];
    for (const loc of goal.locals) {
      let head = loc.tyTerm;
      while (head.tag === 'app-grpd') head = head.fn;
      const isAdjGlobal =
        head.tag === 'global-ref' &&
        (head.name === 'Adjunction' || head.name === 'Adjunction.Data');
      const isAdjSigma =
        loc.tyVal.tag === 'v-sigma-grpd' && loc.tyVal.fst.tag === 'v-eq-grpd';
      if (isAdjGlobal || isAdjSigma) {
        for (const lemName of DOSEN_CUT_SIMP_LEMMAS) {
          specializedLemmas.push(E.app(lemName, E.sym(loc.sym)));
        }
      }
    }
    const rules: readonly (ElabTerm | string)[] =
      specializedLemmas.length > 0 ? specializedLemmas : DOSEN_CUT_SIMP_LEMMAS;
    T.simpOnly(rules, { maxSteps: 100 })(state);
  });

  return env;
}
