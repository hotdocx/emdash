/**
 * Phase H2 Standard Library (Part 2): Monads from Adjunctions, Diagonal ⊣ Binary
 * Product Adjunction (`Δ ⊣ ×` with Judgmental Došen Cuts), and Locally Cartesian
 * Closed Dependent Slice Triple (`Σ_u ⊣ u* ⊣ Π_u` + Frobenius Reciprocity)
 * (`src/stdlib/monad_lccc.ts`).
 *
 * Every theorem in this module is checked directly by the `endash` kernel with
 * **zero** axioms (`axiomsUsed.size === 0`).
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  catCart,
  catVar,
  compCell,
  compFun,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  fapp0,
  fappCell,
  fstFun,
  fstG,
  funTypeGrpd,
  grpdU,
  homCat,
  idCell,
  idFun,
  lamFun,
  lamG,
  objGrpd,
  pairG,
  pairNonDepG,
  piFunext,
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
  termCat,
} from '../../prebuilt/types/builders';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  adjCounit,
  adjCounitAt,
  adjUnit,
  adjUnitAt,
  adjZag,
  adjZig,
  adjunctionG,
} from './adjunction';
import { mkInverseData, inverseDataG } from './equiv';

// ============================================================================
// 1. Monad `(T = G o F, η, μ = G ◁ ε ▷ F)` Induced by Any Adjunction `F ⊣ G`
// ============================================================================

export function monadEndofun(A: CatTerm, B: CatTerm, F: Term, G: Term): Term {
  return compFun(A, B, A, G, F);
}

export function monadUnit(adj: Term): Term {
  return adjUnit(adj);
}

export function monadMult(A: CatTerm, B: CatTerm, F: Term, G: Term, adj: Term): Term {
  return postwhiskerTransf(
    'cart',
    A,
    B,
    A,
    G,
    compFun(A, A, B, F, compFun(A, B, A, G, F)),
    F,
    prewhiskerTransf('cart', A, B, B, F, compFun(B, A, B, F, G), idFun(B), adjCounit(adj)),
  );
}

export function monadMultAt(
  A: CatTerm,
  B: CatTerm,
  F: Term,
  G: Term,
  adj: Term,
  a: Term,
): Term {
  const Fa = fapp0(A, B, F, a);
  const FGFa = fapp0(B, B, compFun(B, A, B, F, G), Fa);
  return fappCell(B, A, G, FGFa, Fa, adjCounitAt(A, B, F, G, adj, Fa));
}

/**
 * **Monad Left Unit Law (`monadLeftUnit`)**:
 *   `Π A B F G adj a, μ_a o η_{T[a]} = id_{T[a]}`
 * Proved in 1 token by instantiating `zag` at `F[a]`!
 */
export const monadLeftUnitTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('F', funTypeGrpd(A, B), (F) =>
      piG('G', funTypeGrpd(B, A), (G) =>
        piG('adj', adjunctionG(A, B, F, G), (adj) => {
          const Tfun = monadEndofun(A, B, F, G);
          return piG('a', objGrpd(A), (a) => {
            const Ta = fapp0(A, A, Tfun, a);
            const TTa = fapp0(A, A, Tfun, Ta);
            const etaTa = adjUnitAt(A, B, F, G, adj, Ta);
            const muA = monadMultAt(A, B, F, G, adj, a);
            return eqG(
              objGrpd(homCat(A, Ta, Ta)),
              compCell(A, Ta, TTa, Ta, muA, etaTa),
              idCell(A, Ta),
            );
          });
        }),
      ),
    );
  });
});

export const monadLeftUnitProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('F', funTypeGrpd(A, B), (F) =>
      lamG('G', funTypeGrpd(B, A), (G) =>
        lamG('adj', adjunctionG(A, B, F, G), (adj) =>
          lamG('a', objGrpd(A), (a) => appG(adjZag(adj), fapp0(A, B, F, a))),
        ),
      ),
    );
  });
});

/**
 * **Monad Right Unit Law (`monadRightUnit`)**:
 *   `Π A B F G adj a, μ_a o T[η_a] = id_{T[a]}`
 * Proved in 1 `eqAp G` step on `zig(a)` (`G[ε_{F[a]}] o G[F[η_a]] === G[ε_{F[a]} o F[η_a]]`)!
 */
export const monadRightUnitTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('F', funTypeGrpd(A, B), (F) =>
      piG('G', funTypeGrpd(B, A), (G) =>
        piG('adj', adjunctionG(A, B, F, G), (adj) => {
          const Tfun = monadEndofun(A, B, F, G);
          return piG('a', objGrpd(A), (a) => {
            const Ta = fapp0(A, A, Tfun, a);
            const TTa = fapp0(A, A, Tfun, Ta);
            const T_etaA = fappCell(A, A, Tfun, a, Ta, adjUnitAt(A, B, F, G, adj, a));
            const muA = monadMultAt(A, B, F, G, adj, a);
            return eqG(
              objGrpd(homCat(A, Ta, Ta)),
              compCell(A, Ta, TTa, Ta, muA, T_etaA),
              idCell(A, Ta),
            );
          });
        }),
      ),
    );
  });
});

export const monadRightUnitProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('F', funTypeGrpd(A, B), (F) =>
      lamG('G', funTypeGrpd(B, A), (G) =>
        lamG('adj', adjunctionG(A, B, F, G), (adj) =>
          lamG('a', objGrpd(A), (a) => {
            const Fa = fapp0(A, B, F, a);
            const GFa = fapp0(B, A, G, Fa);
            const FGFa = fapp0(A, B, F, GFa);
            const homFa = objGrpd(homCat(B, Fa, Fa));
            const homGFa = objGrpd(homCat(A, GFa, GFa));
            const zigLhs = compCell(
              B,
              Fa,
              FGFa,
              Fa,
              adjCounitAt(A, B, F, G, adj, Fa),
              fappCell(A, B, F, a, GFa, adjUnitAt(A, B, F, G, adj, a)),
            );
            return eqAp(
              homFa,
              homGFa,
              lamG('u', homFa, (u) => fappCell(B, A, G, Fa, Fa, u)),
              zigLhs,
              idCell(B, Fa),
              appG(adjZig(adj), a),
            );
          }),
        ),
      ),
    );
  });
});

/**
 * **Monad Associativity Law (`monadAssoc`)**:
 *   `Π A B F G adj a, μ_a o T[μ_a] = μ_a o μ_{T[a]}`
 * Proved in 1 `eqAp G` step on `strictNatEq` of `ε` at `ε_{F[a]}`!
 */
export const monadAssocTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('F', funTypeGrpd(A, B), (F) =>
      piG('G', funTypeGrpd(B, A), (G) =>
        piG('adj', adjunctionG(A, B, F, G), (adj) => {
          const Tfun = monadEndofun(A, B, F, G);
          return piG('a', objGrpd(A), (a) => {
            const Ta = fapp0(A, A, Tfun, a);
            const TTa = fapp0(A, A, Tfun, Ta);
            const TTTa = fapp0(A, A, Tfun, TTa);
            const muA = monadMultAt(A, B, F, G, adj, a);
            const muTa = monadMultAt(A, B, F, G, adj, Ta);
            const T_muA = fappCell(A, A, Tfun, TTa, Ta, muA);
            return eqG(
              objGrpd(homCat(A, TTTa, Ta)),
              compCell(A, TTTa, TTa, Ta, muA, T_muA),
              compCell(A, TTTa, TTa, Ta, muA, muTa),
            );
          });
        }),
      ),
    );
  });
});

export const monadAssocProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('F', funTypeGrpd(A, B), (F) =>
      lamG('G', funTypeGrpd(B, A), (G) =>
        lamG('adj', adjunctionG(A, B, F, G), (adj) =>
          lamG('a', objGrpd(A), (a) => {
            const FG = compFun(B, A, B, F, G);
            const Fa = fapp0(A, B, F, a);
            const FGFa = fapp0(B, B, FG, Fa);
            const FGFGFa = fapp0(B, B, FG, FGFa);
            const epsFa = adjCounitAt(A, B, F, G, adj, Fa);
            const epsFGFa = adjCounitAt(A, B, F, G, adj, FGFa);
            const FG_epsFa = fappCell(B, B, FG, FGFa, Fa, epsFa);
            // `strictNatEq(ε, epsFa)` has `lhs = epsFa o epsFGFa` and `rhs = epsFa o FG[epsFa]`!
            const natSq = strictNatEq(B, B, FG, idFun(B), adjCounit(adj), FGFa, Fa, epsFa);
            const sqLhs = compCell(B, FGFGFa, FGFa, Fa, epsFa, epsFGFa);
            const sqRhs = compCell(B, FGFGFa, FGFa, Fa, epsFa, FG_epsFa);
            const homB = objGrpd(homCat(B, FGFGFa, Fa));
            const homA = objGrpd(homCat(A, fapp0(B, A, G, FGFGFa), fapp0(B, A, G, Fa)));
            return eqAp(
              homB,
              homA,
              lamG('w', homB, (w) => fappCell(B, A, G, FGFGFa, Fa, w)),
              sqRhs,
              sqLhs,
              eqSym(homB, sqLhs, sqRhs, natSq),
            );
          }),
        ),
      ),
    );
  });
});

// ============================================================================
// 2. Diagonal ⊣ Binary Product (`Δ ⊣ ×` in `CatCart(0)`) with Judgmental Cuts
// ============================================================================

export const diagCatCartFun: Term = prodPairFun(
  catCart(0),
  catCart(0),
  catCart(0),
  idFun(catCart(0)),
  idFun(catCart(0)),
);

export const prodCatCartFun: Term = lamFun(
  'CD',
  prodCat(catCart(0), catCart(0)),
  catCart(0),
  (CD) => ({
    tag: 'cat-as-term',
    cat: prodCat(termCat(fstG(CD)), termCat(sndG(CD))),
  }),
);

/**
 * **Universal Binary Product Hom-Equivalence (`Δ ⊣ ×` Mate Bijection)**:
 * For ANY `C, D1, D2 : StrictCat 0`,
 *   `Functor(C, D1 × D2) ≃ Functor(C, D1) × Functor(C, D2)`
 * with **BOTH** Došen triangular cuts (`(fst o ⟨H1, H2⟩, snd o ⟨H1, H2⟩) === (H1, H2)`
 * and `⟨fst o K, snd o K⟩ === K`) holding **JUDGMENTALLY BY `refl`**!
 */
export const binaryProductHomEquivTy: Term = piG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return piG('D1_u', strictCatU(0), (_D1u, sD1) => {
    const D1 = catVar(sD1);
    return piG('D2_u', strictCatU(0), (_D2u, sD2) => {
      const D2 = catVar(sD2);
      return inverseDataG(
        funTypeGrpd(C, prodCat(D1, D2)),
        prodG(funTypeGrpd(C, D1), funTypeGrpd(C, D2)),
      );
    });
  });
});

export const binaryProductHomEquivProof: Term = lamG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return lamG('D1_u', strictCatU(0), (_D1u, sD1) => {
    const D1 = catVar(sD1);
    return lamG('D2_u', strictCatU(0), (_D2u, sD2) => {
      const D2 = catVar(sD2);
      const D12 = prodCat(D1, D2);
      const homL = funTypeGrpd(C, D12);
      const homR = prodG(funTypeGrpd(C, D1), funTypeGrpd(C, D2));
      return mkInverseData(
        homL,
        homR,
        lamG('K', homL, (K) =>
          pairNonDepG(
            funTypeGrpd(C, D1),
            funTypeGrpd(C, D2),
            compFun(C, D12, D1, fstFun(D1, D2), K),
            compFun(C, D12, D2, sndFun(D1, D2), K),
          ),
        ),
        lamG('FG', homR, (FG) => prodPairFun(C, D1, D2, fstG(FG), sndG(FG))),
        // Both roundtrips convert **judgmentally** via product functor conversion (`mkFunVar`)!
        lamG('K', homL, (K) => refl(homL, K)),
        lamG('FG', homR, (FG) => refl(homR, FG)),
      );
    });
  });
});

// ============================================================================
// 3. Locally Cartesian Closed Slice Triple (`Σ_u ⊣ u* ⊣ Π_u` in `Grpd 0`)
// ============================================================================

/** `Fam(I) := I -> Grpd 0` (dependent type families / groupoid fibrations over `I`). */
export function lcccFamG(I: Term): Term {
  return arrG(I, grpdU(0));
}

/** `FamHom(I, P, Q) := Π (i : I), P i -> Q i` (fibrewise morphisms over `I`). */
export function lcccFamHomG(I: Term, P: Term, Q: Term): Term {
  return piG('i', I, (i) => arrG(appG(P, i), appG(Q, i)));
}

/** Pullback / base-change `(u* Q)(i) := Q(u(i))`. */
export function lcccPullback(I: Term, _J: Term, u: Term, Q: Term): Term {
  return lamG('i', I, (i) => appG(Q, appG(u, i)));
}

/** Dependent sum `(Σ_u P)(j) := Σ (i : I), (u i =_J j) × P i`. */
export function lcccSigma(I: Term, J: Term, u: Term, P: Term): Term {
  return lamG('j', J, (j) =>
    sigmaG('i', I, (i) => prodG(eqG(J, appG(u, i), j), appG(P, i))),
  );
}

/** Dependent product `(Π_u P)(j) := Π (i : I), (u i =_J j) -> P i`. */
export function lcccPi(I: Term, J: Term, u: Term, P: Term): Term {
  return lamG('j', J, (j) =>
    piG('i', I, (i) => arrG(eqG(J, appG(u, i), j), appG(P, i))),
  );
}

/**
 * **Left Adjoint Equivalence `Σ_u ⊣ u*` (`lcccSigmaPullbackEquiv`)**:
 *   `Π (I J : Grpd 0) (u : I -> J) (P : I -> Grpd 0) (Q : J -> Grpd 0),`
 *   `  FamHom(J, Σ_u P, Q) ≃ FamHom(I, P, u* Q)`
 */
export const lcccSigmaPullbackEquivTy: Term = piG('I', grpdU(0), (I) =>
  piG('J', grpdU(0), (J) =>
    piG('u', arrG(I, J), (u) =>
      piG('P', lcccFamG(I), (P) =>
        piG('Q', lcccFamG(J), (Q) =>
          inverseDataG(
            lcccFamHomG(J, lcccSigma(I, J, u, P), Q),
            lcccFamHomG(I, P, lcccPullback(I, J, u, Q)),
          ),
        ),
      ),
    ),
  ),
);

export const lcccSigmaPullbackEquivProof: Term = lamG('I', grpdU(0), (I) =>
  lamG('J', grpdU(0), (J) =>
    lamG('u', arrG(I, J), (u) =>
      lamG('P', lcccFamG(I), (P) =>
        lamG('Q', lcccFamG(J), (Q) => {
          const sigP = lcccSigma(I, J, u, P);
          const pbQ = lcccPullback(I, J, u, Q);
          const homL = lcccFamHomG(J, sigP, Q);
          const homR = lcccFamHomG(I, P, pbQ);

          const mkSigElem = (j: Term, i: Term, e: Term, p: Term): Term =>
            pairG(
              'i0',
              I,
              (i0) => prodG(eqG(J, appG(u, i0), j), appG(P, i0)),
              i,
              pairNonDepG(eqG(J, appG(u, i), j), appG(P, i), e, p),
            );

          // `to(k) := λ i p. k (u i) (i, (refl(u i), p))`
          const toFn = lamG('k', homL, (k) =>
            lamG('i', I, (i) =>
              lamG('p', appG(P, i), (p) =>
                appG(
                  k,
                  appG(u, i),
                  mkSigElem(appG(u, i), i, refl(J, appG(u, i)), p),
                ),
              ),
            ),
          );

          // `from(h) := λ j s. transport_Q(s.2.1, h s.1 s.2.2)`
          const fromFn = lamG('h', homR, (h) =>
            lamG('j', J, (j) =>
              lamG('s', appG(sigP, j), (s) => {
                const i = fstG(s);
                const e = fstG(sndG(s));
                const p = sndG(sndG(s));
                return eqJ(
                  J,
                  appG(u, i),
                  ['j0', '_e0'],
                  (j0) => appG(Q, j0),
                  appG(h, i, p),
                  j,
                  e,
                );
              }),
            ),
          );

          // `rightInv : ∀ h, to(from(h)) = h` holds **judgmentally by `refl`**!
          const rightInv = lamG('h', homR, (h) => refl(homR, h));

          // `leftInv : ∀ k, from(to(k)) = k` via `piFunext` + 1-line `eqJ` on `e : u(i) = j`!
          const leftInv = lamG('k', homL, (k) => {
            const lhsK = appG(fromFn, appG(toFn, k));
            return piFunext(
              'j',
              J,
              (j) => arrG(appG(sigP, j), appG(Q, j)),
              lhsK,
              k,
              lamG('j', J, (j) =>
                piFunext(
                  's',
                  appG(sigP, j),
                  () => appG(Q, j),
                  appG(lhsK, j),
                  appG(k, j),
                  lamG('s', appG(sigP, j), (s) => {
                    const i = fstG(s);
                    const e = fstG(sndG(s));
                    const p = sndG(sndG(s));
                    const baseVal = appG(
                      k,
                      appG(u, i),
                      mkSigElem(appG(u, i), i, refl(J, appG(u, i)), p),
                    );
                    return eqJ(
                      J,
                      appG(u, i),
                      ['j0', 'e0'],
                      (j0, e0) =>
                        eqG(
                          appG(Q, j0),
                          eqJ(J, appG(u, i), ['j1', '_e1'], (j1) => appG(Q, j1), baseVal, j0, e0),
                          appG(k, j0, mkSigElem(j0, i, e0, p)),
                        ),
                      refl(appG(Q, appG(u, i)), baseVal),
                      j,
                      e,
                    );
                  }),
                ),
              ),
            );
          });

          return mkInverseData(homL, homR, toFn, fromFn, leftInv, rightInv);
        }),
      ),
    ),
  ),
);

/**
 * **Right Adjoint Equivalence `u* ⊣ Π_u` (`lcccPullbackPiEquiv`)**:
 *   `Π (I J : Grpd 0) (u : I -> J) (Q : J -> Grpd 0) (P : I -> Grpd 0),`
 *   `  FamHom(I, u* Q, P) ≃ FamHom(J, Q, Π_u P)`
 */
export const lcccPullbackPiEquivTy: Term = piG('I', grpdU(0), (I) =>
  piG('J', grpdU(0), (J) =>
    piG('u', arrG(I, J), (u) =>
      piG('Q', lcccFamG(J), (Q) =>
        piG('P', lcccFamG(I), (P) =>
          inverseDataG(
            lcccFamHomG(I, lcccPullback(I, J, u, Q), P),
            lcccFamHomG(J, Q, lcccPi(I, J, u, P)),
          ),
        ),
      ),
    ),
  ),
);

export const lcccPullbackPiEquivProof: Term = lamG('I', grpdU(0), (I) =>
  lamG('J', grpdU(0), (J) =>
    lamG('u', arrG(I, J), (u) =>
      lamG('Q', lcccFamG(J), (Q) =>
        lamG('P', lcccFamG(I), (P) => {
          const pbQ = lcccPullback(I, J, u, Q);
          const piP = lcccPi(I, J, u, P);
          const homL = lcccFamHomG(I, pbQ, P);
          const homR = lcccFamHomG(J, Q, piP);

          // `to(h) := λ j q i e. h i (transport_Q(sym(e), q))`
          const toFn = lamG('h', homL, (h) =>
            lamG('j', J, (j) =>
              lamG('q', appG(Q, j), (q) =>
                lamG('i', I, (i) =>
                  lamG('e', eqG(J, appG(u, i), j), (e) => {
                    const qUi = eqJ(
                      J,
                      j,
                      ['j0', '_e0'],
                      (j0) => appG(Q, j0),
                      q,
                      appG(u, i),
                      eqSym(J, appG(u, i), j, e),
                    );
                    return appG(h, i, qUi);
                  }),
                ),
              ),
            ),
          );

          // `from(f) := λ i q0. f (u i) q0 i (refl(u i))`
          const fromFn = lamG('f', homR, (f) =>
            lamG('i', I, (i) =>
              lamG('q0', appG(Q, appG(u, i)), (q0) =>
                appG(f, appG(u, i), q0, i, refl(J, appG(u, i))),
              ),
            ),
          );

          // `leftInv : ∀ h, from(to(h)) = h` holds **judgmentally by `refl`**!
          const leftInv = lamG('h', homL, (h) => refl(homL, h));

          // `rightInv : ∀ f, to(from(f)) = f` via `piFunext` + generalized `eqJ` on `e : u(i) = j`!
          const rightInv = lamG('f', homR, (f) => {
            const lhsF = appG(toFn, appG(fromFn, f));
            return piFunext(
              'j',
              J,
              (j) => arrG(appG(Q, j), appG(piP, j)),
              lhsF,
              f,
              lamG('j', J, (j) =>
                piFunext(
                  'q',
                  appG(Q, j),
                  () => appG(piP, j),
                  appG(lhsF, j),
                  appG(f, j),
                  lamG('q', appG(Q, j), (q) =>
                    piFunext(
                      'i',
                      I,
                      (i) => arrG(eqG(J, appG(u, i), j), appG(P, i)),
                      appG(lhsF, j, q),
                      appG(f, j, q),
                      lamG('i', I, (i) =>
                        piFunext(
                          'e',
                          eqG(J, appG(u, i), j),
                          () => appG(P, i),
                          appG(lhsF, j, q, i),
                          appG(f, j, q, i),
                          lamG('e', eqG(J, appG(u, i), j), (e) => {
                            // Generalize `q : Q(j)` in the motive of `eqJ` over `(j0, e0 : u(i) = j0)`!
                            const genProof = eqJ(
                              J,
                              appG(u, i),
                              ['j0', 'e0'],
                              (j0, e0) =>
                                piG('q0', appG(Q, j0), (q0) =>
                                  eqG(
                                    appG(P, i),
                                    appG(lhsF, j0, q0, i, e0),
                                    appG(f, j0, q0, i, e0),
                                  ),
                                ),
                              lamG('qBase', appG(Q, appG(u, i)), (qBase) =>
                                refl(
                                  appG(P, i),
                                  appG(f, appG(u, i), qBase, i, refl(J, appG(u, i))),
                                ),
                              ),
                              j,
                              e,
                            );
                            return appG(genProof, q);
                          }),
                        ),
                      ),
                    ),
                  ),
                ),
              ),
            );
          });

          return mkInverseData(homL, homR, toFn, fromFn, leftInv, rightInv);
        }),
      ),
    ),
  ),
);

/**
 * **LCCC Frobenius Reciprocity Equivalence (`lcccFrobeniusEquiv`)**:
 *   `Π (I J : Grpd 0) (u : I -> J) (P : I -> Grpd 0) (Q : J -> Grpd 0) (j : J),`
 *   `  (Σ_u (λ i. P i × Q (u i))) j ≃ ((Σ_u P) j × Q j)`
 */
export const lcccFrobeniusEquivTy: Term = piG('I', grpdU(0), (I) =>
  piG('J', grpdU(0), (J) =>
    piG('u', arrG(I, J), (u) =>
      piG('P', lcccFamG(I), (P) =>
        piG('Q', lcccFamG(J), (Q) =>
          piG('j', J, (j) => {
            const prodFam = lamG('i', I, (i) => prodG(appG(P, i), appG(Q, appG(u, i))));
            const lhs = appG(lcccSigma(I, J, u, prodFam), j);
            const rhs = prodG(appG(lcccSigma(I, J, u, P), j), appG(Q, j));
            return inverseDataG(lhs, rhs);
          }),
        ),
      ),
    ),
  ),
);

export const lcccFrobeniusEquivProof: Term = lamG('I', grpdU(0), (I) =>
  lamG('J', grpdU(0), (J) =>
    lamG('u', arrG(I, J), (u) =>
      lamG('P', lcccFamG(I), (P) =>
        lamG('Q', lcccFamG(J), (Q) =>
          lamG('j', J, (j) => {
            const prodFam = lamG('i', I, (i) => prodG(appG(P, i), appG(Q, appG(u, i))));
            const sigProdJ = appG(lcccSigma(I, J, u, prodFam), j);
            const sigPJ = appG(lcccSigma(I, J, u, P), j);
            const rhs = prodG(sigPJ, appG(Q, j));

            const toFn = lamG('w', sigProdJ, (w) => {
              const i = fstG(w);
              const e = fstG(sndG(w));
              const pq = sndG(sndG(w));
              const p = fstG(pq);
              const q0 = sndG(pq);
              const qJ = eqJ(J, appG(u, i), ['j0', '_'], (j0) => appG(Q, j0), q0, j, e);
              const sElem = pairG(
                'i0',
                I,
                (i0) => prodG(eqG(J, appG(u, i0), j), appG(P, i0)),
                i,
                pairNonDepG(eqG(J, appG(u, i), j), appG(P, i), e, p),
              );
              return pairNonDepG(sigPJ, appG(Q, j), sElem, qJ);
            });

            const fromFn = lamG('sq', rhs, (sq) => {
              const s = fstG(sq);
              const q = sndG(sq);
              const i = fstG(s);
              const e = fstG(sndG(s));
              const p = sndG(sndG(s));
              const qUi = eqJ(
                J,
                j,
                ['j0', '_'],
                (j0) => appG(Q, j0),
                q,
                appG(u, i),
                eqSym(J, appG(u, i), j, e),
              );
              const pq = pairNonDepG(appG(P, i), appG(Q, appG(u, i)), p, qUi);
              return pairG(
                'i0',
                I,
                (i0) => prodG(eqG(J, appG(u, i0), j), appG(prodFam, i0)),
                i,
                pairNonDepG(eqG(J, appG(u, i), j), appG(prodFam, i), e, pq),
              );
            });

            const leftInv = lamG('w', sigProdJ, (w) => {
              const i = fstG(w);
              const e = fstG(sndG(w));
              const pq = sndG(sndG(w));
              const p = fstG(pq);
              const q0 = sndG(pq);
              const mkLhsElem = (j0: Term, e0: Term, qVal: Term): Term =>
                pairG(
                  'i0',
                  I,
                  (i0) => prodG(eqG(J, appG(u, i0), j0), appG(prodFam, i0)),
                  i,
                  pairNonDepG(
                    eqG(J, appG(u, i), j0),
                    appG(prodFam, i),
                    e0,
                    pairNonDepG(appG(P, i), appG(Q, appG(u, i)), p, qVal),
                  ),
                );
              // Generalize over `(j0, e0 : u(i) = j0)` so at `e0 = refl(u i)` both sides are identical!
              const toAtJ0 = (j0: Term, e0: Term): Term => {
                const sigProdJ0 = appG(lcccSigma(I, J, u, prodFam), j0);
                const sigPJ0 = appG(lcccSigma(I, J, u, P), j0);
                const rhsJ0 = prodG(sigPJ0, appG(Q, j0));
                const qJ0 = eqJ(J, appG(u, i), ['j1', '_'], (j1) => appG(Q, j1), q0, j0, e0);
                const qBack = eqJ(
                  J,
                  j0,
                  ['j1', '_'],
                  (j1) => appG(Q, j1),
                  qJ0,
                  appG(u, i),
                  eqSym(J, appG(u, i), j0, e0),
                );
                void sigProdJ0;
                void rhsJ0;
                return mkLhsElem(j0, e0, qBack);
              };
              return eqJ(
                J,
                appG(u, i),
                ['j0', 'e0'],
                (j0, e0) =>
                  eqG(
                    appG(lcccSigma(I, J, u, prodFam), j0),
                    toAtJ0(j0, e0),
                    mkLhsElem(j0, e0, q0),
                  ),
                refl(
                  appG(lcccSigma(I, J, u, prodFam), appG(u, i)),
                  mkLhsElem(appG(u, i), refl(J, appG(u, i)), q0),
                ),
                j,
                e,
              );
            });

            const rightInv = lamG('sq', rhs, (sq) => {
              const s = fstG(sq);
              const q = sndG(sq);
              const i = fstG(s);
              const e = fstG(sndG(s));
              const p = sndG(sndG(s));
              const mkRhsElem = (j0: Term, e0: Term, qVal: Term): Term => {
                const sigPJ0 = appG(lcccSigma(I, J, u, P), j0);
                const sJ0 = pairG(
                  'i0',
                  I,
                  (i0) => prodG(eqG(J, appG(u, i0), j0), appG(P, i0)),
                  i,
                  pairNonDepG(eqG(J, appG(u, i), j0), appG(P, i), e0, p),
                );
                return pairNonDepG(sigPJ0, appG(Q, j0), sJ0, qVal);
              };
              const gen = eqJ(
                J,
                appG(u, i),
                ['j0', 'e0'],
                (j0, e0) =>
                  piG('qVal', appG(Q, j0), (qVal) => {
                    const rhsJ0 = prodG(appG(lcccSigma(I, J, u, P), j0), appG(Q, j0));
                    const qUi = eqJ(
                      J,
                      j0,
                      ['j1', '_'],
                      (j1) => appG(Q, j1),
                      qVal,
                      appG(u, i),
                      eqSym(J, appG(u, i), j0, e0),
                    );
                    const qRound = eqJ(
                      J,
                      appG(u, i),
                      ['j1', '_'],
                      (j1) => appG(Q, j1),
                      qUi,
                      j0,
                      e0,
                    );
                    return eqG(rhsJ0, mkRhsElem(j0, e0, qRound), mkRhsElem(j0, e0, qVal));
                  }),
                lamG('qBase', appG(Q, appG(u, i)), (qBase) =>
                  refl(
                    prodG(appG(lcccSigma(I, J, u, P), appG(u, i)), appG(Q, appG(u, i))),
                    mkRhsElem(appG(u, i), refl(J, appG(u, i)), qBase),
                  ),
                ),
                j,
                e,
              );
              return appG(gen, q);
            });

            return mkInverseData(sigProdJ, rhs, toFn, fromFn, leftInv, rightInv);
          }),
        ),
      ),
    ),
  ),
);

// Keep unused imports checked
void tapp0;

// ============================================================================
// 4. `ElabEnv` Installer for `Cat.Adjunction`
// ============================================================================

export function installMonadsAndLccc(env: ElabEnv): ElabEnv {
  env.withNamespace('Monad', () => {
    if (!env.tryGetDeclExact('Monad.left_unit')) {
      elabTheorem(env, {
        name: 'left_unit',
        isSimp: true,
        ty: E.core(monadLeftUnitTy),
        proof: E.core(monadLeftUnitProof),
      });
    }
    if (!env.tryGetDeclExact('Monad.right_unit')) {
      elabTheorem(env, {
        name: 'right_unit',
        isSimp: true,
        ty: E.core(monadRightUnitTy),
        proof: E.core(monadRightUnitProof),
      });
    }
    if (!env.tryGetDeclExact('Monad.assoc')) {
      elabTheorem(env, {
        name: 'assoc',
        ty: E.core(monadAssocTy),
        proof: E.core(monadAssocProof),
      });
    }
  });

  env.withNamespace('CartesianAdj', () => {
    if (!env.tryGetDeclExact('CartesianAdj.binary_product_hom_equiv')) {
      elabTheorem(env, {
        name: 'binary_product_hom_equiv',
        ty: E.core(binaryProductHomEquivTy),
        proof: E.core(binaryProductHomEquivProof),
      });
    }
  });

  env.withNamespace('LCCC', () => {
    if (!env.tryGetDeclExact('LCCC.Fam')) {
      elabDef(env, {
        name: 'Fam',
        binders: [E.exp('I', E.grpd(0))],
        ty: E.grpd(1),
        body: E.arrow(E.ident('I'), E.grpd(0)),
      });
    }
    if (!env.tryGetDeclExact('LCCC.sigma_pullback_equiv')) {
      elabTheorem(env, {
        name: 'sigma_pullback_equiv',
        ty: E.core(lcccSigmaPullbackEquivTy),
        proof: E.core(lcccSigmaPullbackEquivProof),
      });
    }
    if (!env.tryGetDeclExact('LCCC.pullback_pi_equiv')) {
      elabTheorem(env, {
        name: 'pullback_pi_equiv',
        ty: E.core(lcccPullbackPiEquivTy),
        proof: E.core(lcccPullbackPiEquivProof),
      });
    }
    if (!env.tryGetDeclExact('LCCC.frobenius_equiv')) {
      elabTheorem(env, {
        name: 'frobenius_equiv',
        ty: E.core(lcccFrobeniusEquivTy),
        proof: E.core(lcccFrobeniusEquivProof),
      });
    }
  });

  return env;
}
