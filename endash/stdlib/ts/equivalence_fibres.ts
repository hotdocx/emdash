/**
 * Equivalences by contractible homotopy fibres. Everything here builds
 * ordinary Core. No extra equality rule or choice operation is required.
 */
import { Term } from '../../prebuilt/types/ast';
import {
  appG, arrG, coeG, eqAp, eqG, eqJ, eqSym, eqTrans, fstG, grpdU, lamG, pairG, piFunext, piG,
  refl, sigmaG, sndG, uaG,
} from '../../prebuilt/types/builders';
import { isSetFromInverseData, mkInverseData, pathRightInvCancel } from './equiv';

export function homotopyFibreG(A: Term, B: Term, f: Term, b: Term): Term {
  return sigmaG('a', A, a => eqG(B, appG(f, a), b));
}

export function contractibleG(A: Term): Term {
  return sigmaG('centre', A, c => piG('point', A, p => eqG(A, c, p)));
}

export function isEquivMapG(A: Term, B: Term, f: Term): Term {
  return piG('b', B, b => contractibleG(homotopyFibreG(A, B, f, b)));
}

export function typeEquivG(A: Term, B: Term): Term {
  return sigmaG('to', arrG(A, B), f => isEquivMapG(A, B, f));
}

export function mkTypeEquiv(A: Term, B: Term, f: Term, fibres: Term): Term {
  return pairG('to', arrG(A, B), h => isEquivMapG(A, B, h), f, fibres);
}

function member(A: Term, B: Term, f: Term, b: Term, point: Term, path: Term): Term {
  return pairG('a', A, a => eqG(B, appG(f, a), b), point, path);
}

function contraction(type: Term, centre: Term, paths: Term): Term {
  return pairG('centre', type, c => piG('z', type, z => eqG(type, c, z)), centre, paths);
}

// If h contracts X to a, every path out of a equals (h a)^-1 · h x.
// This identifies the contractions after moving one centre to the other.
function sameContraction(X: Term, left: Term, right: Term): Term {
  const a = fstG(left), h = sndG(left), loop = appG(h, a), total = contractibleG(X);
  const paths = (u: Term) => piG('x', X, x => eqG(X, u, x));
  const route = (x: Term) => then(X, a, a, x, eqSym(X, a, a, loop), appG(h, x));
  const toRoute = (x: Term, p: Term) => eqJ(X, a, ['y', 'q'],
    (y, q) => eqG(eqG(X, a, y), q, route(y)),
    eqSym(eqG(X, a, a), route(a), refl(X, a), pathRightInvCancel(X, a, a, loop)), x, p);
  const sameCentre = lamG('k', paths(a), k => {
    const agree = piFunext('x', X, x => eqG(X, a, x), h, k, lamG('x', X, x => {
      const ty = eqG(X, a, x), p = appG(h, x), q = appG(k, x);
      return then(ty, p, route(x), q, toRoute(x, p), eqSym(ty, q, route(x), toRoute(x, q)));
    }));
    return eqAp(paths(a), total, lamG('c', paths(a), c => contraction(X, a, c)), h, k, agree);
  });
  return appG(eqJ(X, a, ['b', 'p'], b => piG('k', paths(b), k =>
    eqG(total, left, contraction(X, b, k))), sameCentre, fstG(right), appG(h, fstG(right))), sndG(right));
}

export function equivEvidenceIsProp(A: Term, B: Term, f: Term, left: Term, right: Term): Term {
  const fibre = (y: Term) => homotopyFibreG(A, B, f, y);
  return piFunext('y', B, y => contractibleG(fibre(y)), left, right,
    lamG('y', B, y => sameContraction(fibre(y), appG(left, y), appG(right, y))));
}

export function identityEquivG(A: Term): Term {
  const id = lamG('x', A, x => x);
  const point = (y: Term) => member(A, A, id, y, y, refl(A, y));
  return mkTypeEquiv(A, A, id, lamG('b', A, b => {
    const fibre = (y: Term) => homotopyFibreG(A, A, id, y);
    return contraction(fibre(b), point(b), lamG('u', fibre(b), u => {
      const x = fstG(u);
      return eqJ(A, x, ['y', 'p'], (y, p) => eqG(fibre(y), point(y), member(A, A, id, y, x, p)),
        refl(fibre(x), point(x)), b, sndG(u));
    }));
  }));
}

/** The centre selects the inverse and counit. The contraction supplies the unit. */
export function inverseDataOfEquiv(A: Term, B: Term, e: Term): Term {
  const f = fstG(e);
  const centre = (y: Term) => fstG(appG(sndG(e), y));
  const g = lamG('y', B, y => fstG(centre(y)));
  const eta = lamG('x', A, x => {
    const y = appG(f, x), fibre = homotopyFibreG(A, B, f, y);
    const u = member(A, B, f, y, x, refl(B, y));
    return eqAp(fibre, A, lamG('p', fibre, fstG), centre(y), u,
      appG(sndG(appG(sndG(e), y)), u));
  });
  return mkInverseData(A, B, f, g, eta, lamG('y', B, y => sndG(centre(y))));
}

export function isSetFromEquiv(A: Term, B: Term, e: Term, isSetB: Term): Term {
  return isSetFromInverseData(A, B, inverseDataOfEquiv(A, B, e), isSetB);
}

// p followed by q, in traversal order.
function then(A: Term, x: Term, y: Term, z: Term, p: Term, q: Term): Term {
  return eqTrans(A, x, y, z, q, p);
}

// Naturality of h : k ~ id, proved by induction on the supplied edge.
function natural(A: Term, k: Term, h: Term, x: Term, y: Term, p: Term): Term {
  const kx = appG(k, x), hx = appG(h, x);
  return eqJ(A, x, ['z', 'q'], (z, q) => eqG(eqG(A, kx, z),
    then(A, kx, appG(k, z), z, eqAp(A, A, k, x, z, q), appG(h, z)),
    then(A, kx, x, z, hx, q)), refl(eqG(A, kx, x), hx), y, p);
}

// Naturality at h x followed by propositional right cancellation.
function naturalAtSelf(A: Term, k: Term, h: Term, x: Term): Term {
  const u = appG(k, x), v = appG(k, u), hx = appG(h, x);
  const left = eqAp(A, A, k, u, x, hx), right = appG(h, u);
  const goal = eqG(eqG(A, v, u), left, right);
  const cancel = eqJ(A, u, ['z', 'r'], (z, r) => arrG(
    eqG(eqG(A, v, z), then(A, v, u, z, left, r), then(A, v, u, z, right, r)), goal),
    lamG('p', goal, p => p), x, hx);
  return appG(cancel, natural(A, k, h, u, x, hx));
}

// For f, g, eta, eps from chosen inverse data, adjust eps to
// eps'(b) = eps(f(g b))^-1 · ap f (eta(g b)) · eps(b).
export function adjustCounit(A: Term, B: Term, f: Term, g: Term, eta: Term, eps: Term): Term {
  return lamG('b', B, b => {
    const x = appG(g, b), y = appG(f, x), u = appG(g, y), v = appG(f, u);
    return then(B, y, v, b, eqSym(B, v, y, appG(eps, y)),
      then(B, v, y, b, eqAp(A, B, f, u, x, appG(eta, x)), appG(eps, b)));
  });
}

/** ap f (eta a) = eps'(f a). No cancellation is assumed by conversion. */
export function adjustedTriangle(
  A: Term, B: Term, f: Term, g: Term, eta: Term, eps: Term, a: Term,
): Term {
  const gf = lamG('u', A, u => appG(g, appG(f, u)));
  const fg = lamG('v', B, v => appG(f, appG(g, v)));
  const b = appG(f, a), x = appG(g, b), y = appG(f, x), u = appG(g, y), v = appG(f, u);
  const p = eqAp(A, B, f, x, a, appG(eta, a));
  const r = appG(eps, y), inv = eqSym(B, v, y, r);
  const result = eqG(B, y, b), middle = eqG(B, v, y);
  const applyF = lamG('q', eqG(A, u, x), q => eqAp(A, B, f, u, x, q));
  const left = eqAp(A, A, gf, x, a, appG(eta, a)), right = appG(eta, x);
  const swap = eqAp(eqG(A, u, x), middle, applyF, left, right, naturalAtSelf(A, gf, eta, a));
  const suffix = (q: Term) => then(B, v, y, b, q, appG(eps, b));
  const prefix = (q: Term) => then(B, y, v, b, inv, q);
  const step1 = prefix(suffix(appG(applyF, left))), step2 = prefix(suffix(appG(applyF, right)));
  const change = eqAp(middle, result, lamG('q', middle, q => prefix(suffix(q))),
    appG(applyF, left), appG(applyF, right), swap);
  const past = then(B, v, y, b, r, p);
  const slide = eqAp(eqG(B, v, b), result, lamG('q', eqG(B, v, b), prefix),
    suffix(appG(applyF, left)), past, natural(B, fg, eps, y, b, p));
  const loop = then(B, y, v, y, inv, r);
  const contract = eqAp(eqG(B, y, y), result, lamG('q', eqG(B, y, y), q => then(B, y, y, b, q, p)),
    loop, refl(B, y), pathRightInvCancel(B, v, y, r));
  const back = then(result, step1, prefix(past), p, slide, contract);
  return then(result, p, step1, step2, eqSym(result, step1, p, back), change);
}

/** Contract a fibre using the adjusted triangle, then recenter at the
 * original (g b, eps b) so both projections compute on the supplied data. */
export function isEquivByInverse(A: Term, B: Term, f: Term, g: Term, eta: Term, eps: Term): Term {
  const adjusted = adjustCounit(A, B, f, g, eta, eps);
  const fibre = (b: Term) => homotopyFibreG(A, B, f, b);
  const centre = (b: Term, law: Term) => member(A, B, f, b, appG(g, b), appG(law, b));
  return lamG('b', B, b => {
    const contract = lamG('t', fibre(b), t => {
      const a = fstG(t), y = appG(f, a), x = appG(g, y), z = appG(f, x);
      const left = eqAp(A, B, f, x, a, appG(eta, a)), right = appG(adjusted, y);
      const first = eqAp(eqG(B, z, y), fibre(y), lamG('q', eqG(B, z, y), q => member(A, B, f, y, x, q)),
        right, left, eqSym(eqG(B, z, y), left, right, adjustedTriangle(A, B, f, g, eta, eps, a)));
      const second = eqJ(A, x, ['u', 'q'], (u, q) => {
        const v = appG(f, u);
        return eqG(fibre(v), member(A, B, f, v, x, eqAp(A, B, f, x, u, q)),
          member(A, B, f, v, u, refl(B, v)));
      }, refl(fibre(z), member(A, B, f, z, x, refl(B, z))), a, appG(eta, a));
      const atRefl = then(fibre(y), centre(y, adjusted), member(A, B, f, y, x, left),
        member(A, B, f, y, a, refl(B, y)), first, second);
      return eqJ(B, y, ['v', 'p'], (v, p) => eqG(fibre(v), centre(v, adjusted), member(A, B, f, v, a, p)),
        atRefl, b, sndG(t));
    });
    const c = centre(b, eps), d = centre(b, adjusted);
    return contraction(fibre(b), c, lamG('t', fibre(b), t =>
      then(fibre(b), c, d, t, eqSym(fibre(b), d, c, appG(contract, c)), appG(contract, t))));
  });
}

export function equivOfInverseData(A: Term, B: Term, raw: Term): Term {
  const f = fstG(raw), q = sndG(raw);
  return mkTypeEquiv(A, B, f, isEquivByInverse(A, B, f, fstG(q), fstG(sndG(q)), sndG(sndG(q))));
}

// A path in a fibre commutes with the two paths to its base point.
// Specializing its final member to (a,refl) gives the first triangle
// for the actual unit and counit obtained from the contraction.
export function equivTriangle(A: Term, B: Term, e: Term, a: Term): Term {
  const f = fstG(e), b = appG(f, a), fibre = homotopyFibreG(A, B, f, b);
  const witness = appG(sndG(e), b), c = fstG(witness), x = fstG(c), y = appG(f, x);
  const point = member(A, B, f, b, a, refl(B, b));
  return eqJ(fibre, c, ['z', 'p'], (z, p) => {
    const q = eqAp(fibre, A, lamG('u', fibre, fstG), c, z, p);
    const r = eqAp(A, B, f, x, fstG(z), q);
    return eqG(eqG(B, y, b), then(B, y, appG(f, fstG(z)), b, r, sndG(z)), sndG(c));
  }, refl(eqG(B, y, b), sndG(c)), point, appG(sndG(witness), point));
}

// Left cancellation along an actual homotopy to the identity.
// Transporting a moved path back along h recovers the original path.
function recoverPath(A: Term, k: Term, h: Term, x: Term, y: Term, p: Term): Term {
  const u = appG(k, x), v = appG(k, y), hx = appG(h, x), hy = appG(h, y);
  const inv = eqSym(A, u, x, hx);
  const left = then(A, u, v, y, eqAp(A, A, k, x, y, p), hy);
  const right = then(A, u, x, y, hx, p);
  const prefix = (q: Term) => then(A, x, u, y, inv, q);
  const slide = eqAp(eqG(A, u, y), eqG(A, x, y), lamG('r', eqG(A, u, y), prefix),
    left, right, natural(A, k, h, x, y, p));
  const contract = eqAp(eqG(A, x, x), eqG(A, x, y),
    lamG('r', eqG(A, x, x), r => then(A, x, x, y, r, p)),
    then(A, x, u, x, inv, hx), refl(A, x), pathRightInvCancel(A, u, x, hx));
  return then(eqG(A, x, y), prefix(left), prefix(right), p, slide, contract);
}

/** ap g (eps b) = eta (g b) for the very same extracted witnesses. */
export function inverseTriangle(A: Term, B: Term, e: Term, b: Term): Term {
  const f = fstG(e), data = sndG(inverseDataOfEquiv(A, B, e));
  const g = fstG(data), eta = fstG(sndG(data)), eps = sndG(sndG(data));
  const gf = lamG('a', A, a => appG(g, appG(f, a)));
  const fg = lamG('v', B, v => appG(f, appG(g, v)));
  const y = appG(g, b), v = appG(f, y), x = appG(g, v), u = appG(f, x);
  const p = eqAp(B, A, g, v, b, appG(eps, b)), q = appG(eta, y);
  const fp = eqAp(A, B, f, x, y, p), fq = eqAp(A, B, f, x, y, q);
  const eq = then(eqG(B, u, v), fp, appG(eps, v), fq,
    naturalAtSelf(B, fg, eps, b),
    eqSym(eqG(B, u, v), fq, appG(eps, v), equivTriangle(A, B, e, y)));
  const gx = appG(g, u), gy = appG(g, v), goal = eqG(A, x, y);
  const lift = lamG('r', eqG(B, u, v), r => then(A, x, gx, y,
    eqSym(A, gx, x, appG(eta, x)),
    then(A, gx, gy, y, eqAp(B, A, g, u, v, r), appG(eta, y))));
  const lp = appG(lift, fp), lq = appG(lift, fq);
  return then(goal, p, lp, q, eqSym(goal, lp, p, recoverPath(A, gf, eta, x, y, p)),
    then(goal, lp, lq, q, eqAp(eqG(B, u, v), goal, lift, fp, fq, eq),
      recoverPath(A, gf, eta, x, y, q)));
}

/** Equality of the maps is enough for equality of the fibre packages. */
export function equivExt(A: Term, B: Term, left: Term, right: Term, path: Term): Term {
  const maps = arrG(A, B), f = fstG(left), evidence = isEquivMapG(A, B, f);
  const atF = lamG('q', evidence, q => eqAp(evidence, typeEquivG(A, B),
    lamG('p', evidence, p => mkTypeEquiv(A, B, f, p)), sndG(left), q,
    equivEvidenceIsProp(A, B, f, sndG(left), q)));
  return appG(eqJ(maps, f, ['g', 'h'], g => piG('s', isEquivMapG(A, B, g),
    s => eqG(typeEquivG(A, B), left, mkTypeEquiv(A, B, g, s))), atF, fstG(right), path), sndG(right));
}

export function idToEquiv(A: Term, B: Term, p: Term, level = 0): Term {
  return eqJ(grpdU(level), A, ['X', 'q'], X => typeEquivG(A, X), identityEquivG(A), B, p);
}

export function inverseDataPath(A: Term, B: Term, d: Term, level = 0): Term {
  return uaG(level, A, B, fstG(d), fstG(sndG(d)), fstG(sndG(sndG(d))), sndG(sndG(sndG(d))));
}

// Base the decoder at the identity package. Its extra factor acts by
// the identity in both directions. Path induction can now use ordinary
// cancellation at the base point, without any new conversion law.
function identityDecoderLoop(A: Term, level = 0): Term {
  const id = lamG('x', A, x => x), law = lamG('x', A, x => refl(A, x));
  return uaG(level, A, A, id, id, law, law);
}
export function equivPath(A: Term, B: Term, e: Term, level = 0): Term {
  const U = grpdU(level);
  return then(U, A, A, B, eqSym(U, A, A, identityDecoderLoop(A, level)),
    inverseDataPath(A, B, inverseDataOfEquiv(A, B, e), level));
}

export function pathRoundTrip(A: Term, B: Term, p: Term, level = 0): Term {
  const U = grpdU(level);
  return eqJ(U, A, ['X', 'q'], (X, q) => eqG(eqG(U, A, X), equivPath(A, X, idToEquiv(A, X, q, level), level), q),
    pathRightInvCancel(U, A, A, identityDecoderLoop(A, level)), B, p);
}

export function equivalenceRoundTrip(A: Term, B: Term, e: Term, level = 0): Term {
  const U = grpdU(level), p = equivPath(A, B, e, level);
  const agree = eqJ(U, A, ['X', 'q'], (X, q) => eqG(arrG(A, X), fstG(idToEquiv(A, X, q, level)),
    lamG('x', A, x => coeG(level, A, X, q, x))), refl(arrG(A, A), lamG('x', A, x => x)), B, p);
  return equivExt(A, B, idToEquiv(A, B, p, level), e, agree);
}
