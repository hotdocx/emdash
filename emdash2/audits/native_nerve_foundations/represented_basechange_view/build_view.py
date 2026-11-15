#!/usr/bin/env python3
"""Emit the proof-time view of the independently derived whole frame square.

The residuals use only existing core operations, expanded from the checked
negative Sigma evaluator. Every represented parameter is retained; ordinary
composition preserves any common reindexing. This is not a proof checker.
"""
from pathlib import Path
import argparse

HERE = Path(__file__).resolve().parent


def app(head, *args):
    return '(' + head + ' ' + ' '.join(args) + ')'


def comp(a, b, c, g, f):
    return app('@comp_cat_fapp0', a, b, c, g, f)


def op(a):
    return app('Op_cat', a)


def r(a):
    return app('CoAbove2_cat', a)


def o(a):
    return app('TotalOp_cat', a)


def cart(a, b):
    return app('Functor_cart_cat', a, b)


def func(a, b):
    return app('Functor_cat', a, b)


def sigma(k, e):
    return app('@Sigma_cat', k, e)


def hom(c, k, f, x):
    return app('@hom_', c, k, f, x)


def rfun(a, b, f):
    return app('@CoAbove2_func', a, b, f)


def ofun(a, b, f):
    return app('@TotalOp_func', a, b, f)


def frame_parts(k, c, f, x, y, point, v):
    ey, ex = hom(c, k, f, y), hom(c, k, f, x)
    a, b = sigma(k, ey), sigma(k, ex)
    hc = app('Hom_cat', cart(k, 'Cat_cart'), ey, ex)
    pair = app('Struct_sigma', point, v)
    evaluation = rfun(func(op(a), op(b)), op(b), app('@fapp0_func', op(a), op(b), pair))
    inclusion = rfun(cart(op(a), op(b)), func(op(a), op(b)), app('Functor_cart_include', op(a), op(b)))
    duality = rfun(op(cart(a, b)), cart(op(a), op(b)), app('Op_func_func', a, b))
    sigma_hom = ofun(hc, cart(a, b), app('@fapp1_func', cart(k, 'Cat_cart'), 'Cat_cart',
                                      app('Sigma_coeff_func', k), ey, ex))
    observer = comp(o(cart(a, b)), r(cart(op(a), op(b))), o(b),
                    comp(r(cart(op(a), op(b))), r(func(op(a), op(b))), o(b), evaluation, inclusion),
                    duality)
    sigma_curve = comp(o(hc), o(cart(a, b)), o(b), observer, sigma_hom)
    domain = app('Hom_cat', c, x, y)
    tele = ofun(domain, hc, app('@hom_int_precomp_tele_func', c, k, f, y, x))
    return inclusion, duality, sigma_hom, sigma_curve, comp(o(domain), o(hc), o(b), sigma_curve, tele)


def build():
    k, c, f, x, y, point, v = '$K', '$C', '$F', '$x', '$y', '$k', '$v'
    inc, dual, shom, _, _ = frame_parts(k, c, f, x, y, point, v)
    identity = app('@id_func', c)
    _, _, _, target, _ = frame_parts(c, c, identity, x, y, app('@fapp0', k, c, f, point), v)
    output = o(sigma(c, hom(c, c, identity, x)))
    index = o(app('Hom_cat', c, x, y))
    source_hom = o(app('Hom_cat', cart(k, 'Cat_cart'), hom(c,k,f,y), hom(c,k,f,x)))
    target_hom = o(app('Hom_cat', cart(c, 'Cat_cart'), hom(c,c,identity,y), hom(c,c,identity,x)))
    return f'''// Derived total-dual represented-frame base-change square. Its independent
// whole derivation is recorded in native_precomposition_assembly/. Ordinary
// composition handles subsequent reindexing; no context-specific rule is used.
// Keep the actual base map, point and every non-evaluation factor. The target
// prefix is the complete canonical Sigma evaluator. This is proof-time only.
// lhs-audit: keep Cat_cat and outer categories -- the common index and the
// two distinct Cartesian Hom parameter categories are checked explicitly.
unif_rule @comp_fapp0 Cat_cat $I $H $N
    (@comp_fapp0 Cat_cat _ _ _
      (@comp_fapp0 Cat_cat _ _ _
        (@comp_fapp0 Cat_cat _ _ _
          (@comp_fapp0 Cat_cat _ _ _
            (@CoAbove2_func _ _ (@Op_func _ _ (@sigma_pullback_total_func $K $C $F $E)))
            (@CoAbove2_func _ _ (@fapp0_func _ _ (Struct_sigma $k $v))))
          $Inc)
        $Dual)
      $SigmaHom)
    (@CoAbove2_func _ _ (@Op_func _ _ (@hom_int_precomp_tele_func $A $B $G $y $x)))
  ≡ @comp_fapp0 Cat_cat $I0 $H0 $N0 $Prefix0
      (@CoAbove2_func _ _ (@Op_func _ _
        (@hom_int_precomp_tele_func $C0 $C1 (@id Cat_cat $C2) $y0 $x0)))
  ↪ [ $A ≡ $C; $B ≡ $K; $G ≡ $F;
      $C0 ≡ $C; $C1 ≡ $C; $C2 ≡ $C; $y0 ≡ $y; $x0 ≡ $x;
      $I0 ≡ $I; $N0 ≡ $N;
      $E ≡ {hom(c,c,identity,x)};
      $I ≡ {index}; $H ≡ {source_hom}; $H0 ≡ {target_hom}; $N ≡ {output};
      $Inc ≡ {inc};
      $Dual ≡ {dual};
      $SigmaHom ≡ {shom};
      $Prefix0 ≡ {target} ];
'''


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    value = build()
    if args.write:
        (HERE / 'view.lpfragment').write_text(value)
    else:
        assert (HERE / 'view.lpfragment').read_text() == value
    print(f'Whole represented-frame view verified: {len(value.encode())} bytes')
