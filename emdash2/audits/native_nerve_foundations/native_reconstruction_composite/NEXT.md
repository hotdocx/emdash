# Remaining endpoint computation

The whole composite H ∘ O(S), its whole comparison with the paired Sigma
action, and evaluation of that comparison on the original transport are
checked. Admission to the original moving fibre still leaves two image
comparisons. The leaf equality and its changed-input control have therefore
not been reached.

First compare H[S[e]] with H[S[(a,h)]] using the existing exact native
endpoint proof `native_sigma_endpoint_pair_path`. This uses ordinary image
congruence; it does not require H to reflect equality. The constructor pair
then exposes the existing Sigma-map and total base-change beta rules. Keep
the original e and maps in the comparison; do not replace the original
readback by a differently typed arrow.

The remaining fibre image should be investigated through the existing
strict fibre-variable action, rather than a new strictness requirement on
FF. In the active source, `fdapp1_int_tgt_arrow` is already a
`StrictTransfor` in v. The proposed derived observation is:

```
a = E[p](u)
c = D[p](FF[x](u))
F = Fibre_func(FF,y)
λ = fdapp1_int_cell(FF,p,u)

fdapp1_int_hom_func(FF,p,u,v)
  ≐ precomp(λ) ∘ F₁(a,v)

fdapp1_int_hom_fapp0(FF,p,u,α)
  ≐ F[α] ∘ λ.
```

Here λ is the existing extracted cell c → F[a], not a new parameter or
supplied comparison. This observation has **not yet been checked**. Keep
the intrinsic action as the operational owner; use the actual `Fibre_func`
and its Hom action, not a separately declared image operation. FF remains
lax across the base. Its post/left cell is not replaced by an identity.

A concrete route is to evaluate the strict v-transformation at a fixed
index p. The existing index classifier is
T(Functor(I,T(Cat_cart))), so its fixed-p evaluation is the transpose of
the ordinary fixed-object evaluator. The already-checked
`native_strict_naturality_hom_path` and
`native_strict_curve_naturality` provide whole naturality comparisons.
The transported-identity fold then recovers the actual extracted λ.
Check the whole comparison and its first actual consumer before reflecting
any additional equation into unification.

For the native instance, keep the original `tapp1_at_transf`, its actual
component functor and the supplied higher cell. The observation is intended
to compute the endpoint image; it does not by itself establish the full
index naturality or higher-cell reconstruction. The original raw right
factor, moving-cell readback and whole negative-index action remain required.
