# Recursive native simplex encoding by terminal joins

Date: 2026-10-29
Status: qualified isolated internal all-degree encoding with structural Cartesian admissions; reverse/inverse/index and promotion gates remain open
Owner: [native core outline](../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Predecessor: [whole join realizer](../base_constant/README.md)

This tranche connects the actual join realizer to the independently defined
native simplex recursion. It does not redefine native simplexes as diagrams,
assume inverse maps, or add boundary/equality inputs to the operations.

## Admission boundary

Two [structural Cartesian naturality owners](admission.lpfragment) internalize
already constructed component maps, for the coefficient universe Cat_cart:

```text
walking : N_coeff ⇒ G_I
join(S) : Step(G_S) ⇒ G_Join(1,S).
```

Their components are the existing native walking encoder and the derived
whole join realizer. These are strict transformations across the coefficient
parameter C. They do not strictify the ordinary lax transformations inside
G_S(C), the native universal arrow, or the original square filler. Their
whole Cartesian naturality is an explicit structural admission, not a theorem
inferred from fixed-C components. The recursion below is derived relative to
these two admissions, which remain part of the audit's mathematical contract.
No coefficient-equivalence or nerve-inverse admission is made.

## Actual internal recursion

Let H_0=N_coeff, H_(n+1)=Step(H_n), as already implemented independently.
Set S_0=I and S_(n+1)=Join(1,S_n). The [encoder](encoder.lpfragment) defines

```text
Gamma_0 = walking
Gamma_(n+1) = join(S_n) ∘ Step(Gamma_n)
Gamma_n : H_n ⇒ G_(S_n).
```

This is one Lambdapi Nat elimination with a dependent coefficient-map type.
Its component at C is a whole functor NS_(n+1)(C)→G_(S_n)(C). The all-degree
map uses the existing constant-diagram functor for dimension zero and these
components in positive dimensions. Degree-zero, degree-one and degree-two
shape computations check in the first isolated run, receipt
`20261029T151750Z-0839e25ffff84f6ab006e08d5e6dd917` (91.963s).

The qualification checks the actual successor component, variable-n
whole C-naturality through the admitted profiles, iterable Hom action, and a
whole consumer from genuine C 3-cells to geometric join diagrams. A changed
3-cell input is rejected by the encoded construction. The native
3-cell producer is an exact prefix of the earlier qualified producer. Its
existing strict-functor image comparison is reused at the same core owner.
The action-derived geometric join-cell readback is still separate; a typed
whole consumer alone will not close that obligation.

## Qualification and remaining scope

The combined **100-input** scope passes with subject reduction in
**90.240s / 446,596 KiB**, receipt
`20261029T152905Z-84d017606d204143bd071b4a3d16f2d0`. The 180s / 2GiB,
serial, no-swap and file-limit profile is unchanged. The new admission
projection rules have no unreviewed compound inferred slots; the generic
strict-functor image comparison is reused from the earlier native 3-cell
qualification. Source-pinned assembly reproduces the checked closure.
The 98-input existing-dependency baseline passes in 89.107s.
Both inventories have 2,545 critical-pair and
181 replaceable-pattern reports, with exactly the same raw locations,
term heads and rule families and no parser issues. Neither new admission
projection adds a warning. This is a local interaction result, not a global
confluence claim.

The source remains NS_n(C), not a geometric or record definition. The target
uses the explicit iterated terminal-join shapes, with no asserted identification
of all their higher cells or indexing operations with another simplex model.
The 3-cell consumer and its noncollapse control do not establish the separate
image computation for the join's extracted cross cell. The degree-zero map
is Δˣ at Terminal; the earlier cubical zero inverse does not transfer to this
presentation without its whole comparison.

The parent replay provides `join-recursive-encoder` for the first construction,
`join-recursive-core` for the combined scope and `join-recursive-dependencies`
for the independent same-order baseline. Exact structural admissions
and derived operations are recorded in the verification manifest. The old
native producer prefix is unchanged. No additional inverse, filler,
boundary equation or strictness witness is supplied alongside the native input.

Next construct/qualify the uniform reverse map using actual join observation
and the required native totalization interface, then address the retained
inverse and cell-comparison obligations. Common-index/degeneracy work and
production/frontend promotion retain their separate gates. Production, main
and checker defaults are unchanged.
