# Explicit unifier types and compiled-cache qualification

Date: 2026-11-17 UTC
Status: core and five library repairs installed; scoped compilation and combined consumers pass; broader CI/frontend gates remain open
Plan: [nerve MVP promotion](../../../../docs/EMDASH_NATIVE_NERVE_MVP_PROMOTION_PLAN.md)
Baseline: `80b616200ac0243637b242c4067ddc2d314b62c4`

The installed core passes source checking but `check -c` asserts in
`Sign.unlink`, at `src/core/sign.ml:198`, when saving the signature. That line
handles **`Plac` (an unelaborated placeholder), not `Meta`**. The initial
metavariable diagnosis in the promotion manifest was inaccurate. The original
failure and its logs remain evidence; this correction does not turn that run
into a pass.

The pinned checker scopes an omitted RHS lambda domain to `Plac true` in
`src/parsing/scope.ml`. Custom unifier results are elaborated when used by
`try_unif_rules` in `src/core/unif.ml`; their stored rule bodies are not ordinary
fully elaborated definitions. The signature writer rejects `Plac` while
traversing those rules. Core comparison rules contain eight omitted lambda
domains and seven explicit inferred carrier slots in one precomposition rule.
The latter already existed before MVP installation.

The [candidate patch](explicit-unifier-types.patch) spells out exactly those
types. It preserves the LHS patterns, all compared data, result constraints,
public declarations, operational definitions, and runtime rules. The product
carriers are the same ones already written in the adjacent
`hom_precomp_along_fapp1_comp_prod_path` declaration. It adds no comparison,
axiom, constructor or operational proof argument.

The unchanged pinned checker accepts and serializes this candidate with SR
and warnings enabled: **108.088s / 476,480 KiB**, 180s/2GiB, receipt
`20261117T094229Z-3bdbdce44b14498bb56e902869eae0dc`. The generated core object
is 1,585,493 bytes. The complete 275-source MVP qualifier then loads that fresh object and
passes in **262.808s / 1,064,932 KiB**, receipt
`20261117T094548Z-00508a11de324e8ebb9e94a08cf3e157`. The receipt records
the compiled object as an input. Its 709 additional critical-pair and five
pattern reports, together with the core inventory, reproduce the source-only
MVP totals. The core warning categories, term heads and rule families are
unchanged. The complete existing central diagnostic also passes with the compiled core:
**638.976s / 2,675,276 KiB** at 1500s/4GiB, receipt
`20261117T095149Z-63b16f92c0cb4040b232f2defc9fd96d`. Host available memory
was 9,464 MiB before selecting that already measured central profile. The
qualified core annotation repair is now installed. The library repair below
has its own consumer evidence; full CI remains a separate gate.

## Replay inputs

The baseline core SHA-256 is
`3e125389e5b716dee0b53fac47c90ae03862ed20b81f5cf12c963d5cab8186e9`.
Applying the patch gives
`9d2e502ecb91ba1f80026644df49810332dfcdab77a22dbd2f6917b5b9019427`.
The exact candidate hash is recorded in `verification.json`; check it there
before replay. Use the baseline Git source, not an unreviewed current owner.

Run `python3 emdash2/audits/native_nerve_foundations/mvp_cache_serialization/prepare.py`
from the Git root. It copies only top-level and reviewer LP sources plus the
package file from the pinned Git commit into a fresh ignored directory, applies
the patch and verifies the candidate hash. It does not run a checker. Use the existing
`run_lambdapi.py --compile` on that copy, using the pinned checker, 180s/2GiB,
`OCAMLRUNPARAM=o=20,v=1024`, warnings and subject reduction. The full production
consumer is `examples/native_nerve_mvp_qualification.lp`, with 900s/2GiB.
No checker patch is selected.

The two tiny `.lpfragment` files isolate the omitted-domain serialization
case. With the pinned checker, the untyped source passes source checking,
fails compilation at `Plac`, and the typed source compiles. All three finish
in under 0.1s. They are checker diagnostics only, not mathematical library interfaces.
A diagnostic-only checker copy was also used initially; it changed error
reporting, not checking, and is not a qualification binary.


## Library owner qualification

The [inventory](library-candidate-inventory.json) records five affected owners.
The [selected candidate patch](library-owner-repair.patch) is distinct from the
[first unselected trial](unqualified-library-candidates.patch). It is prepared
by `prepare.py --library`; the script verifies every before/after owner hash.
All five owners compile. The combined consumer gate passes and the repairs
are installed with the exact qualified bytes.

| Owner | Compilation evidence (90s / 2GiB) |
| --- | --- |
| Adjunction mates | 52.775s / 670,940 KiB |
| Diagram evaluation | 57.283s / 679,624 KiB |
| Transformation graph | 22.217s / 750,052 KiB |
| Window-column usability | 35.238s / 910,160 KiB after the owning-pattern correction below |
| Pullbacks | 17.873s / 927,264 KiB |

The first four occur in existing compile-based validation groups. The pullback
owner has the same carrier omission but is outside those groups. The selected
patch spells out carriers from existing declarations. It preserves ordinary
runtime rules, operational definitions and public theorem statements.

The window-column owner required an additional mechanical migration. The
initial 90s attempt times out in an import; its 180s retry reaches an unsolved
whole diagram-action comparison. The original unmodified window file also
fails under the new core (39.526s / 871,396 KiB), so the source failure cannot
be attributed only to the first capped-RHS trial.

The MVP kernel now refines `fdapp1_int_presheaf_arrow(strict_transfor(U),…)`
to `strict_transfor(fdapp1_int_presheaf_cart(U,…))`. The two old window
comparison patterns still expect the pre-refinement form. The selected patch
matches the existing Cartesian constructor while retaining the same displayed
map, endpoints, fixed identity and whole reference diagram constraints. It
keeps the original `fapp0(comp_cat_cov_fapp1_func(…))` semantic body, supplying
its carrier types explicitly. No new comparison clause or equality argument
is introduced. The original reviewer passes (42.247s / 927,264 KiB), including
both projection orders, arbitrary-arrow observations and unrelated-map
negatives.

The [combined consumer](compiled-consumers.lpfragment) checks the complete
MVP first, preserving its pre-η controls, followed by the existing adjunction,
diagram, graph, pullback and window reviewers. The 468-input scope (362 sources/package inputs and 106 compiled objects)
first exhausts 2GiB while loading the final window reviewer, after the MVP and
other reviewers have passed. The exact same inputs pass at **900s/3GiB** in
**270.172s / 1,463,256 KiB**, receipt
`20261117T103638Z-4e1f1686449d4d279a40384ec07354f4`. The RSS field is the
runner's maximum-child measurement, not a bound on total address space.
Available host memory was 7,845 MiB before the retry. No default, formal
source, checker, SR or no-swap setting changed for that retry. The original
2GiB allocation failure remains recorded. Full semantic CI and frontend
integration remain separate gates.


## Registered production gate

The normal `SPECIAL_HOMOLOGY_WINDOW_FAMILY_CHECK_FILES` recipe now passes
on the installed source: eight registered targets, 116 source/package inputs,
116 completed fresh checker invocations including prerequisites and the
recipe's additional reviewer, **1523.145s total**, receipt
`20261117T104754Z-267eb89bbd43474abf2e5f382974c1a0`. Every child uses its
registered 2GiB profile; the total is not a per-owner duration. This qualifies
the actual production recipe, not only the audit package. The production
central staged check is the next active gate; full CI remains unfinished.


The central production stage subsequently reaches the unchanged
`one_cat_terminal_adjunction_families` owner and allocation-fails at 2GiB.
An exact-input 3GiB retry passes in 33.216s / 1,880,740 KiB, with SR, warnings
and timings. Its first Hom-isomorphism definition accounts for 25.10s. The
owner now selects the existing `action-profile-3g-90s` profile; no source,
default limit, checker or other target profile changes. The stage resumes
from the already checked dependency objects. This is a measured resource
qualification, not a theorem or a general performance result.


The registered central production stage is now complete: all 139 LP owners
compile, and the final diagnostic passes in 43.533s / 2,230,924 KiB at its
existing 1500s/4GiB profile, receipt
`20261117T120702Z-dfa0cd919d16451fa05132d702ddedd5`. The final receipt records
140 source/package inputs and 138 compiled parent objects. Final-target time
excludes earlier parent compilation. The second measured override is
`one_cat_homology_family_comparison` at 3GiB/180s after a preserved 2GiB
allocation failure; its exact-input retry passed in 103.304s. Both overrides
leave the mathematical source, normal defaults and other profiles unchanged.
The broader formal suite and frontend integration are not established by this
central gate.
