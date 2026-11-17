# Sigma sections: preserve the higher mapping profile

Date: 2026-10-26
Status: native correction installed; affected frontend and late aggregate repairs pass focused/native checks; final integration remains open
Parent: [foundations goal](EMDASH_STRICT_FUNCTOR_DUALITY_FOUNDATIONS_PLAN.md)
Application: [native nerve continuation](EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Baseline: `81157237`, core SHA-256 `70b7a550b6d932dcfca561300b3ac0cf37f28dfca14afc2429249141eff5182e`
Evidence: [profile audit](../emdash2/audits/pi_sigma_section_profile/README.md)

## Reason for this correction

The native section reconstruction exposed a retained uncurrying identification:

```text
Pi_cat(Sigma_cat(R), Sigma_proj1_pullback_catd(R,D)) ≐ Functord_cat(R,D).
```

With the current `Cat_cart` coefficients, displayed modifications have strict
fibre components. General transformations between the Sigma sections have a
broader profile. The finite audit gives 38 strict and 47 lax transformations
between the same ten walking-arrow functors, and a representable-family
extension exhibits the same missing fibre naturality. This rules out the
unrestricted canonical whole-category identification under the intended
semantics. It does not refute the forward uncurrying functor or the native
nerve comparison.

The identification predates the migration: the old coefficient was `Cat_cat`
and `tdapp0_fapp0` returned an ordinary `Transf`. The migration changed the
coefficient to `Cat_cart` and the component to `StrictTransfor`, while retaining
the old whole-category/object/next-Hom identifications. This is a local
profile correction, not a new strict-versus-lax default decision.

## Selected interface

Retain the existing whole forward functor and its computational ladder:

```text
sigma_functord_sec_func(R,D)
  : Functord_cat(R,D) → Pi_cat(Sigma_cat(R), Sigma_proj1_pullback_catd(R,D)).
```

Retire the unrestricted category comparison, object-classifier fold and
next-Hom fold that identify the two sides. Section morphisms keep their Sigma
base. A caller that has a displayed map uses `sigma_functord_sec` explicitly.
The ordinary defaults, lax base comparisons of FF, Cartesian family
coefficients, dualities and identity/relative Homd interface remain as selected.

## Work and acceptance

| Stage | Required work | Evidence / remaining boundary |
| --- | --- | --- |
| SP-0 | Check the finite profile witness and inventory the exact inherited clauses | Finite strict 2-category laws and lax coherence pass; source history confirms the coefficient change. No Empty derivation or global consistency claim. |
| SP-1 | Correct the owning core in isolation | Three broad identifications removed; path induction returns the existing forward section constructor; its reflexive proof is simplified and the obsolete comparison removed. Full core passes with subject reduction. |
| SP-2 | Preserve actual consumers and reject implicit retyping | Projection, recursive Sigma-Hom and transitivity reviewers pass; whole forward Hom action remains; implicit category/carrier retyping is rejected. The previously failing generic section identity view now passes. |
| SP-3 | Replay the current native consumer | The common totalization prefix passes with the corrected core, a plain typed identity view and no added section-identity comparison. The native inverse remains unresolved. |
| SP-4 | Qualify central and affected library/reviewer scopes | Complete central/groupoidal gate passes in 537.190s / 2,550,112 KiB under 900s/4 GiB. Central assertions remain 2,441 (2,158 positive/283 negative). The two earlier failures and all focused repairs are retained. |
| SP-5 | Integrate the qualified native correction and its consumers | Four native files exactly match the checked outputs; fresh core/focused consumers, registry, LHS audit, catalog, TOC and report headers pass. All 141 original central source/package inputs rehash. Frontend adaptation remains required; old pins and deferred final-integration obligations are retained. |
| SP-5F | Adapt the affected frontend semantics, separately from native NF-1 | Explicit forward-section repair checkpointed at `ddf405a7`. Selected native conformance passes (54 assertions plus 13 cases / 256 assertions). The completed shared run has 13 failures; all now have passing focused dispositions (48 passed / 6 optional skips), including the current-native stress oracle. Final shared integration remains unqualified. |
| SP-6 | Update the affected exposition and later resume the native inverse | Clarification and installed-source status complete in book 0.10.2-dev / overview 0.4.2-dev, with owning checks and visual review. Frontend/final integration and native reconstruction remain open. |

The direct lexical inventory names the core, central checks, cubical square
total, structured groupoidal J and path-induction transitivity. The cubical
owner already uses the forward constructor. This is a starting inventory;
the central import closure and actual failed consumers decide any additional
scope.

The central test changes have specific meanings: unqualified whole-category
and carrier identifications become rejection controls; the section Hom keeps
its Sigma base; path-induction values use the explicit forward constructor.
These negatives do not claim that every guarded special case lacks an
equivalence. Any stronger special-case comparison needs its own profile and
actual maps. Existing leaf transport and composition observations are retained.

The completed [warning review](../emdash2/audits/pi_sigma_section_profile/warning_comparison.json)
finds four removed critical-pair warnings and no added rule families. The
native replay has the same four-warning reduction. Neither count is a
confluence theorem. Exact source assembly for every retained replay mode is
verified independently of running another checker.

The [targeted prose inventory](../emdash2/audits/pi_sigma_section_profile/prose_inventory.json)
finds that the article's `(y,p)` section-evaluation route already agrees with
the corrected interface. The current manuscript update clarifies the higher
profile and explicit forward constructor, and replaces the legacy whole
equality as the Foundations report's expository contract. The subsequent native
installation is recorded separately from frontend/final integration. No broad
chapter redesign is indicated.

## Frontend resumption review, 2026-11-17

The preserved eighteen-file candidate remains an applicable starting point:
all active file hashes equal its recorded preimages, and
`git apply --check --unidiff-zero` succeeds. No frontend source or source pin
has been changed by this review. Its old 13-pass/1-skip result remains partial
historical evidence, with no native conformance or shared aggregate result.

The current native `sigma_functord_sec` and `sigma_functord_sec_func` still
have the injective forward-only declarations and object projection used by
the candidate. The reviewed nested surface-lowering branches already construct
`sigma_functord_sec` explicitly; removing their obsolete classifier-equality
prerequisite labels does not require introducing another coercion mechanism.
The active adaptation should remove the retired whole-category, object and
next-Hom identifications, reuse the existing forward owner earlier in the
binder closure, and route actual PathInd results through it. It must not
restore a reverse conversion for arbitrary Sigma sections.

The [focused resumption baseline](../emdash2/audits/pi_sigma_section_profile/frontend_resumption_2026_11_17.json)
now finishes with **28 passed / 1 failed / 2 optional native checks skipped**
in 169.488s, with a 2GiB no-swap process scope and 1GiB V8 old-space cap.
The failure is the displayed-chain native source pin, still at `70b7a550…`
against current `9d2e502e…`. The passing tests retain their historical profile;
they do not qualify the removed native identifications. No pin or frontend
source is changed. The central native production gate has now passed.

### Active frontend implementation, 2026-11-17

The reviewed candidate is now applied in the goal worktree; it is not yet
checkpointed or fully qualified. The active binder closure omits the retired
classifier proof rule and the two object/next-Hom runtime collapses. It owns
the existing forward section constructor earlier, and fixed-source PathInd
returns that explicit section. Generic LF/checker code and native LP source
are unchanged by this frontend slice.

TypeScript typechecking and changed-file lint pass at their recorded inputs;
the full shared gate supplies the final replay. The updated
PathInd case checks both the forward section value/type and rejection of
implicit retyping of its unwrapped covariance map. Chain metadata now verifies
that the section owner is inherited rather than redeclared.

Native conformance passes for the forward section (including its whole Hom
action), fixed-source PathInd signatures/bodies/computations, and emitted
recursive chain maps/cells. The chain's first emission attempt exposed a
metadata collection issue: it collected only the final binder declaration
phase. Existing conformance collectors now gather all checked binder phases;
no backend-name substitution or generic serializer change was introduced.
The displayed-transformation/chain consumer replay passes 14 cases with one
optional native skip. A wider focused run found five stale metadata/demo
expectations; after correcting them, all 25 cases in their four owning suites
pass. These are bounded results, not a new aggregate result.

The [source inventory](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/source_review.json)
compares 23 selected native declarations: 22 are unchanged, while one uses
the definitionally equivalent `Obj(Hom_cat(…))` presentation of `Hom(…)`.
This lexical inventory is not a runtime/proof-rule qualification. Selected
clause review and five successful native receipts qualify 54 assertions for
the binder forward map, PathInd, recursive chain and displayed transformations,
including whole Hom action and rejected implicit retyping. Their selected
pins now name `9d2e502e…`; ancestor pins are not silently advanced.

The shared frontend gate also includes existing live-pin scopes. Their review
inventories 104 declaration rows across 34 module specifications; every
complete selected declaration is unchanged from `f0e22340`. The mixed-ladder fixture
exposed missing phase linkage, stale handwritten variable types and
independent-inference issues. It now emits actual checked metadata. A minimal
opposite-Hom action diagnostic confirms that its bare comparison fails during
carrier inference while an explicitly typed whole definition and comparison
pass (`20261117T151153Z-65318904bd48433fa051c508c2f725fc`). The complete typed
fixture proceeds past this comparison, then exposes an actual normalization
mismatch at `categorical.mixed-action.represented-coefficient-object`:
the transfer selects `Homd_coeff_rep(F)`, while native Cartesian
`hom_postcomp_fapp0` reduces to its ordinary composition body. A minimal replay
reproduces it (`20261117T151639Z-921cef5347a94b3c86d5db91aaaae805`). Both the
general native composition rule and the later represented specialization
already occur at `f0e22340`; this is not evidence of a newly introduced nerve
failure. The transfer now returns the actual native composition body in this
one rule; the stable represented constructor and its distinct proof-time view
are retained. The complete mixed fixture passes, including all whole redex
comparisons and the identity/general-FF ladder
(`20261117T152221Z-4cf874f94e144475880012a044c30fde`, 101 assertions).
All thirteen selected native cases now pass, with 256 assertions. Their exact
receipts, reviewed source dispositions and the eight advanced pin files are
recorded in [live-pin qualification](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/live_pin_qualification.json).
No native rule or generic checker has changed. The earlier failing evidence is
preserved; no runtime assertion was weakened to a proof-time test.
The historical ND acquisition contract remains pinned to its own source.

After the typed-fixture adjustment, TypeScript typechecking, the changed
fixture's lint and exact diff hygiene pass. The final 26-suite focused replay
passes **140 cases / 18 optional native skips** in 258.170s. The shared
`check:ts` gate is now running once, with the earlier measured 7200s cumulative
headroom, a 2GiB Node heap and a 4GiB no-swap process scope. This changes no
repository default and is not a Lambdapi resource-profile change.

The first shared gate completed workspace, registration, typecheck and lint,
then finished **1,808 passed / 31 failed / 63 skipped** in 2,230.532s of test
execution. Its 1,068 executable inputs did not drift. The
[aggregate record](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/aggregate_initial.json)
preserves the exact snapshot and failure groups; this was not a green run.

The subsequent bounded repairs retain the actual weakening and PathOut
computations while rejecting the retired classifier identification. Historical
PathOut v2–v4 review data now validate their frozen provider metadata; the
current five-definition transfer has no inherited Sigma/Pi proof provider.
Its path-induction result is the explicit forward section. The affected
12-suite replay passes 72 cases with one stale revision-label assertion, then
that corrected assertion passes separately. Native base-owner, weakening and
PathOut replays pass all three cases, with 61 assertions.

Four remaining live source bindings are reviewed through 55 unchanged native
declaration/inductive commands and the current canonical export. The article
materializer is rebound to the already-revised October draft after verifying
both diagram bodies unchanged; the article and proof sources are not edited.
Those binding/CLI scopes pass all 72 cases. The sparse-file negative had
required 64 MiB + 1 byte; a 128MiB parent Node file cap admits that fixture
while remaining bounded. Lambdapi keeps its separate 64MiB cap.

The two deferred reviewer captions also exposed stale actual fixtures. Joint
application and nested exchange now use the existing Cartesian mapping
category; fixed-inner evaluation retains its ordinary mapping category. All
11 browser-reviewer tests pass. No generic checker or native owner changes.
The [follow-up record](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/aggregate_followup.json)
collects these dispositions and receipts.

All reported aggregate failures now have passing focused dispositions. The
corrected shared run reported **1,839 passed / 63 skipped**, but its main
worker then exhausted the configured 2GiB V8 heap. Its final summary therefore
includes one failed worker and the gate exits nonzero; this is not a green
aggregate. Inputs did not drift. The GC log retains approximately 2046MiB
after collection at the 2048MiB cap. See the
[heap-boundary record](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/aggregate_heap_boundary.json).

The source-identical 3GiB Node replay completed under the unchanged 4GiB
no-swap process scope, 7200s deadline and 128MiB file cap: **2,890 passed /
13 failed / 105 skipped**, 3,008 tests in 3,679.169s. There was no heap failure.
The [complete-run record](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/aggregate_3g.json)
preserves the snapshot and remaining cases. This run reaches later registered
tests beyond the earlier heap-limited report; the earlier passing-case count
was not complete-suite qualification. No code or defaults changed for replay.

Those thirteen cases are now repaired in their owning scopes. The isolated
2B stress types use the current Cartesian family coefficient, explicit
`Pi_func` after `Functor_cart_include`, and strict fibre components viewed
through `strict_transfor`. The native oracle checks 25 complete declarations,
their present bodies, twelve whole runtime comparisons and a negative
control (41 assertions). No native or generic checker rule changed.

Frozen acquisition contracts now read byte-verified historical Git sources.
They are not repinned as current mathematics. Historical PathOut evidence is
kept separate from the migrated owner/linkage; counts track the two existing
Cartesian runtime clauses. The final nine-scope replay passes **48 tests /
6 optional skips** in 238.412s; affected active consumers separately pass
29 tests / 2 optional skips. Current typecheck and lint pass. The
[late-fixture qualification](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/late_fixture_qualification.json)
records sources, logs, the native receipt and exact dispositions. The shared
aggregate remains a failed historical run, not a retroactively green result.
Full integration remains open.

A five-second CPU sample of the live replay locates repeated
`validateEnvironment` calls in the existing formal Freyd exactness tests and
their proof-environment construction chain. It is not executing the
cancellation test named by the last reporter event. The
[profile summary](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/aggregate_tail_profile.json)
retains sampled stacks and proportions; the sample is not a leak diagnosis
or a mathematical counterexample. The inspector client was detached after
sampling. No executable source or runtime limit changed during this run.

Checkpoint reassessment after profiling: retain a **scoped local checkpoint**
of the source-reviewed repair and its green affected consumers, without
claiming the aggregate or full-goal gates are closed. At that checkpoint the
broader run remained active on the same executable bytes. Its sampled Freyd environment builders
and the generic checker are outside this tranche's changes. This replaces
the earlier self-imposed wait-before-any-checkpoint ordering; it does not
waive the shared gate, lower its scope, cancel its running process, authorize
integration into main, or mark SP-5F's final integration complete. Any later
failure still needs its own disposition.

The [qualification record](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/qualification.json)
owns the selected source dispositions and native receipts. Exact staged review
precedes the scoped checkpoint. The shared integration gate remains a required
subsequent qualification of the same repair.

Completed resumption sequence:

1. Establish focused binder, displayed-transformation, chain and fixed-source
   PathInd baselines. Keep optional native checks serial with other Lambdapi
   work.
2. Restore and adapt the reviewed candidate without a generic-checker redesign.
   Check actual values, higher mapping types and emitted terms, including
   rejection of implicit classifier retyping.
3. Resolve the retained mixed-transfer normalization mismatch without treating
   a proof-time comparison as runtime conversion. Compare complete selected
   native declarations and runtime/proof clauses
   against the current authority before updating any source pin. The preserved
   candidate's old source hash is not current qualification.
4. Run native conformance, typecheck/lint and one shared TypeScript integration
   gate after the affected slice is green. Retain the original accepted
   frontend migration as a separate historical result.

Next: checkpoint the green late-fixture repair, finish the local book/article
MVP exposition, then qualify the remaining integration boundary. Do not repeat
the hour-long aggregate merely to replace a recorded failure with a green
badge; its focused repairs are explicit evidence until the final gate.

The face-indexed native MVP is already installed. This is its recorded
frontend/final integration continuation, not a prerequisite for deriving its
native inverse maps and not a new broad transfer project.

## Boundaries

- Native integration is recorded in [the exact source/gate record](../emdash2/audits/pi_sigma_section_profile/integration.json).
  Earlier audit results retain their original source pins; historical replay
  explicitly uses `--source-revision 81157237`. No frontend or aggregate
  qualification is inferred from the native installation.
- Keep source-generation and native inverse laws distinct. This correction
  supplies neither `s_U ≐ τ` nor `Observe ∘ Realize ≐ id`.
- Do not introduce an inverse to forward uncurrying on all higher cells, a new
  weak-category universe, global strictness for transformations, or operational
  equality-proof arguments.
- The earlier book/article drafts remain historical snapshots. Their limited
  uncurrying-profile update is complete in the [refreshed local artifacts](EMDASH_FOUNDATIONS_BOOK_ARTICLE_REVIEW.md#refreshed-local-artifacts);
  no publication has occurred.
- Resource limits remain explicit, serialized and without swap. Broad health
  optimization and unrelated frontend work remain deferred.

The previous goal turn completed the prioritized book/article revision and is
classified as progress. This continuation applies the qualified native fix.
The frontend inventory is a concrete consequence of the removed native rules,
not authorization for unrelated frontend redesign. Its initial scale check
passes four tests with one live-acquisition test skipped, but still compiles
the old encoded rule; that result is explicitly insufficient for this profile.
