# Native nerve MVP extraction

Date: 2026-11-16
Status: full MVP export extraction qualified; production promotion remains open
Plan: [MVP promotion](../../../../docs/EMDASH_NATIVE_NERVE_MVP_PROMOTION_PLAN.md)
Source: [coherent native-index snapshot](../native_negative_index_core/README.md), `coupled` mode

This tranche extracts the mathematical code for the face-indexed MVP from the
qualified audit snapshot. It does not change any mathematical declaration body,
install an additional structural law, or modify a production `.lp` file.
The exact source inventory has 410 inputs. Its two final inverse roots are not
the complete export specification: independently derived inverse, face-word,
identity, composition, index-Hom and coefficient laws are also required.
[exports.json](exports.json) lists those sixteen export modules and their roles.

## Extraction boundary

`extract.py` verifies every source hash, parses complete top-level commands,
and retains a conservative declaration closure. It preserves modules rather
than flattening their names into one namespace. Unsupported commands, semantic
flags, proof blocks, late imports and qualified term references require an
explicit review instead of being silently rewritten.

Generic computation rules remain. A rule guarded by new audit declarations is
retained whenever any of those declarations is reachable; its dependencies
then enter the same closure. A rule whose guards are all absent audit heads is
omitted with those heads. This excludes the deliberately incomplete
`decode_without_cap` test interface. The omitted-rule inventory records every
guard; no omitted guard is a retained declaration. This is a conservative
syntactic selection, not a proof of minimality or a replacement for Lambdapi.

The current full export selection contains 208 theory modules, 966
mathematical commands and about 10,177 lines, with 506 unused declarations
omitted. It retains 12 existing public-interface observations, including
complete Hom-action readings and negative coefficient-profile controls.
The emitted library names receive the `emdash3_2_` prefix; symbol names and
mathematical bodies remain unchanged. Empty audit wrappers are bypassed while
retaining the first occurrence of a repeated open, matching the pinned
checker's `rec_open` behavior.

[source_map.json](source_map.json) records original command positions,
command hashes, emitted positions, module names and omitted declarations/rules.
Its `defined-symbol`/`declared-symbol` classification describes source syntax:
a declared computational owner with projection rules is not automatically an
additional axiom. Its structural role still needs the promotion inventory.

Two pairs of terminal helpers have identical definitions in separate original
modules. The core and pointed-observer versions of `native_total_arrow_read`
are identity aliases with reversed endpoint binder order. Their owners remain
separate. No new global identification between these names is installed.

## Qualification and remaining work

The initial two-result extraction checked 182 inputs and the 12 interface
controls in 340.853s / 1,076,168 KiB at 2 GiB. Correcting repeated-import
ordering also passed in 418.326s. Those checks qualify the initial result-root
closure; they are not substituted for the expanded sixteen-module export set.
The expanded sixteen-module export check passes with **271 inputs in 386.243s /
1,066,784 KiB**, under an explicit 900s/2GiB profile. Its larger cumulative
deadline follows the 418-second smaller scope; normal defaults are unchanged.
Subject reduction, serial execution, no-swap containment, GC settings and
file limits are retained. [verification.json](verification.json) pins the
checked source, checker and receipt.

The canonical repository warning parser records 2,832 critical-pair reports,
181 replaceable-pattern-variable reports and no parser issues. The unchanged
core retains exactly the source snapshot's 2,109 critical-pair and 176 pattern
reports. [warning_review.json](warning_review.json) distinguishes that
comparison from the smaller total inventory after removing audit-only rules;
these counts do not establish confluence or production qualification.

The extraction retains the selected native-arrow η, biclosure, terminal-join
and profiled-inverse contracts, together with the requisite coefficient
agreements. The nerve comparisons and the exported dimensional/face laws keep
their existing derived bodies. No extra operational equality or independently
supplied laxity argument is introduced.

Eight existing source owners differ from production, including the main core;
their exact before/after hashes are in the source map. They are copied into the
temporary candidate to preserve the qualified source context, **not promoted
by wholesale replacement**. [core_owner_review.json](core_owner_review.json)
also identifies seven newly added core declarations not referenced by the
remaining core or extracted package; that is a lead for the next owner review,
not an already qualified deletion.

Before production promotion, review and integrate those owner changes,
preserve independent noninvertible-square/higher-cell tests at their intended
pre-η positions, register the production modules/reviewers, and run the owning
integration gates. Existing frontend profiles and source-pin boundaries remain
in force. The full raw moving-cell reconstruction and degeneracy work stay in
the goal's post-MVP continuation.

## Replay

```bash
python3 emdash2/audits/native_nerve_foundations/mvp_extraction/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/mvp_extraction/replay.py
```

The replay reconstructs the pinned 582-input source snapshot, runs the guarded
extractor, verifies the emitted input hashes, then optionally checks the whole
MVP reviewer. Execution packages and raw logs remain ignored. The authoring
helper produces explicit LP and source maps; it is not part of the trusted
mathematical kernel.
