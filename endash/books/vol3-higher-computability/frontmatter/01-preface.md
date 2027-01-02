<a id="preface"></a>

# Preface

**Reading this volume with Endash 0.5.0.** The new kernel checks
computational paths, univalence and directed families in the same
environment. This preliminary edition retains evidence from the
preceding release. Examples using strict path categories, the earlier
classifier of spaces or free inversion may still require migration.
The full book audit on this kernel is pending. For a checked starting
point, run `endash check Foundations.Winding`.

Why study computability inside a **functorial, univalent** proof assistant?
Two phenomena meet when computation interacts with higher-dimensional types
and directed categories:

1. **Internal vs. External Constructivity**: In an intuitionistic metatheory
   without excluded middle (`printAxioms === []`), partiality cannot be defined
   by postulating a classical oracle deciding whether a computation halts.
   Instead, Rosolini's dominance discipline represents a computation's domain of
   definedness by a $\Sigma^0_1$ witness family whose propositional truncation
   `PropTrunc` is a genuine homotopy proposition. Eliminating out of halting
   evidence into a set or groupoid requires proving step-independence, turning
   confluence and determinism from informal side remarks into type-checked
   theorems.
2. **Homotopy & Directed Structure Beyond Sets**: When carriers are 1-groupoids
   or $\infty$-groupoids (`Circle`, deloopings $BG$, directed `WalkingEnd`
   transducers), realizer tracking interacts nontrivially with path spaces and
   univalence. For example, transporting along two different Boolean
   universe loops can give different outputs from the same
   input. A single deterministic realizer that cannot distinguish
   the loops would have to give the same output. Chapter 15
   tests this incompatibility.

The program syntax uses well-founded trees. A bounded run can be
computed by recursion even if no run returns a value. The tower
of inverse witnesses in @vol0[chapter-29] has a different purpose.
It supplies further observations at each higher Hom. Neither
construction identifies agreement at a finite list of observations
with equality of complete infinite computations.

The checker verifies the listed declarations and the proof terms
for the trace certificates. Their actual hypotheses determine the
scope of each conclusion.
