<a id="preface"></a>

# Preface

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
   univalence. On the positive side, untruncated higher PCAs, higher assemblies,
   and directed Turing categories retain coherent path and 2-cell transport. On
   the negative side, untracked excluded middle collides with internal Church's
   Thesis, and nontrivial $G$-torsors over connected groupoids obstruct any
   single small partial-map classifier across untruncated groupoids.

Every definition, theorem, and LCF trace certificate in this volume is checked
from scratch by `endash`'s `19,346 LOC` zero-dependency Glued-NbE kernel with
zero postulated axioms.
