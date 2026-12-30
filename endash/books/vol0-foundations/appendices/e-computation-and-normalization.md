<a id="appendix-computation"></a>

# Appendix E. Computation And Normalization In `endash`

A proof may use an equation in three ways. It matters which one
is intended when the two sides occur inside a dependent type.

## E.1 Three Forms Of Agreement

1. **Judgmental NbE Conversion (`eval` / `readback` / `conv`):** Evaluates Core
   terms into semantic `Value` closures (`src/eval.ts`) and reads back
   $\beta\eta$-normal forms. Bitstream duality XOR (`composeDuality`), bunched
   functorial $\beta$-reduction, strict functor identity/composition on `Path`
   and functor spines, Došen off-diagonal `tapp1` cuts, 2-periodic `Sigma(±)`
   and `Q`-free `homd` / `homdc` projections, computational `JoinCat`
   four-region homs, and inductive/HIT point $\beta$-rules live here.
2. **Elaboration-Time Unification (`src/elab/*`):** Solves implicit Holes (`_`),
   universe parameters (`universe u v`), and nominal typeclass synthesis
   (`[AbGroup G]`, `[DecidableEq α]`) during `.en` elaboration. Every solved
   metavariable is substituted into an explicit Core term that the trusted
   kernel re-checks from scratch without unification rules.
3. **Internal witnesses.** Paths can be eliminated with `J` or
   used for transport. The notation `≃ᵢ` records a selected inverse
   with two homotopies. The notation `≃` uses contractible fibres.
   `Equiv.ofInverseData` passes from the first to the second.
   Applying univalence then yields a path of types. A directed
   comparison requires its own reversal or path hypothesis.

## E.2 Direct `Q`-Free Semantic Owners

The evaluator and semantic operations share responsibility for
computing constructor applications.

- **Bitstream dualities.** `{ diff, tail, evenTail? }` represents
  finitely many exceptions to a pair of odd and even tails.
  Composition uses exclusive-or on the finite bit masks and the
  two tails. It does not traverse the body of the term. The cost
  of operations on large masks depends on their length.

- **Direct `homd` and `homdc`:** Dependent homs of $\mathsf{Cat}_{\mathrm{cart}}$
  families and 2-periodic `Sigma(±)` totals normalize directly under NbE
  without the six-rung `Homd_coeff_cat` (`Q`) wrapper ladder.
- **HIT Point And Path Elimination:** `Circle`, `Pushout`, `Trunc0`,
  `Groupoidify`, and `Sheafify` compute judgmentally on point constructors while
  exposing path-constructor action cleanly via dependent path transport (`apd` /
  `pushout_glue_ap_fusion`), avoiding competing homogeneous/dependent rewrite
  critical pairs.

## E.3 Whole Homological Proof And LCF-Certified `BigInt` CAS

[Chapter 31](#chapter-31) distinguishes a proof of exactness in a
specified abelian group window (`LES.exact_at_HB`) from an exact
integer computation on matrices. A concrete interpretation must
identify the maps before it can transfer exactness.

A tactic constructs a proof of the requested matrix equations. For
`cas_basis_change` these are the two inverse equations on each side
and $P A Q = D$. A triangular matrix can satisfy this specification with
identity changes on both sides. The separate Smith check tests the
diagonal, its normalized nonzero prefix, the successive divisibility
witnesses and the prefix length. A zero composite $d \circ d = 0$
requires another check. Exactness at the middle object requires
evidence about the image and the kernel.

<!-- evidence:NATIVE-WHOLE-HOMOLOGY -->
<!-- evidence:NATIVE-CAS-DISPLAYED-EXACTNESS -->

> **Formal status — checked.** Evidence `NATIVE-WHOLE-HOMOLOGY` and
> `NATIVE-CAS-DISPLAYED-EXACTNESS` (`Cat.Homology` and `Algebra.CAS`).

## E.4 Metatheoretic Boundary

The verified declarations are relative to the trusted rules and
the particular checker. The negative controls exercise known
failure modes. They leave global confluence, strong normalization,
canonicity and semantic soundness for the full combined calculus
open. See [Appendix G.7](#appendix-formal-presentation-g7).
