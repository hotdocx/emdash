<a id="appendix-computation"></a>

# Appendix E. Computation And Normalization In `endash`

The prose uses equations freely, while `endash` distinguishes three operational
levels of agreement so that kernel conversion stays fast, decidable on checked
inputs, and free of ad-hoc rewrite rules.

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
3. **Internal Propositional Equality (`Eq(A, x, y)` & `TypeEquiv`):**
   First-class mathematical witnesses manipulated by `J`, `coe`, `funext`,
   groupoid univalence `ua`, `.en` `calc` chains, and LCF-certified CAS
   identities.

## E.2 Direct `Q`-Free Semantic Owners

Eliminating external rewrite files gives every categorical former a single
semantic owner in `src/eval.ts` and `src/kernel_ops.ts`:

- **Bitstream Dualities (`{ diff, tail }`):** `op`, `co`, `coAbove2`, and
  `totalOp` compose by $O(1)$ bitwise XOR without traversing term bodies,
  preventing post-`Op` normal-form drift.
- **Direct `homd` and `homdc`:** Dependent homs of $\mathsf{Cat}_{\mathrm{cart}}$
  families and 2-periodic `Sigma(±)` totals normalize directly under NbE
  without the six-rung `Homd_coeff_cat` (`Q`) wrapper ladder.
- **HIT Point And Path Elimination:** `Circle`, `Pushout`, `Trunc0`,
  `Groupoidify`, and `Sheafify` compute judgmentally on point constructors while
  exposing path-constructor action cleanly via dependent path transport (`apd` /
  `pushout_glue_ap_fusion`), avoiding competing homogeneous/dependent rewrite
  critical pairs.

## E.3 Whole Homological Proof And LCF-Certified `BigInt` CAS

In [Chapter 31](#chapter-31) (and throughout **Volume I**), `endash` combines
abstract `0`-axiom diagram chases in `AbelianCat` (`Snake.six_term_exact`,
`LES.exact_at_HB`—checking in `< 1.5 s`) with an untrusted exact `BigInt`
computer-algebra engine (`src/cas/*`).

Whenever `.en` invokes `by cas_snf`, `by cas_cech`, `by cas_ext`, or
`by cas_spectral_seq`, the CAS computes Smith Normal Form ($P A Q = D$),
Gröbner bases, syzygies, projective resolutions, or spectral-sequence pages
outside the TCB and emits concrete witness matrices. The tactic then constructs
an explicit Core proof term whose matrix multiplications (`matMul`),
differentials ($d \circ d = 0$), and unimodular/homotopy equations are checked
directly by `checkTerm`. Forged CAS witnesses are deterministically rejected by
the kernel (`NC-11`, `NC-13b`, `NC-14b`).

<!-- evidence:NATIVE-WHOLE-HOMOLOGY -->
<!-- evidence:NATIVE-CAS-DISPLAYED-EXACTNESS -->

> **Formal status — checked.** Evidence `NATIVE-WHOLE-HOMOLOGY` and
> `NATIVE-CAS-DISPLAYED-EXACTNESS` (`Cat.Homology` and `Algebra.CAS`).

## E.4 Metatheoretic Boundary

Passing all executable checks, negative soundness controls (`NC-1`..`NC-14c`),
and `0`-axiom snapshot verifications establishes every checked theorem in the
library relative to `endash`'s ~2,690-LOC trusted kernel. It does **not**
constitute a formalized metatheorem proving global confluence, strong
normalization, canonicity, or semantic soundness of the full combined calculus
in an external model; see [Appendix G.7](#appendix-formal-presentation-g7).
