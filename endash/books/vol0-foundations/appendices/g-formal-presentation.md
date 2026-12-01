<a id="appendix-formal-presentation"></a>

# Appendix G. Formal Presentation Of Functorial Type Theory In `endash`

This appendix presents the formal architecture of functorial type theory as
implemented in **`endash`**, following the structural discipline of Appendix A
of the [HoTT Book](#ref-hott-book): contexts and judgments first, then core
categorical/homotopical rule families, `.en` elaboration and LCF-certified
computer algebra, directed/groupoidal HIT signatures, and explicit metatheoretic
boundaries.

In `endash`, category theory is not simulated inside a set-theoretic encoding
nor delegated to external rewrite-rule files. Instead, a **small, zero-dependency
TypeScript trusted computing base (~2,690 LOC across 8 files:
`src/{duality,ast,value,context,kernel_ops,stdlib_types,eval,check}.ts`)**
implements a direct **`Q`-free normalization-by-evaluation (NbE) kernel**:

| Layer | Responsibility in `endash` | Trusted Computing Base (TCB)? |
| --- | --- | --- |
| `.en` surface syntax & literate books | human-readable `.en` modules, `calc`/`obtain`/`ext` tactics, `@[ha]`/`@[vol0]`/`@[vol1]` tags, & Markdown monographs | Untrusted (desugars to Core) |
| Bidirectional elaborator & typeclasses | implicit Holes `_`, metavariable unification, `universe u v`, nominal `structure`/`class`/`instance`, & `.ensnap` caching | Untrusted (`declareDef` re-checks all Core) |
| `BigInt` CAS & spectral-sequence solvers | SNF ($PAQ=D$), Gröbner bases, syzygies, projective resolutions, Massey pages, & `Ext` algebra lifts (`src/cas/*`) | Untrusted (LCF witness reification) |
| Explicit `endash` Core (`src/ast.ts`) | fully explicit bunched-context terms with bitstream dualities `{ diff, tail }` and `Q`-free categorical primitives | Kernel input boundary |
| Direct `Q`-free NbE Kernel (`src/eval.ts`, `src/check.ts`) | bidirectional Core type checking, NbE evaluation/readback/conversion, variance checking, & `printAxioms` auditing | **Yes (~2,690 LOC TCB)** |

```text
.en modules / literate ```en book blocks / TypeScript stdlib builders
  -> parser + desugarer + bidirectional elaborator + tactics + LCF CAS reifiers
  -> explicit endash Core terms (with optional SHA-256 .ensnap caching)
  -> ~2,690 LOC trusted Q-free NbE kernel (declareDef / declareTheorem / printAxioms === [])
```

Every declaration in `endash`'s standard library and `.en` packages passes
through `declareDef` or `declareTheorem` in the trusted kernel with
`printAxioms === []` (`0` axioms).

<a id="appendix-formal-presentation-g1"></a>

## G.1 Judgments, Bunched Contexts, And Universes

Let $\Gamma$ be a **bunched modal context** (`src/context.ts`) built from the
empty context, Cartesian sibling extension ($\Gamma, x : A$), and directed
functorial/displayed step extension ($\Gamma ; x :^{\mu} A$). The four kernel
judgments are

$$
\Gamma\;\mathsf{ctx},
\qquad
\Gamma\vdash T\;\mathsf{type},
\qquad
\Gamma\vdash t:T,
\qquad
\Gamma\vdash t\equiv u:T.
$$

Universes are stratified by cumulative levels $u \in \mathbb{N}$ (with surface
level expressions `u`, `u + 1`, `max u v`):

- $\mathsf{Grpd}(u)$ classifies groupoids ($n$-types and homotopy types);
- $\mathsf{StrictCat}(u)$ classifies categories with strict public functors and
  lax transformations;
- $\mathsf{GrayCat}(u)$ classifies Gray categories retaining non-identity
  whiskering interchangers; and
- $\mathsf{Cat}_{\mathrm{cart}}(u)$ classifies categories with strict Cartesian
  transformations, serving as the target of admitted directed families
  $E : K \to \mathsf{Cat}_{\mathrm{cart}}(u)$.

Via $\mathsf{Path} : \mathsf{Grpd}(u) \to \mathsf{StrictCat}(u)$, every groupoid
embeds natively with $\operatorname{Obj}(\mathsf{Path}(A)) \equiv A$ and
$\operatorname{Hom}_{\mathsf{Path}(A)}(x, y) \equiv \mathsf{Path}(x =_A y)$,
eliminating any external `τ` decoding operator.

<!-- evidence:FORMAL-KERNEL-PRESENTATION -->

> **Formal status — checked.** Evidence `FORMAL-KERNEL-PRESENTATION` covers the
> active universe hierarchy, bunched contexts, bitstream dualities, and
> categorical classifiers verified across `phase1_core_and_soundness.test.ts`
> through `phase_b1_en_ergonomics_and_ensnap_packages.test.ts`.

<a id="appendix-formal-presentation-g2"></a>

## G.2 The Direct Categorical Signature And Bitstream Dualities

For $C : \mathsf{StrictCat}(u)$ and $x, y : \operatorname{Obj}(C)$, the kernel
forms $\operatorname{Hom}_C(x, y) : \mathsf{StrictCat}(u)$, identities
$\mathrm{id}_x : x \to_C x$, and diagrammatic composition $g \circ f : x \to_C z$.

Every dimensional opposite is represented uniformly by a periodic bitstream
$d = \{ \mathsf{diff} : \mathsf{bigint}, \mathsf{tail} : 0 \mid 1 \}$
(`src/duality.ts`):

$$
d(d'(C)) \equiv \mathsf{composeDuality}(d, d')(C),
\qquad
\operatorname{Hom}_{d(C)}(x, y) \equiv
\begin{cases}
\mathsf{shiftDuality}(d)\bigl(\operatorname{Hom}_C(y, x)\bigr) & \text{if } \mathsf{bit}_0(d) = 1,\\
\mathsf{shiftDuality}(d)\bigl(\operatorname{Hom}_C(x, y)\bigr) & \text{if } \mathsf{bit}_0(d) = 0.
\end{cases}
$$

Functors $F : A \to B$ evaluate via `fapp0` (objects) and `fapp1` (hom-functors
and arrows), with strict identity and composition normalized on functor spines.
Coinductive transformations $\eta : \mathsf{Transf}^{\pm}(F, G)$ project to
point components $\eta_x$ (`tapp0`) and Došen off-diagonal arrow actions
$\eta[f] : F[x] \to_B G[y]$ (`tapp1`).

Admitted families $E : K \to \mathsf{Cat}_{\mathrm{cart}}(u)$ support fibre
projection $E[k]$, covariant base-arrow reindexing $E[p] : E[k] \to E[l]$,
2-periodic totals $\Sigma^{\pm}_K E$, coherent sections $\Pi_K E$, and direct
`Q`-free dependent homs `homd` and `homdc`:

$$
\operatorname{Hom}^d_E(u, v)[f] \equiv \operatorname{Hom}_{E[y]}(E[f](u), v),
\qquad
\operatorname{Hom}_{\Sigma^+_K E}((x, u), (y, v))
\equiv O\!\left(\sum^-_{f : O(\operatorname{Hom}_K(x,y))} O_{\mathrm{fib}}(\operatorname{Hom}^d_E(u, v))[f]\right).
$$

<!-- evidence:CAT-ITERATED-HOMS -->
<!-- evidence:CAT-FUNCTOR-CALCULUS -->
<!-- evidence:TRANSF-POINT-OFFDIAGONAL -->
<!-- evidence:TRANSF-STRICT-NATURALITY -->
<!-- evidence:CAT-DIRECTED-FAMILIES -->

> **Formal status — checked.** Evidence `CAT-ITERATED-HOMS`,
> `CAT-FUNCTOR-CALCULUS`, `TRANSF-POINT-OFFDIAGONAL`,
> `TRANSF-STRICT-NATURALITY`, and `CAT-DIRECTED-FAMILIES`.

<a id="appendix-formal-presentation-g3"></a>

## G.3 Kernel Architecture, Snapshot Verification, And Soundness Controls

Rather than trusting unverified text files or serialized caches, `endash`
enforces a strict kernel-verification boundary (`src/check.ts`,
`src/cache/core_snapshot.ts`, `src/module/package_builder.ts`):

1. **Zero-Axiom Discipline (`printAxioms === []`):** `GlobalEnv` tracks transitively
   every axiom used by any constant. All `999+` built-in standard-library
   declarations and all `.en` showcase/Higher-Algebra modules are audited with
   `requireAxiomFree: true`.
2. **Re-Verified Snapshots (`.ensnap.json` & `stdlib-core-snapshot.json`):**
   Incremental SHA-256 `.ensnap` package caches skip *elaboration* of unchanged
   upstream `.en` modules, while **re-checking every loaded Core term through
   `declareDef` / `declareTheorem`** and rejecting tampered proof terms or
   smuggled `sorry` axioms (`NC-14a`).
3. **Permanent Soundness Controls (`NC-1` through `NC-14c`):** Dedicated
   negative test suites ensure the kernel deterministically rejects variance
   violations, illegal exchange across `;`, collapse of `WalkingEnd.loop` or
   `WalkingArrow.seg` into isomorphisms, collapse of `GrayCat` into `StrictCat`,
   Axiom K / UIP on `Circle`, `Pushout` / `Trunc0` basepoint collapse, forged
   CAS matrices, and broken book evidence!

<!-- evidence:FORMAL-KERNEL-PRESENTATION -->

> **Formal status — checked.** Evidence `FORMAL-KERNEL-PRESENTATION`.

<a id="appendix-formal-presentation-g4"></a>

## G.4 Formation, Introduction, Elimination, Computation, And Action

Every mathematical construction in `endash` answers six questions:
*formation*, *introduction*, *elimination*, *computation*, *universality*, and
*functorial/higher-cell action*.

### Equality, Sigma/Pi, And Slice Base Change

`Eq(A, x, y)` eliminates via `J` with $\mathsf{J}(A, x, P, d, x, \mathsf{refl}_x) \equiv d$,
supporting `eqAp`, `eqApd`, `coe`, `funext`, and groupoid univalence `ua`
(`TT-EQUALITY-INDUCTION`, `TT-SIGMA-PI-PATHS`). At the categorical level,
2-periodic `Sigma(±)`, `Pi`, binary products, terminal contraction, slice base
change $\Sigma_u \dashv u^* \dashv \Pi_u$, and Frobenius reciprocity
(`LCCC.frobenius_equiv`) retain full functorial action (`CAT-SIGMA-PI`,
`MONAD-TRIANGULAR-COMPUTATION`, `TRIANGULAR-BINARY-PRODUCTS`,
`TERMINAL-OBJECT-COMPUTATION`, `PULLBACK-SLICE-BASE-CHANGE`,
`SLICE-DEPENDENT-PRODUCTS`, `ADJ-TRIANGLE-CUTS`,
`WEIGHTED-LIMIT-REPRESENTABILITY`).

<!-- evidence:TT-EQUALITY-INDUCTION -->
<!-- evidence:CAT-SIGMA-PI -->
<!-- evidence:TT-SIGMA-PI-PATHS -->
<!-- evidence:ADJ-TRIANGLE-CUTS -->
<!-- evidence:WEIGHTED-LIMIT-REPRESENTABILITY -->
<!-- evidence:MONAD-TRIANGULAR-COMPUTATION -->
<!-- evidence:TRIANGULAR-BINARY-PRODUCTS -->
<!-- evidence:TERMINAL-OBJECT-COMPUTATION -->
<!-- evidence:PULLBACK-SLICE-BASE-CHANGE -->
<!-- evidence:SLICE-DEPENDENT-PRODUCTS -->

> **Formal status — checked.** The ten cited evidence entries verify equality
> induction, groupoidal and categorical Sigma/Pi, adjunction/monad triangle
> cuts, weighted-limit preservation, and slice $\Sigma_u \dashv u^* \dashv \Pi_u$.

### Directed And Groupoidal HITs, Gray Laxity, And Homology

- **`WalkingEnd` (`Cat.WalkingEnd`, `Cat.ListBridge`):** Base $*$, directed loop
  $\ell : * \to *$, contextual eliminator, $\operatorname{Hom}_W(*, *) \simeq \mathbb{N} \simeq \mathsf{List}(\mathsf{Unit})$,
  and $\neg\,\mathsf{IsIso}(\ell)$ (`WE-SIGNATURE`, `WE-CONTEXTUAL-ELIMINATOR`,
  `DHIT-DERIVED-ELIMINATORS`).
- **Groupoidal HITs & Free Inversion (`HoTT.Circle`, `HoTT.Groupoidify`,
  `HoTT.Spectra`):** `Circle` ($\pi_1(S^1) \simeq \mathbb{Z}$), `Pushout(f, g)`,
  `Trunc0(X)`, `Groupoidify(WalkingEnd) ≃ Circle`, `Groupoidify(WalkingArrow) ≃ Unit`,
  covariant `Groupoidify.map`, and `Groupoidify ⊣ Path` (`CIRCLE-HIT-COMPUTATION`,
  `WALKING-INTERVAL-GROUPOIDIFICATION`, `GENERIC-GROUPOIDIFICATION-MAPPING`).
- **Gray Laxity (`Cat.WalkingArrow`):** Non-identity walking-square whiskering
  interchanger in `GrayCat` (`FUNCTORD-WHOLE-LAXITY`, `GRAY-COMPUTATIONAL-PROFILE`,
  `GRAY-RIGHT-CLOSURE`).
- **`AbelianCat` Homology & Certified CAS (`Cat.Homology`, `Algebra.CAS`):**
  Kernel/cokernel adjunctions, 6-Term Snake Lemma, direct LES, and LCF-certified
  `BigInt` SNF/Gröbner/syzygy witnesses (`NATIVE-KERNEL-COKERNEL-UNIVERSALITY`,
  `NATIVE-WHOLE-HOMOLOGY`, `NATIVE-CAS-DISPLAYED-EXACTNESS`).

<!-- evidence:WE-SIGNATURE -->
<!-- evidence:WE-CONTEXTUAL-ELIMINATOR -->
<!-- evidence:DHIT-DERIVED-ELIMINATORS -->
<!-- evidence:CIRCLE-HIT-COMPUTATION -->
<!-- evidence:WALKING-INTERVAL-GROUPOIDIFICATION -->
<!-- evidence:GENERIC-GROUPOIDIFICATION-MAPPING -->
<!-- evidence:FUNCTORD-WHOLE-LAXITY -->
<!-- evidence:GRAY-COMPUTATIONAL-PROFILE -->
<!-- evidence:GRAY-RIGHT-CLOSURE -->
<!-- evidence:NATIVE-KERNEL-COKERNEL-UNIVERSALITY -->
<!-- evidence:NATIVE-WHOLE-HOMOLOGY -->
<!-- evidence:NATIVE-CAS-DISPLAYED-EXACTNESS -->

> **Formal status — checked.** All twelve cited HIT, Gray, homological, and
> LCF CAS evidence entries resolve to `0`-axiom declarations in `endash`.

<a id="appendix-formal-presentation-g5"></a>

## G.5 `.en` Elaboration, Tactics, Incremental Packages, And Browser Prover

The `.en` surface language (`src/parser/*`, `src/module/*`, `src/elab/*`)
compiles Lean-4-inspired mathematical modules directly to explicit `endash`
Core:

- **Declarations & Polymorphism:** `import`, `namespace`, `universe u v`,
  `inductive`, `structure`, `class`, `instance`, `def`, `theorem`, custom
  `infixl`/`infixr`/`prefix`/`notation`, and cross-reference attributes
  `@[ha "..."]`, `@[kerodon "..."]`, `@[stacks "..."]`, `@[vol0 "..."]`,
  `@[vol1 "..."]`.
- **Proof Ergonomics & Tactics:** Term-mode and tactic-mode `calc` chains over
  `=` and `≃`, nested tuple destructuring `let ⟨a, b, c⟩ := ...` and
  `obtain ⟨w, hw⟩ := h`, `ext`/`funext`, `congr`, focused `·` subgoal blocks,
  `rw`, `simp`, `decide`, and LCF CAS tactics (`cas_snf`, `cas_cech`,
  `cas_ext`, `cas_ext_mul`, `cas_spectral_seq`).
- **Incremental `.ensnap` Builder & `< 190 KiB` Browser Engine:** `endash pkg build`
  caches verified module deltas keyed by SHA-256 content + dependency hashes,
  while `dist/endash-browser.js` (`~141.6 KiB` gzipped, `0` Node built-ins)
  separates the prover engine cleanly from `dist/endash-stdlib-pack.js` so the
  zero-CDN browser playground remains instantaneous as **Volume I** scales.

<!-- evidence:FORMAL-ELABORATION-BOUNDARY -->

> **Formal status — checked (`.en` compiler & browser prover) with explicit
> surface boundary.** Evidence `FORMAL-ELABORATION-BOUNDARY`. The `.en` parser,
> desugarer, bidirectional elaborator, tactic engine, incremental `.ensnap`
> package builder, CLI/MCP goal server, and `< 190 KiB` gz zero-CDN browser
> prover are active and verified. Arbitrary LaTeX prose notation outside `.en`
> and automatic coherence synthesis from unstructured functions remain
> intentionally outside the parser.

<a id="appendix-formal-presentation-g6"></a>

## G.6 Directed Higher-Inductive Signatures

While `endash` provides native kernel/stdlib support for `WalkingEnd`,
`WalkingArrow`, `JoinCat`, `Circle`, `Pushout`, `Trunc0`, `Groupoidify`, and
`Sheafify` (as well as arbitrary positive `Grpd`-valued `inductive` ADTs in
`.en`), it does **not** yet expose a user-extensible general schema for
arbitrary higher-dimensional directed cell complexes with automatic positivity
and coherence checking.

<!-- evidence:DHIT-GENERAL-SCHEMA -->

> **Formal status — research boundary.** Evidence `DHIT-GENERAL-SCHEMA`. Each
> active directed or groupoidal HIT in `endash` is individually verified; a
> general user-declared directed-HIT signature compiler remains open research.

<a id="appendix-formal-presentation-g7"></a>

## G.7 Basic Metatheory And Its Boundary

Concrete models inside `endash`—such as `Nat` and `List Unit` modeling
`WalkingEnd` (`WE-BNAT-MODEL`) or `BZ2` separating strictness from univalence—validate
specific signatures and block inconsistency pitfalls. However, local kernel
acceptance, `0`-axiom audits, and negative test suites do **not** prove global
metatheorems for the entire calculus:

| Metatheoretic property | Current status in `endash` |
| --- | --- |
| Core typing & `0`-axiom verification of active library | Checked by `src/check.ts` (`printAxioms === []`) across `1,000+` declarations |
| Soundness controls against known collapse modes (`NC-1`..`NC-14c`) | Checked by 40+ automated regression suites |
| Concrete `Nat` / `List Unit` monoid model of `WalkingEnd` | Checked (`WE-BNAT-MODEL`, `LEAN-LIST-SUBSUMPTION-BRIDGE`) |
| Global termination / strong normalization of NbE on all well-typed inputs | Open research metatheorem (`research-boundary`) |
| Global canonicity & decidability of conversion | Open research metatheorem (`research-boundary`) |
| Semantic soundness in a complete weak $(\infty, \omega)$-category model | Open research metatheorem (`research-boundary`) |

<!-- evidence:WE-BNAT-MODEL -->
<!-- evidence:FORMAL-METATHEORY-BOUNDARY -->

> **Formal status — checked local model (`WE-BNAT-MODEL`) and research boundary
> (`FORMAL-METATHEORY-BOUNDARY`).** Global normalization, canonicity,
> decidability, consistency, and semantic soundness of the full combined
> functorial calculus remain open metatheoretic research questions.
