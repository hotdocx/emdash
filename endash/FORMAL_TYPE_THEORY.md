# Formal Presentation of Functorial Type Theory in `endash`

> **Endash 0.5.0.** Computational paths, direct J and directed terms
> now share one kernel. The [release scope](./README.md) lists the
> coverage. This reference retains older examples under migration.
> Use WPath and WSpaces for the new judgment. Recheck older examples
> from source before relying on their results.

- **Document Role**: Self-contained mathematical & rule-level presentation of the core type theory underlying `endash` and the four-volume *Functorial Type Theory* monograph series
- **Audience**: Category theorists, homotopy type theorists, and proof-assistant researchers
- **Companion Summary Specification**: [`./SPECIFICATION.md`](./SPECIFICATION.md)
- **Companion Surface Language & Tooling Guide**: [`./LANGUAGE_AND_TOOLING_GUIDE.md`](./LANGUAGE_AND_TOOLING_GUIDE.md)
- **Companion Research Paper**: [`./RESEARCH_PAPER.md`](./RESEARCH_PAPER.md) ([PDF](./books/pdf/endash-research-paper.pdf))

---

## 1. Motivation & Design Architecture

Endash implements a functorial dependent type theory for weak
ω-categories, weak or lax ω-functors and iterated lax transformations,
with a computational strict fragment. Its coherent mapping category
also supports transformations whose mixed comparisons have chosen
reversals. The word “weak” here refers to the specified unit,
composition and higher comparison data. A general model theorem
for weak higher categories remains open.

Two questions motivate the rules. How does a term depend on a
directed variable when the variable moves? When can a comparison
between the results be reversed? The first question calls for
an action, including on higher Homs. The second depends on
the chosen mapping category. Even when the maps themselves have
reversible structure, a transformation between them can be lax.

The familiar diagram

```text
Groupoidify  ⊣  Path  ⊣  Obj
```

suggests three operations. Here are the exact judgments used below.

* `Obj C` is the type of objects. Its paths need not exhaust the
  directed arrows of C.
* `Path X` is a strict category with object type X and Hom from x to y
  the path category of x = y. The comparison from `Path (Obj C)`
  to C sends paths to directed arrows. Postcomposing with it turns
  a function on objects into a map from a path category.
* For a small strict C, restriction along its unit and extension
  give inverse data between functions `Groupoidify C → X` and
  strict functors `C → Path X`. Section 7.3 specifies the trusted
  inverse laws. These statements do not assert both adjunctions
  for arbitrary higher mapping categories.

Use `≡` for conversion, `=` for the identity type, `≃ᵢ` for maps
with two chosen inverse laws and `≃` for the equivalence type
with contractible fibres. Directed arrows and their selected
reversals have separate judgments.

### 1.1 Strict Computation And The Choice Of Interchange

Composition and interchange play different roles in conversion.
For example, strict interchange for two unital products with a
common unit forces the products to coincide and commute by the
Eckmann–Hilton argument. Ordered transformations keep a comparison
where the two routes can differ. The [weak endpoint rules](#ordered-maps-with-weak-endpoints)
also retain structural comparisons for composition. The original
strict calculus uses the following four choices.

1. **Univalent ∞-Groupoid Base (`Grpd(u)`) + Directed Strict/Gray ω-Categories (`StrictCat(u) ≤ GrayCat(u)`)**:
   Non-trivial homotopy (`π₁(𝕊¹) ≃ ℤ`, non-trivial higher homotopy groups, `Ω`-spectra) lives natively in `Grpd(u)` and embeds into `StrictCat(u)` via `Path(X)`. Simultaneously, `GrayCat(u)` retains unilateral composition functors `(g ∘ -)` and `(- ∘ f)` **without** simultaneous Cartesian product composition `Hom(x, y) × Hom(y, z) → Hom(x, z)`. The universe of strict ω-categories and **lax** transformations `Cat_lax(u)` inhabits `GrayCat(u + 1)` (never `StrictCat(u + 1)`), so lax squares do not suffer Eckmann–Hilton middle-four collapse.
2. **Coinductive Lax ω-Transfors at All Dimensions `k ≥ 1`**:
   Functors `F : Functor(A, B)` are strict at all ω-dimensions (`F[g ∘ f] ≡ F[g] ∘ F[f]`, `F[id_x] ≡ id_{F[x]}`). Higher morphisms of `Functor_m(A, B)` (`m ∈ {cart, natural, lax, oplax, gray-oplax, lax-oplax}`) form an untruncated coinductive ω-tower of **`k`-transfors** (`1`-transformations, `2`-modifications, `3`-perturbations, …, `k`-transfors for all `k ≥ 1`) carrying directed `Hom^k_B` point components together with recursive cylinder fillers in `Functor_lax(Hom_A(x, y), Hom_B(F[x], G[y]))`.
3. **Directed families, maps and totals (`Catd`, `Functord`, `Π`, `Σ±`)**
   The core defines families as functors into the strict Cartesian classifier. The library builds a represented coefficient `Q` from functor categories on top of this interface.
   `Catd_u(K) := Functor(K, Cat_cart(u))`,
   displayed functors are lax 1-transfors `Functord_K(E, D) := Transf^1_lax(K, Cat_cart(u); E, D)`, dependent products `Π_K E` are lax sections out of `Const_K(𝟙_cat)` (satisfying `Π_K Const_K(C) ≅ Functor_lax(K, C)` at all ω-dimensions), and covariant/contravariant Grothendieck constructions `Σ^+(K, E)` and `Σ^-(B, H)` alternate base variance **2-periodically** across iterated `Hom` categories.
4. **Explicit Trusted Core vs. Untrusted Elaboration & LCF Computer Algebra**:
   All `.en` surface modules, implicit holes, typeclasses, tactics, and `BigInt` computer-algebra solvers (Smith Normal Form, Gröbner bases, syzygies, spectral sequences, cyclotomic Gauss sums, computability/realizability reifiers) reside outside the trusted kernel and elaborate to explicit **Core derivations** (`220` AST constructors, `186` semantic `Value` tags, `7` judgment forms) verified by a `35,320 LOC` zero-dependency Normalization-by-Evaluation (NbE) kernel (`0` postulated axioms).

### 1.2 Presentation Methodology

Sections 2–7 present the explicit Core calculus using **Gentzen-style inference rules, context grammars, and structural tables** wherever the syntax is compositional. At five points where naive undirected syntactic `β/η` rewrite rules would be ill-typed or non-confluent on ω-categories—namely (i) higher functorial lifting `lift_x(e)` (§5.3), (ii) generic functorial variable conversion `𝐱 :^fun A` (§8.1), (iii) substitution-stable Došen composition spines (§8.2), (iv) coinductive ω-transfor cylinders (§6.1), and (v) judgmental directed spine-`β` vs. propositional groupoidal path-`β` on HITs (§4.3, §7)—we state the exact **derivation-indexed inductive/coinductive clauses** that define judgmental equality `≡`.

---

## 2. The Duality Group `𝒟` & Bunched Modal Contexts

### 2.1 The Eventually 2-Periodic Bitstream Duality Group `𝒟_{2-per}`

Every ω-category `C` has countable cell dimensions `d ∈ ℕ_{≥ 1}` (`1`-arrows, `2`-cells, `3`-cells, …). Reversing arrow directions at a subset of dimensions generated by the **1-cell opposite** `T` (`C^op`, reversing dimension `1` only), the **odd-dimension opposite** `op_ω` (`OddOpCat C`, reversing `1, 3, 5, …`), and the **even-dimension opposite** `co_ω` (`EvenOpCat C`, reversing `2, 4, 6, …`, with total opposite `O = op_ω ∘ co_ω`) generates the abelian exponent-2 group of eventually 2-periodic bitstreams:

```text
𝒟  :=  { σ : ℕ_{≥ 1} → {0, 1}  |  ∃ N ≥ 1, ∀ d ≥ N, σ(d + 2) = σ(d) }  ≅  ℤ₂^* × ℤ₂²
```

Each `σ ∈ 𝒟` is uniquely and canonically represented (`0` normalization rules) by a triple `(diff, tail, evenTail) ∈ ℕ × {0, 1}²`, where `tail` is the odd-dimension asymptotic bit, `evenTail` is the even-dimension asymptotic bit, and bit `d − 1` of `diff` records `σ(d) ⊕ asym(d)`:

| Symbol | Name | `(diff, tail, evenTail)` | Bitstream `σ(1), σ(2), σ(3), σ(4), …` | Categorical Meaning |
| --- | --- | --- | --- | --- |
| `id` | Identity | `(0, 0, 0)` | `0, 0, 0, 0, …` | Unflipped `C` |
| `T` | `Op` | `(1, 0, 0)` | `1, 0, 0, 0, …` | 1-cell opposite `C^op` |
| `O` | `TotalOp` | `(0, 1, 1)` | `1, 1, 1, 1, …` | All-dimension opposite `C^∘` |
| `op_ω` | `OddOp` | `(0, 1, 0)` | `1, 0, 1, 0, …` | Odd-dimension opposite `OddOpCat C` |
| `co_ω` | `EvenOp` | `(0, 0, 1)` | `0, 1, 0, 1, …` | Even-dimension opposite `EvenOpCat C` |
| `R` | `CoAbove2` (`O ∘ T`) | `(1, 1, 1)` | `0, 1, 1, 1, …` | Reverses all dimensions `d ≥ 2` |
| `C₂` | `CoAt2` | `(2, 0, 0)` | `0, 1, 0, 0, …` | 2-cell opposite `C^co` |
| `C_k` | `DualAt(k)` (`k ≥ 1`) | `(2^{k-1}, 0, 0)` | `1` at `d = k`, `0` elsewhere | Selective `k`-cell opposite |
| `R_{≥ k}` | `DualAbove(k)` (`k ≥ 1`) | `(2^{k-1} − 1, 1, 1)` | `0` for `d < k`, `1` for `d ≥ k` | Reverses all dimensions `d ≥ k` |

`𝒟` carries one group law and two endomorphisms connecting `Hom` formation and fibrewise family duality:
- **Composition**: `(σ ∘ τ)(d) := σ(d) ⊕ τ(d)` (`σ ∘ σ = id`, `σ ∘ id = σ`).
- **Hom Left-Shift `s_H : 𝒟 → 𝒟`**: `s_H(σ)(d) := σ(d + 1)` (`diff' = ⌊diff / 2⌋`, `tail' = evenTail`, `evenTail' = tail`).
  Notice `s_H(T) = id`, `s_H(C_{k+1}) = C_k`, `s_H(O) = O`, `s_H(op_ω) = co_ω`, and `s_H(co_ω) = op_ω`.
- **Fibrewise Base Right-Shift `s_F : 𝒟 → 𝒟`**:
  `s_F(σ)(1) := 0` and `s_F(σ)(d + 1) := σ(d)` (`diff' = 2·diff + evenTail`, `tail' = evenTail`, `evenTail' = tail`).
  Notice `s_F(T) = C₂`, `s_F(C_k) = C_{k+1}`, `s_F(O) = R`, `s_F(op_ω) = co_ω`, and the **fundamental section law**:

```text
∀ σ ∈ 𝒟,   s_H(s_F(σ)) = σ.
```

Why is `s_F` indispensable? Given a covariant family `E : Functor(K, Cat_cart(u))`, a 2-cell `α : f ⇒_K g` in `K` induces a natural transformation `E[α] : E[f] ⇒ E[g]` in `Cat_cart(u)`. Taking fibrewise `σ`-duals `x ↦ Dual(σ, E[x])` keeps 1-arrows `f : x → y` covariant (`s_F(σ)(1) = 0`) while flipping `k`-cells (`k ≥ 1`) inside each fibre according to `σ(k)`, which requires flipping `(k + 1)`-cells of the base `K` according to `s_F(σ)(k + 1) = σ(k)`. Thus fibrewise `Dual(σ, -)` maps `Functor(K, Cat_cart(u))` to `Functor(Dual(s_F(σ), K), Cat_cart(u))`!

### 2.2 Grammar & Structural Laws of Bunched Modal Contexts

A typing context `Γ` is an ordered telescope of `;`-separated stages `Σ₀ ; Σ₁ ; … ; Σ_{s-1}` (`s ≥ 1`), where each stage `Σ_j` is a Cartesian `,`-bunch of variable bindings annotated with one of three modalities:

```text
μ  ::=  obj          (groupoidal / object-level variable, invariant under 𝒟)
     |  (fun, σ)     (functorial variable of an ω-category with accumulated lock σ ∈ 𝒟)
     |  (nat, σ)     (naturality index variable for polarized natural cells)

Γ  ::=  ·                        (empty context, 1 initial stage Σ₀)
     |  Γ , x :^obj A            (extend current stage Σ_{s-1} with object variable x : A)
     |  Γ , x :^(fun, id) C      (extend current stage Σ_{s-1} with Cartesian functorial x : C)
     |  Γ ; x :^(fun, id) C      (open new stage Σ_s with sequential functorial x : C)
     |  Γ ; a :^(nat, id) C      (open new stage Σ_s with naturality index a : C)
```

We write `x :^fun C` as shorthand for `x :^(fun, id) C` and `a :^nat C` for `a :^(nat, id) C`.

**Structural Rules (`,` vs. `;`)**:
1. **Within a single `,`-stage `Σ_j`**: Weakening, exchange, and diagonal contraction are admissible, corresponding to the Cartesian monoidal structure `(𝟙_cat, ×)`; however, diagonal contraction of two functorial uses of `x` into a binary operation (such as `F[x](x)` or `g[x] ∘ f[x]`) is permitted **only** when the target ω-category belongs to `StrictCat` (§5.2).
2. **Across `;`-stage boundaries**: Weakening is admissible, **exchange is forbidden** (`Γ ; x :^fun A ; y :^fun B ≄ Γ ; y :^fun B ; x :^fun A` unless curried through `Functor_cart` into `StrictCat`), and lax diagonal contraction is forbidden.

**Modal Context Operators**:
- **Object-Position Projection `Γ°`**: Replaces every `(fun, σ)` binding in `Γ` by `(fun, id)` while leaving `obj` and `(nat, σ)` bindings unchanged:

  ```text
  (·)° = ·
  (Γ ⋆ x :^obj A)°       = Γ° ⋆ x :^obj A
  (Γ ⋆ x :^(fun, σ) C)°  = Γ° ⋆ x :^(fun, id) C        (for ⋆ ∈ { ',' , ';' })
  (Γ ; a :^(nat, σ) C)°  = Γ° ; a :^(nat, σ) C
  ```

  Justification: `Obj(Dual(σ, C)) ≡ Obj(C)` forgets all cells of dimension `≥ 1`, so any functorial variable may be projected to its underlying object regardless of variance lock `σ`, whereas raw `:^nat` indices remain barred from unrestricted term positions.

- **Stage-Shifted Duality Lock `lock_τ(Γ)` (`τ ∈ 𝒟`)**: In a context `Γ = Σ₀ ; Σ₁ ; … ; Σ_{s-1}` with top stage index `s − 1`, applying a categorical duality `τ` leaves `obj` variables untouched and left-composes `s_F^{(s - 1) - j}(τ)` onto every `(fun, σ)` or `(nat, σ)` binding in stage `Σ_j`:

  ```text
  lock_τ(x :^(ν, σ) C  at stage j of s)  :=  x :^(ν, s_F^{(s - 1) - j}(τ) ∘ σ) C     (ν ∈ {fun, nat}).
  ```

---

## 3. Formal Judgments & Universe Hierarchy

Fix an acyclic global signature `Δ` of verified definitions, opaque theorems, and their checked dependencies. Relative to `Δ` and a well-formed bunched context `Γ`, the Core calculus is presentationally organized around **seven typing/checking judgments** and **three definitional equality judgments**:

| Judgment Form | Reading |
| --- | --- |
| `Γ ⊢ C cat_s @ u` | `C` is an ω-category of strictness `s ∈ {strict, gray}` at level `u ∈ ℕ` |
| `Γ ⊢ A grpd @ u` | `A` is an ∞-groupoid (Martin-Löf type) at universe level `u ∈ ℕ` |
| `Γ ⊢ t ⇒ A` | Term `t` synthesizes groupoid type `A` |
| `Γ ⊢ t ⇐ A` | Term `t` checks against groupoid type `A` |
| `Γ ⊢_fun e : C` | Term `e` is a well-moded functorial object expression in ω-category `C` |
| `Γ ; a :^nat A ⊢_cell^m c : F[a] →_B G[a]` | `c` is a polarized `m`-natural 1-cell (`m ∈ {cart, natural, lax, oplax, gray-oplax, lax-oplax}`) from `F` to `G` |
| `Γ ; a :^nat K ; u :^fun E[a] ⊢_disp b : D[a]` | `b` is a displayed functor body over `K` from family `E` to family `D` |
| `Γ ⊢ C₁ ≡ C₂ cat`, `Γ ⊢ A₁ ≡ A₂ grpd`, `Γ ⊢ t₁ ≡ t₂ : A` | Judgmental (definitional) equality of ω-categories, ∞-groupoids, and terms |

### 3.1 Universe, Subsorting, & Conversion Rules

Let `strict < gray` be the two-element strictness lattice with meet `s₁ ∧ s₂` (`strict ∧ strict = strict`, otherwise `gray`).

```text
──────────────────────────── (U-GRPD)      ────────────────────────────────── (U-STRICT)
Γ ⊢ Grpd(u) ⇒ Grpd(u + 1)                  Γ ⊢ StrictCat(u) ⇒ Grpd(u + 1)

────────────────────────────────── (U-GRAY)     Γ ⊢ C cat_strict @ u
Γ ⊢ GrayCat(u) ⇒ Grpd(u + 1)                    ──────────────────── (CAT-SUB)
                                                Γ ⊢ C cat_gray @ u

Γ° ⊢ A ⇒ Grpd(u)                           Γ ⊢ t ⇒ A    Γ ⊢ A ≡ B grpd
──────────────── (TY-GRPD)                 ─────────────────────────── (CONV)
Γ ⊢ A grpd @ u                             Γ ⊢ t ⇐ B

Γ° ⊢ C cat_strict @ u                      Γ° ⊢ C cat_s @ u
───────────────────────────── (CAT-TERM-S) ─────────────────────────── (TY-CAT-DEMOTE)
Γ ⊢ ⌜C⌝ ⇒ StrictCat(u)                     (from Γ° ⊢ t ⇒ CatSort_s(u): Γ ⊢ ⌞t⌟ cat_s @ u)
```

### 3.2 Classifier ω-Categories & Functor Category Sort Rule

```text
─────────────────────────────── (C-GRPD-CAT)    ─────────────────────────────── (C-CAT-CART)
Γ ⊢ Grpd_cat(u) cat_strict @ u+1                Γ ⊢ Cat_cart(u) cat_strict @ u+1

────────────────────────────── (C-CAT-LAX)
Γ ⊢ Cat_lax(u) cat_gray @ u+1                  [never cat_strict!]

Γ° ⊢ A cat_{s_A} @ u    Γ° ⊢ B cat_{s_B} @ v    (m ∈ {cart, natural} ⟹ s_B = strict)
───────────────────────────────────────────────────────────────────────── (C-FUNCTOR)
Γ ⊢ Functor_m(A, B) cat_{s_B} @ max(u, v)
```

Notice the asymmetry in `(C-FUNCTOR)`: `Functor_lax(A, B)` inherits the strictness `s_B` of its **codomain** `B` (`Functor_lax(A, B) : StrictCat(max(u, v))` whenever `B : StrictCat(v)`), because vertical composition of `k`-transfors composes pointwise in `Hom^k_B`, whereas `Cat_lax(u)` has `Hom(A, B) ≡ Functor_lax(A, B)` with **horizontal** composition of lax transformations, forcing `Cat_lax(u) : GrayCat(u + 1)`.

### 3.3 Variable Lookup Rules

```text
(x :^obj A) ∈ Γ                               (x :^(fun, σ) C) ∈ Γ°
─────────────── (VAR-OBJ)                     ────────────────────── (VAR-FUN-AS-OBJ)
Γ ⊢ x ⇒ A                                     Γ° ⊢ x ⇒ Obj(C)

(x :^(fun, id) C) ∈ Γ
───────────────────── (VAR-FUN-LOCKED)        [(nat, σ) variables NEVER typecheck via VAR-*!]
Γ ⊢ x ⇒ Obj(C)
```

---

## 4. The Univalent ∞-Groupoid Layer `Grpd(u)`

All judgments inside the pure `Grpd(u)` layer evaluate types in `Γ°` and are completely invariant under categorical dualities `σ ∈ 𝒟`.

### 4.1 Dependent Products `Π`, Dependent Sums `Σ`, & `Unit`

```text
Γ° ⊢ A grpd @ u    Γ°, x :^obj A ⊢ B grpd @ v
───────────────────────────────────────────── (Π-FORM)
Γ ⊢ Π (x : A), B ⇒ Grpd(max(u, v))

Γ, x :^obj A ⊢ b ⇐ B                          Γ ⊢ f ⇒ Π (x : A), B    Γ ⊢ a ⇐ A
────────────────────────────── (Π-INTRO)      ────────────────────────────────── (Π-ELIM)
Γ ⊢ λ (x : A). b ⇒ Π (x : A), B               Γ ⊢ f(a) ⇒ B[a/x]

Judgmental β/η:   (λ (x : A). b)(a) ≡ b[a/x] : B[a/x],     f ≡ (λ (x : A). f(x)) : Π (x : A), B.
```

```text
Γ° ⊢ A grpd @ u    Γ°, x :^obj A ⊢ B grpd @ v
───────────────────────────────────────────── (Σ-FORM)
Γ ⊢ Σ (x : A), B ⇒ Grpd(max(u, v))

Γ ⊢ a ⇐ A    Γ ⊢ b ⇐ B[a/x]                   Γ ⊢ p ⇒ Σ (x : A), B
─────────────────────────────── (Σ-INTRO)     ─────────────────────────────────────────── (Σ-ELIM)
Γ ⊢ (a, b) ⇒ Σ (x : A), B                     Γ ⊢ fst(p) ⇒ A,   Γ ⊢ snd(p) ⇒ B[fst(p)/x]

Judgmental β/η:   fst(a, b) ≡ a,   snd(a, b) ≡ b,   p ≡ (fst(p), snd(p)) : Σ (x : A), B.
```

`Unit : Grpd(0)` has constructor `⋆ : Unit` (`tt`) and **judgmental `η`** (`Γ ⊢ u ≡ v : Unit` for all `u, v : Unit`, except on unprojected categorical functorial variables `𝐱 :^fun C` when `C ≢ 𝟙_cat`; see §8.1). `Empty`, `Bool`, `ℕ`, `A + B`, and `List(A)` have standard Martin-Löf formation, constructors, large/dependent eliminators into `Grpd(w)`, and judgmental constructor `β`-conversions. In addition, `v2.1.0` provides polynomial well-founded trees `W (a : A), B(a) : Grpd(max(u, v))` (`w-grpd`), introduced by `sup(a, f)` (`a : A`, `f : B(a) → W`) and eliminated by `w_elim(z.P, a.f.ih.step, w)` with judgmental `β`-reduction `w_elim(P, step, sup(a, f)) ≡ step(a, f, λ b. w_elim(P, step, f(b)))`—including arbitrary ∞-groupoidal branching arities `B(a)` such as `𝕊¹`.

### 4.2 Associative Groupoidal Identity Spines, Univalence, & `funext`

For `A : Grpd(u)` and `x, y : A`, the identity type `Id_A(x, y) : Grpd(u)` (`x =_A y`) is equipped with primitives `refl_x : x =_A x`, `sym(p) : y =_A x`, diagrammatic/transitivity composition `q ∙ p : x =_A z` (for `p : x =_A y` and `q : y =_A z`), action on paths `ap_f(p) : f(x) =_B f(y)`, and Paulin-Mohring based path induction:

```text
Γ ⊢ A grpd @ u    Γ ⊢ x ⇐ A
Γ, y :^obj A, p :^obj (x =_A y) ⊢ P grpd @ w
Γ ⊢ d ⇐ P[x/y, refl_x/p]    Γ ⊢ b ⇐ A    Γ ⊢ q ⇐ (x =_A b)
────────────────────────────────────────────────────────── (ID-J)
Γ ⊢ J(A, x, y.p.P, d, b, q) ⇒ P[b/y, q/p]

Judgmental J-β & Groupoid Spine Laws:
  J(A, x, y.p.P, d, x, refl_x)  ≡  d
  refl_y ∙ p  ≡  p,     p ∙ refl_x  ≡  p,     (r ∙ q) ∙ p  ≡  r ∙ (q ∙ p)
  sym(refl_x) ≡ refl_x, sym(sym(p)) ≡ p,      sym(q ∙ p)   ≡ sym(p) ∙ sym(q)
  ap_f(refl_x) ≡ refl_{f(x)},                 ap_f(q ∙ p)  ≡ ap_f(q) ∙ ap_f(p)
```

Cancellation of adjacent inverses requires a path proof. For function
paths, pointwise evaluation recovers the supplied homotopy. A reflexive
homotopy at a fresh argument gives reflexivity between convertible functions.

Crucially, UIP / Axiom K is **refuted** (`¬IsSetGrpd(𝕊¹)` is a theorem). Groupoid univalence and function extensionality are native operations with computational transport:

- **Coercion `coe(u, A, B, p, a) : B`** (for `p : A =_{Grpd(u)} B` and `a : A`): satisfies `coe(u, A, A, refl_A, a) ≡ a` and computes structurally along `Π`, `Σ`, `+`, `List`, `Id`, and `ua`.
- **Core path `uaInverse(u, A, B, f, g, η, ε) : A =_{Grpd(u)} B`** uses chosen inverse data `(f : A → B, g : B → A, η : ∀ x, g(f(x)) = x, ε : ∀ y, f(g(y)) = y)`, with the following transport laws.

  ```text
  coe(u, A, B, uaInverse(f, g, η, ε), a)       ≡  f(a)
  coe(u, B, A, sym(uaInverse(f, g, η, ε)), b)  ≡  g(b).
  ```

- **Center 2-Loops `ua_id_loop(u, A, h) : refl_{Grpd(u)}(A) = refl_{Grpd(u)}(A)`**: turns any center self-homotopy `h : Π (x : A), x =_A x` into a 2-loop at `A : Grpd(u)`, witnessed on transport by `ua_id_loop_beta(u, A, h, a) : ap_{λ p. coe(p, a)}(ua_id_loop(h)) = h(a)`.
- **Function Extensionality `funext(h) : f =_{Π x:A, B} g` and `happly(p, a) : f(a) =_{B[a]} g(a)`**: satisfy `funext(λ x. refl_{f(x)}) ≡ refl_f`, `happly(refl_f, a) ≡ refl_{f(a)}`, and `happly(funext(h), a) ≡ h(a)` judgmentally.

#### Chosen inverses and equivalences

The Core operation above is exposed as `uaInverse` on `InverseData A B`
(written `A ≃ᵢ B`). The type `Equiv A B` (written `A ≃ B`) pairs f with
`IsEquiv f`, the contractibility of each fibre Σ(a ∶ A), f a = b.
`Equiv.ofInverseData` adjusts coherence and recentres the contraction
at the original inverse and counit. `Equiv.toInverseData` projects its
centre and obtains a unit from the contraction. Both triangle laws
are proved. Only the fibre evidence for a fixed map is proposition-valued.

For small A and B the derived `ua e` prepends the inverse of the
identity package's loop to the Core path on extracted data. The extra
transport is the identity. `Equiv.pathRoundTrip` uses path induction
and propositional cancellation. `Equiv.equivalenceRoundTrip` uses
function extensionality and `Equiv.isProp`. Together they yield
`Equiv.univalence A B`. Arbitrary choices of both inverse homotopies
have no such round trip.

The Cartesian path constructor `pair-path` takes two actual equality
proofs. Each projection computes its supplied path. Composition and
reversal act on each coordinate. Independent coordinates are ordered
left before right. Two inductions compare this operation with the
ordinary sequential construction using `ap`.

#### Structural observations of identity

`Paths.RelatedInputs` compares a path of dependent functions with
an action on two arguments and a path between them. Its reflexive
action still moves the input. For a dependent pair the second field
of the observation lies over the first path. With both ends of a path
moving, `Paths.Identity` compares the two pastes around the square.
For a universe path `Paths.UniverseLevels` computes both transport
maps and gives an equivalence between paths of such paths and paths
of their maps. The latter comparison uses the existing univalence
principle.

Each observation is a representation by an equivalence. In
`Paths.Presentation` the triple consisting of a path, a code and their
comparison retains the label under dependent elimination. At the
presented reflexive path this eliminator computes. For codes alone
the analogous law in `Paths.Elimination` is propositional.

A chosen action in `Paths.Transport` is compared to ordinary
transport by a path. In particular the pointwise computation of a
chosen function action is not a reduction of an arbitrary coerced
function. A known conversion limitation concerns a composite change
of two coordinates. Pair normalization can order the two changes
differently from nested coercions. A generic proof by reflexivity
of composition under ap can fail after substitution of these changes.
Use the proved `Transport.interchange` to compare the two orders.

#### Computational paths

Write `U` for `Type i`. Unit is the total of `true = b` over Booleans
`b`, with point `(true, refl)`. A pair moves along its first path and
then its second. The opposite order has a proof by path induction.
Directed terms use the same ordinary identity types. A weak path
category exposes their ordered traversal under successive Homs.

Two trusted introductions give paths in `U`. For `C : A → U` and a
contraction of each `C x`, `Telescope.drop` identifies the total of C
with A. Forward transport projects and reverse transport inserts the
chosen centre. For `R : A → B → U`, `Telescope.swap` exchanges x and y
in the iterated total of `R x y`. In either direction the third field
travels unchanged. These paths together with their transport rules have
univalence strength. The library theorem `Native.univalence` concerns
the canonical map defined by J. Its empty axiom list records declared
dependencies in this judgment.

For J based at a, inspect the motive at a fresh endpoint b and a fresh
proof of `a = b`. A constant motive returns the starting datum. For the
universe endpoint motive, J transports that datum along the supplied
path. A dependent pair moves its second field over the actual first
section. A varying function uses the inverse lift of its argument and
a correction at the target. Opaque motives can stay neutral. The rules
establish neither a normalization theorem nor a global model.

#### The weak path category and classifier

For a type X at level i, WPath has object type X, identity
reflexivity and ordered concatenation. Its Hom at x and y is WPath
at the type x = y, at the same level. An ordinary function acts
by ap. Interchanging independent changes uses a path obtained by
induction. Joint Cartesian action requires a strict presentation.

At level i + 1 the classifier WSpaces has object type Type i.
Its Hom at X and Y is WPath on the function type X → Y. The weak
map SpaceCore starts at WPath on Type i and sends a path to its
transport function. This construction keeps the chosen comparisons
under restriction. A composite can retain an identity choice when
the actual WPathMap and SpaceCore supply the canonical identity
witnesses and the forward cell agrees with identity at the given
endpoints. Free choices remain part of the data.

For an ordinary family D write m(p) for transport along ap D p.
For maps from a fixed type into the fibres, the displayed Hom
over p has object type m(p) ∘ u = v. For maps out of the fibres
it has object type u = v ∘ m(p). With Unit as the incoming anchor,
evaluation at tt yields the comparison with the dependent sum.
The reverse composite uses the contraction of Unit. The library
proves closure under further Homs by simultaneous induction on
the depth for the two signs, assuming the space criterion at every
source Hom and the local criterion at the target.

### 4.3 Higher Inductive ∞-Groupoids (`𝕊¹`, `Pushout`, `‖X‖₀`, `Trunc(d, X)`)

| HIT in `Grpd` | Constructors | Eliminator & Truncation Guard | Point `β` (Judgmental `≡`) | Path `β` (Propositional `=`) |
| --- | --- | --- | --- | --- |
| `𝕊¹ : Grpd(0)` | `base : 𝕊¹`, `loop : base = base`, `circle_is_1grpd` | `circle_ind(x.P, b, ℓ, s)` (`P(x)` at its declared level) | `circle_ind(P, b, ℓ, base) ≡ b` | `circle_ind_loop_beta : apd(circle_ind(…), loop) = ℓ` |
| `Pushout(f, g)` (`C → A`, `C → B`) | `inl(a)`, `inr(b)`, `glue(c) : inl(f c) = inr(g c)` | `pushout_ind(z.P, i_L, i_R, g_P, s)` | `ind(inl a) ≡ i_L(a)`, `ind(inr b) ≡ i_R(b)` | `pushout_ind_glue_beta(c) : apd(ind, glue c) = g_P(c)` |
| `‖X‖₀ : Grpd(u)` | `∣x∣₀ : ‖X‖₀`, `trunc0_is_set : IsSet(‖X‖₀)` | `trunc0_ind(z.P, hSet_P, i, s)` (`IsSet(P z)` required!) | `trunc0_ind(…, ∣x∣₀) ≡ i(x)` | Automatic by `IsSet(P z)` |
| `Trunc(d, X) = ‖X‖_{d−1} : Grpd(u)` (`d : ℕ`) | `∣x∣_{d−1} : Trunc(d, X)`, `trunc_is_trunc : IsTrunc_{d−1}(Trunc(d, X))` | `trunc_ind(d, z.P, hTrunc_P, i, s)` (`IsTrunc_{d−1}(P z)` required!) | `trunc_ind(…, ∣x∣_{d−1}) ≡ i(x)` | Automatic by `IsTrunc_{d−1}(P z)` |

Here `IsTrunc_{d−1}(A)` (`IsTruncFromProp(d, A)`) is defined uniformly by `nat_elim` on `d : ℕ` (`0 ↦ Π x y : A, x =_A y`; `succ k ↦ Π x y : A, IsTrunc_{k−1}(x =_A y)`), so `Trunc(0, X) = PropTrunc(X) = ‖X‖_{-1}` is HoTT propositional truncation (blocking Kraus's Paradox on unguarded types while eliminating judgmentally into homotopy propositions), `Trunc(1, X) ≃ ‖X‖₀` gives set quotients `SetQuot(A, R)`, and `Trunc(d, X)` supports `ℕ`-induction over all finite Postnikov heights (`K(ℤ, 2) := Trunc(3, Σ𝕊¹)`).

Why are `circle_ind_loop_beta` and `pushout_ind_glue_beta` **propositional** (`Id`-paths) rather than judgmental (`≡`)? In book-HoTT (without cubical interval variables), making `ap_f(loop) ≡ p` hold judgmentally on arbitrary path spines forces `apd` to commute strictly with non-canonical path inversions and compositions before `J`-reduction, whereas propositional path-`β` preserves clean associative path-spine NbE while proving full universal properties (`Ω(𝕊¹) ≃ ℤ`, `Σ_* ⊣ Ω_*`, Mayer–Vietoris, Freudenthal/suspension bridges) with `0` axioms.

---

## 5. The ω-Categorical Layer: `Obj`/`Hom` Unfolding, Functorial Calculus, & `lift_x(e)`

### 5.1 Structural Unfolding of `Obj(C)` and `Hom_C(x, y)`

Every ω-category `C` determines an object groupoid `Obj(C) : Grpd(u)` and, for `x, y : Obj(C)`, a hom ω-category `Hom_C(x, y)` of the same strictness sort `s` (`Hom_C(x, y) : StrictCat(u)` whenever `C : StrictCat(u)`, and `GrayCat(u)` when `C : GrayCat(u)` except where `Hom` lands in a `StrictCat` classifier):

| ω-Category `C` | `Obj(C)` (`Grpd`) | `Hom_C(x, y)` (`ω-Cat`) |
| --- | --- | --- |
| `𝟙_cat` | `Unit` | `𝟙_cat` |
| `A × B` | `Obj(A) × Obj(B)` | `Hom_A(fst x, fst y) × Hom_B(snd x, snd y)` |
| `A ⋆ B` (directed join) | `Obj(A) + Obj(B)` | `Hom_A(a, a')` on `(inl a, inl a')`; `Hom_B(b, b')` on `(inr b, inr b')`; `𝟙_cat` on `(inl a, inr b)`; `Path(Empty)` on `(inr b, inl a)` |
| `Dual(σ, C)` | `Obj(C)` | `Dual(s_H(σ), Hom_C(y, x))` if `σ(1) = 1`, else `Dual(s_H(σ), Hom_C(x, y))` |
| `Path(X)` (`X : Grpd(u)`) | `X` | `Path(x =_X y)` |
| `Grpd_cat(u)` | `Grpd(u)` | `Path(x → y)` |
| `Cat_cart(u)` | `StrictCat(u)` | `Functor_cart(⌞x⌟, ⌞y⌟)` |
| `Cat_lax(u)` | `StrictCat(u)` | `Functor_lax(⌞x⌟, ⌞y⌟)` |
| `Functor_m(A, B)` | `FunctorType(A, B)` (strict ω-functors) | `Transf^1_m(A, B; F, G)` |
| `Transf^1_m(A, B; F, G)` | `1`-transfors `ε : F ⇒_m G` | `Transf^2_m(A, B; F, G; ε, η)` (`dim = 2` modification ω-category) |
| `Transf^k_m(A, B; …; μ, ν)` (`k ≥ 2`) | `k`-transfors `θ : μ ⇛_m ν` | **`Transf^{k+1}_m(A, B; …; θ₁, θ₂)` (`dim = k + 1`, never truncated!)** |
| `Σ^+(K, E)` (`E : K → Cat_cart(u)`) | `Σ (x : Obj K), Obj(E[x])` | `Σ^-(Hom_K(x, y), Homd^+_E(u₀, v₀))` (§6.4) |
| `Σ^-(B, H)` (`H : B^op → Cat_cart(u)`) | `Σ (x : Obj B), Obj(H[x])` | `Σ^+(Hom_B(x, y), Homd^-_H(u₀, v₀))` (§6.4) |
| `Π_K E` (`E : K → Cat_cart(u)`) | `Obj(Transf^1_lax(K, Cat_cart(u); Const_K(𝟙_cat), E))` | `Transf^2_lax(K, Cat_cart(u); Const_K(𝟙_cat), E; s₁, s₂)` |

In every ω-category `C`, identity and diagrammatic composition are typed by:

```text
Γ ⊢ C cat_s @ u    Γ ⊢ x ⇐ Obj(C)
────────────────────────────────────── (CAT-ID)
Γ ⊢ id_C(x) ⇒ Obj(Hom_C(x, x))

Γ ⊢ C cat_s @ u    Γ ⊢ x, y, z ⇐ Obj(C)
Γ ⊢ f ⇐ Obj(Hom_C(x, y))    Γ ⊢ g ⇐ Obj(Hom_C(y, z))
────────────────────────────────────────────────────── (CAT-COMP)
Γ ⊢ g ∘_C f ⇒ Obj(Hom_C(x, z))
```

In any `GrayCat` `C`, unilateral postcomposition `postcomp_C(w, x, y, g) : Functor(Hom_C(w, x), Hom_C(w, y))` and precomposition `precomp_C(x, y, z, f) : Functor(Hom_C(y, z), Hom_C(x, z))` are strict ω-functors. Bilateral product composition requires `C : StrictCat(u)`:

```text
Γ ⊢ C cat_strict @ u    Γ ⊢ x, y, z ⇐ Obj(C)
────────────────────────────────────────────────────────────────────────────── (CAT-COMP-PROD)
Γ ⊢ comp_prod(C, x, y, z) ⇒ Obj(Functor_cart(Hom_C(x, y) × Hom_C(y, z), Hom_C(x, z)))
```

### 5.2 Gentzen Rules for Functorial Object Expressions `Γ ⊢_fun e : C`

Let `FV_modal(Γ, e)` be the set of `(fun, σ)` and `(nat, σ)` variables of `Γ` occurring free in `e`. When `FV_modal(Γ, e) = ∅`, any object expression of `Obj(C)` is trivially functorial with constant (identity) higher action:

```text
FV_modal(Γ, e) = ∅    Γ° ⊢ e ⇐ Obj(C)             (x :^(fun, σ) A) ∈ Γ    Γ° ⊢ Dual(σ, A) ≡ C cat
────────────────────────────────────── (FUN-CONST) ─────────────────────────────────────────────── (FUN-VAR)
Γ ⊢_fun e : C                                      Γ ⊢_fun x : C
```

Notice `(FUN-VAR)` equates `Dual(σ, A) ≡ C`: if `x :^fun A` has accumulated lock `σ = T`, then `x` has functorial type `Dual(T, A) = A^op`, **not** `A`!

```text
Γ° ⊢ C ≡ 𝟙_cat cat      (x :^(fun, σ) A₁ × A₂) ∈ Γ    Γ° ⊢ Dual(σ, A_i) ≡ C_i cat
────────────────── (FUN-TT) ───────────────────────────────────────────────────── (FUN-PROJ, i ∈ {1,2})
Γ ⊢_fun ⋆ : C               Γ ⊢_fun π_i(x) : C_i

Γ ⊢_fun e₁ : C₁    Γ ⊢_fun e₂ : C₂
────────────────────────────────── (FUN-PAIR)
Γ ⊢_fun (e₁, e₂) : C₁ × C₂
```

**Functorial Application (`fapp0(F, e)`) — Three Variance Regimes**:

```text
FV_modal(Γ, F) = ∅    Γ° ⊢ F ⇐ Obj(Functor_cart(D, C))    Γ ⊢_fun e : D
──────────────────────────────────────────────────────────────────────── (FUN-APP-RIGHT)
Γ ⊢_fun F[e] : C

FV_modal(Γ, e) = ∅    Γ° ⊢ e ⇐ Obj(D)    Γ ⊢_fun F : Functor_{m(C)}(D, C)
───────────────────────────────────────────────────────────────────────── (FUN-APP-LEFT)
Γ ⊢_fun F[e] : C                                [where m(C) = cart if C strict, else lax]

Γ° ⊢ C cat_strict @ u    Γ ⊢_fun F : Functor_cart(D, C)    Γ ⊢_fun e : D
──────────────────────────────────────────────────────────────────────── (FUN-APP-DIAG)
Γ ⊢_fun F[e] : C                                [FORBIDDEN if C is GrayCat or F varies laxly!]
```

**Functorial Cell Composition & Nested Currying**:

```text
FV_modal(Γ, (C, x, y, z)) = ∅    Γ° ⊢ C cat_s @ u
(FV_modal(Γ, f) ≠ ∅ ∧ FV_modal(Γ, g) ≠ ∅  ⟹  s = strict)
Γ ⊢_fun f : Hom_C(x, y)    Γ ⊢_fun g : Hom_C(y, z)
──────────────────────────────────────────────────────── (FUN-COMP)
Γ ⊢_fun g ∘_C f : Hom_C(x, z)

FV_modal(Γ, (B, C)) = ∅    Γ° ⊢ B cat_{s_B} @ u    Γ° ⊢ C cat_strict @ v
Γ , y :^(fun, id) B ⊢_fun e : C
──────────────────────────────────────────────────────────────────────── (FUN-LAM-CART)
Γ ⊢_fun (λ^f (y : B). e) : Functor_cart(B, C)   [extends SAME ','-stage!]

Γ° ⊢ A_i cat_{s_i} @ u_i (1 ≤ i ≤ k, k ≥ 2)    Γ° ⊢ D cat_{s_D} @ w    m ∈ {lax, oplax}
Γ ; x_1 :^(fun, id) A_1 ; … ; x_k :^(fun, id) A_k ⊢_gray^m e : D
────────────────────────────────────────────────────────────────────────────────────────────────────── (FUN-LAM-GRAY)
Γ ⊢ (λ^g_m (x_1 : A_1 ; … ; x_k : A_k). e) ⇒ Obj(Functor_cart(A_1, Functor_m(A_2, … Functor_m(A_k, D)…)))

Γ° ⊢ A cat_{s_A} @ u    Γ° ⊢ B cat_strict @ v    Γ° ⊢ D cat_{s_D} @ w
────────────────────────────────────────────────────────────────────────────────────────────────── (FUN-COMP-GRAY-CART)
Γ ⊢ comp_gray_cart(A, B, D) ⇒ Obj(Functor_cart(Functor_lax(B, D), Functor_lax(Functor_cart(A, B), Functor_lax(A, D))))

Γ° ⊢ A cat_{s_A} @ u    Γ° ⊢ B cat_strict @ v    Γ° ⊢ D cat_strict @ w    m ∈ {lax, oplax, gray-oplax}
────────────────────────────────────────────────────────────────────────────────────────────────── (FUN-COMP-GRAY)
Γ ⊢ comp_gray_m(A, B, D) ⇒ Obj(Functor_cart(Functor_m(B, D), Functor_m(Functor_m(A, B), Functor_m(A, D))))

Γ° ⊢ X cat_strict @ u    Γ° ⊢ Y cat_strict @ v    Γ° ⊢ Z cat_strict @ w
Γ ⊢ H ⇐ Obj(Functor_cart(X, Functor_lax(Y, Z)))
────────────────────────────────────────────────────────────────────────────────────────────────── (FUN-FLIP-GRAY-R)
Γ ⊢ flip_gray(to-right, X, Y, Z, H) ⇒ Obj(Functor_cart(Y, Functor_{gray-oplax}(X, Z)))

Γ° ⊢ X cat_strict @ u    Γ° ⊢ Y cat_strict @ v    Γ° ⊢ Z cat_strict @ w
Γ ⊢ K ⇐ Obj(Functor_cart(Y, Functor_{gray-oplax}(X, Z)))
────────────────────────────────────────────────────────────────────────────────────────────────── (FUN-FLIP-GRAY-L)
Γ ⊢ flip_gray(to-left, X, Y, Z, K) ⇒ Obj(Functor_cart(X, Functor_lax(Y, Z)))
```

Under `(FUN-LAM-GRAY)`, ordered `k`-stage evaluation supports both left-associated `(((H[x₁])[x₂])…[x_k])` (via `prewhisker_m`) and right-associated `(K[x₁])((H[x₂])[x₃])` (when `M, D : StrictCat`, via iterated `comp_gray_m`) across all ω-dimensions, whereas any stage transposition `i_fun ≥ i_arg` raises `STAGE_EXCHANGE_FORBIDDEN` and any cross-stage diagonal contraction raises `LAX_DIAGONAL_FORBIDDEN` (`NC-32a`, `NC-35a`). Under `(FUN-COMP-GRAY-CART)`, `(FUN-COMP-GRAY)`, and `(FUN-FLIP-GRAY-R/L)`, Crans–Gray biclosedness `(X ⊗_Gray Y → Z) ≅ (X → [Y, Z]_lax) ≅ (Y → [X, Z]_{gray-oplax})` holds judgmentally (`unflip_gray(flip_gray(H)) ≡ H` and `flip_gray(unflip_gray(K)) ≡ K` by `refl`), inducing curried precomposition `precompGray(A, B, D) := flip_gray(to-right, [B, D]_lax, [A, B]_lax, [A, D]_lax, comp_gray_lax(A, B, D))` alongside postcomposition `comp_gray_lax(A, B, D)` (`NC-38a`).

**Functorial `Cat_cart(u)` Families (`Hom` Variance & Fibrewise `Dual` Shift)**:

```text
FV_modal(Γ, C) = ∅    Γ° ⊢ C cat_strict @ v    v ≤ u
lock_T(Γ) ⊢_fun s : C    Γ ⊢_fun t : C
──────────────────────────────────────────────────── (FUN-HOM-FAM)
Γ ⊢_fun ⌜Hom_C(s, t)⌝ : Cat_cart(u)

lock_{s_F(σ)}(Γ) ⊢_fun ⌜E⌝ : Cat_cart(u)
──────────────────────────────────────── (FUN-DUAL-FAM)
Γ ⊢_fun ⌜Dual(σ, E)⌝ : Cat_cart(u)
```

Observe how `(FUN-HOM-FAM)` immediately rejects the ill-moded diagonal `λ^f (x : C). Hom_C(x, x)`: checking `s = x` in `lock_T(Γ ; x :^(fun, id) C) = Γ ; x :^(fun, T) C` yields `Dual(T, C) = C^op`, which fails `C^op ≡ C`! By contrast, `λ^f (p : C^op × C). Hom_C(fst p, snd p)` succeeds because `fst p` under `lock_T` has type `Dual(T, C^op) ≡ C`.

### 5.3 Functor Abstraction `λ^f` & Derivation-Indexed Higher Lifting `lift_x(e)`

```text
Γ° ⊢ A cat_{s_A} @ u    Γ° ⊢ C cat_{s_C} @ v    Γ ; x :^(fun, id) A ⊢_fun e : C
─────────────────────────────────────────────────────────────────────────────── (FUN-INTRO)
Γ ⊢ (λ^f (x : A). e) ⇒ Obj(Functor_cart(A, C))
```

Applying `F = λ^f (x : A). e` on objects satisfies `(λ^f (x : A). e)[a] ≡ e[a/x]` (`fapp0`). Because `F` is an **ω-functor**, it must also supply a strict hom-functor `fapp1(F, x₀, x₁) : Functor(Hom_A(x₀, x₁), Hom_C(e[x₀/x], e[x₁/x]))` (and recursively on iterated `Hom`s to all dimensions `ω`). Rather than guessing functoriality from untyped object functions, `fapp1(λ^f x. e, x₀, x₁) ≡ lift_x(e)_{x₀,x₁}` is defined **inductively on the derivation of `Γ ; x :^fun A ⊢_fun e : C`**:

| Derivation Rule of `e` | Synthesized ω-Functor `lift_x(e)_{x₀,x₁} : Hom_A(x₀, x₁) → Hom_C(e[x₀], e[x₁])` |
| --- | --- |
| `(FUN-CONST)` (`x ∉ FV(e)`) | `const_fun(id_C(e))` |
| `(FUN-VAR)` (`e = x` under lock `σ`) | `dual_fun(s_H(σ), id_fun(Hom_A(x₀, x₁)))` (with `x₀ ↔ x₁` swapped when `σ(1) = 1`) |
| `(FUN-PROJ)` (`e = π_i(x)`) | `fst_fun` (`i = 1`) or `snd_fun` (`i = 2`) on `Hom_{A₁}(x₀.1, x₁.1) × Hom_{A₂}(x₀.2, x₁.2)` |
| `(FUN-PAIR)` (`e = (e₁, e₂)`) | `⟨lift_x(e₁)_{x₀,x₁}, lift_x(e₂)_{x₀,x₁}⟩` |
| `(FUN-APP-RIGHT)` (`F[e]`, `F` fixed) | `fapp1(F, e[x₀], e[x₁]) ∘ lift_x(e)_{x₀,x₁}` |
| `(FUN-APP-LEFT)` (`F[d]`, `d` fixed) | `ev_d ∘ lift_x(F)_{x₀,x₁}`, where `ev_d(ε) = ε_d` and higher `ev_d` projects `.atObj(d)` at every `k ≥ 1` |
| `(FUN-APP-DIAG)` (`F[e]`, `C` strict) | `eval_cart(D, C) ∘ ⟨lift_x(F)_{x₀,x₁}, lift_x(e)_{x₀,x₁}⟩`, mapping `(ε, h)` to `ε[h] = ε_{e₁} ∘ F₀[h]` |
| `(FUN-COMP)` (unilateral, `g` fixed) | `postcomp_C(g) ∘ lift_x(f)_{x₀,x₁}` (dually `precomp_C(f) ∘ lift_x(g)_{x₀,x₁}` when `f` fixed) |
| `(FUN-COMP)` (bilateral, `C` strict) | `comp_prod(C) ∘ ⟨lift_x(f)_{x₀,x₁}, lift_x(g)_{x₀,x₁}⟩` |
| `(FUN-LAM-CART)` (`λ^f (y : B). b`) | Curries the simultaneous product lift `lift_{(x,y)}(b)_{(x₀,y₀),(x₁,y₁)}` into `Functor_cart(B, C)` |
| `(FUN-HOM-FAM)` (`⌜Hom_C(s, t)⌝`) | Maps `p : x₀ →_A x₁` to the strict functor `h ↦ lift_x(t)[p] ∘_C h ∘_C lift_x(s)[p]` (recursively to all `k ≥ 1`) |
| `(FUN-DUAL-FAM)` (`⌜Dual(σ, E)⌝`) | `family_dual_fun(σ) ∘ lift_x(⌜E⌝)` |

Every combinator in the right-hand column is itself an ω-functor with a closed recursive `fapp1`, so `fapp1^k(λ^f x. e)` computes canonically at **all dimensions `k ≥ 1`**.

---

## 6. Coinductive ω-Transfors (`k ≥ 1`) and contextual Hom

A Cartesian transformation supports the simultaneous action of the map
and its argument. A path-natural transformation supplies a naturality
path with its own laws. In the second case compose with either leg
fixed or use the ordered composite and its comparison. The path may
be nontrivial even with identical object components. In particular
`cartTransfMk` produces an arrow of `FunCatNatural`. The category
`CatNatural u` has strict categories as objects, strictly associative
composition on functors, and invertible interchange. It can be used
as a pseudo target. A Cartesian action still needs the joint law of
`FunCatCart`.

The two directed signs record the direction at the current cut and
the direction at later Homs. The `lax` and `oplax` modes both have
a lax tail. The `lax-oplax` and `gray-oplax` modes both have an oplax
tail. The formulas below for the first two directed modes extend by
using the tail at each further Hom. In particular the right transpose
of the lax mapping object uses `FunCatGrayOplax`.

### 6.1 The Coinductive ω-Transfor Tower (`Transf^k_m`, `k ≥ 1`)

Let `A : GrayCat(u)`, `B : GrayCat(v)`, and `m ∈ {cart, natural, lax, oplax, gray-oplax, lax-oplax}` (with `B : StrictCat(v)` when `m ∈ {cart, natural}`). The positive-dimensional cells of `Functor_m(A, B)` are defined **coinductively** for all `k ≥ 1`:

1. **1-Transfors (`k = 1`, `ε : Transf^1_m(A, B; F, G)`)**:
   - **Point Component (`tapp0`)**: For each `x : Obj(A)`, a 1-cell `ε_x : Obj(Hom_B(F[x], G[x]))`.
   - **Off-Diagonal Došen Action (`tapp1`)**: For `x, y : Obj(A)`, an ω-functor `ε[-]_{x,y} : Functor(Hom_A(x, y), Hom_B(F[x], G[y]))`:
     - `ε[f] := ε_y ∘_B F[f]` for `m ∈ {cart, natural, lax, lax-oplax}`,
     - `ε[f] := G[f] ∘_B ε_x` for `m ∈ {oplax, gray-oplax}`.
   - **Coinductive Laxity (`tlaxity`, when `m ∈ {lax, oplax}`)**: For `x, y : Obj(A)`, a lax 1-transfor
     - for `m = lax`: `ε_lax(x, y) : Transf^1_lax(Hom_A(x, y), Hom_B(F[x], G[y]); postcomp(ε_x) ∘ G_{x,y}, precomp(ε_y) ∘ F_{x,y})`, assigning to each `f : x →_A y` a directed 2-cell square `ε_lax(f) : G[f] ∘ ε_x ⇒_B ε_y ∘ F[f]` satisfying the **Leibniz 2-cell derivation law**:
       `ε_lax(g ∘ f)  ≡  (ε_lax(g) ◁ F[f]) ∘₂ (G[g] ▷ ε_lax(f))` and `ε_lax(id_x) ≡ id₂(ε_x)`;
     - for `m = oplax`: dual orientation `ε_oplax(f) : ε_y ∘ F[f] ⇒_B G[f] ∘ ε_x`.
   - **Naturality path.** For `ε : Transf^1_m(A, B; F, G)` in modes `cart` and `natural` and `f : x →_A y`, `strict_nat(ε, f) : G[f] ∘ ε_x =_{Obj(Hom_B(F[x], G[y]))} ε_y ∘ F[f]`, preserving the actual path through precomposition, postcomposition and vertical composition. Its directed image has a normalized unit and pastes along composite arrows.

2. **Higher `k`-Transfors (`k ≥ 2`: Modifications at `k = 2`, Perturbations at `k = 3`, …, Arbitrary `k`)**:
   Define the pointwise fibre ω-category family `Fib_k(x)` inductively by `Fib₂(x) := Hom_B(F[x], G[x])` and `Fib_{k+1}(x) := Hom_{Fib_k(x)}(μ_x, ν_x)` for `(k−1)`-transfors `μ, ν`. A **`k`-transfor** `θ : Transf^k_m(A, B; …; μ, ν)` consists of:
   - **Point `k`-Cell Component (`tapp0`)**: For each `x : Obj(A)`, a directed `k`-cell `θ_x : Obj(Hom_{Fib_k(x)}(μ_x, ν_x))` inside `Hom^k_B(F[x], G[x])`; and
   - **Coinductive `(k+1)`-Cylinder Filler (`m ∈ {lax, oplax}`)**: For each `x, y : Obj(A)`, a `k`-transfor
     `θ_lax(x, y) : Transf^k_lax(Hom_A(x, y), Hom_B(F[x], G[y]); …; ∂⁻_k(θ)_{x,y}, ∂⁺_k(θ)_{x,y})`
     inside `Functor_lax(Hom_A(x, y), Hom_B(F[x], G[y]))` filling the cylinder between the whiskers of `θ_x`, `θ_y` and the `(k−1)`-cylinders `μ_lax(x, y)`, `ν_lax(x, y)`.
     Explicitly, at `k = 2` (`θ : ε ⇛_lax η` between lax 1-transfors `ε, η : F ⇒_lax G`), `θ_lax(x, y)` assigns to each 1-cell `f : x →_A y` a **directed 3-cell in `B`**:

     ```text
     θ_lax(x, y)_f  :  η_lax(f) ∘₂ (G[f] ▷ θ_x)  ⇛_B  (θ_y ◁ F[f]) ∘₂ ε_lax(f)
     ```

     The next cylinder acts on a 2-cell between parallel f. The
     head reversal exchanges the whiskers and reverses the naturality
     comparisons. Tail reversal exchanges the two resulting faces.
     In order (head, tail) the profiles are lax (0,0), oplax (1,0),
     gray-oplax (1,1) and lax-oplax (0,1).

     Cartesian modifications carry compatibility of their naturality
     paths. Forward inclusion retains the components and this
     compatibility through successive Homs. The whole cylinder is
     projected before its component at f. The identity cylinder of
     a pointwise strict construction requires coincident faces.

### 6.2 Polarized Natural-Cell Abstraction `λ^n` (`⊢_cell^m` and `⊢_disp`)

To prevent unsound pointwise arrow families that lack functorial/cylindrical naturality, `λ^n (a : A). c : Transf^1_m(A, B; F, G)` checks `c` via the dedicated natural-cell judgment `Γ ; a :^nat A ⊢_cell^m c : F[a] →_B G[a]`:

```text
Γ ; a :^fun A ⊢_fun M : B                                  Γ ⊢ s, t ⇐ Obj(B)    Γ ⊢ f ⇐ Obj(Hom_B(s, t))
────────────────────────────────────────── (CELL-ID)       ────────────────────────────────────────────────────── (CELL-CONST)
Γ ; a :^nat A ⊢_cell^m id_B(M) : M →_B M                   Γ ; a :^nat A ⊢_cell^m const(f) : s →_B t

Γ ⊢ ε ⇐ Obj(Transf^1_{m'}(D, B; S, T))    (m' = m ∨ m' = cart)    Γ ; a :^fun A ⊢_fun K : D
─────────────────────────────────────────────────────────────────────────────────────────── (CELL-TAPP0)
Γ ; a :^nat A ⊢_cell^m ε[K] : S[K] →_B T[K]

Γ ; a :^nat A ⊢_cell^m c₁ : F[a] →_B G[a]    Γ ; a :^nat A ⊢_cell^m c₂ : G[a] →_B H[a]
────────────────────────────────────────────────────────────────────────────────────── (CELL-VCOMP)
Γ ; a :^nat A ⊢_cell^m (c₂ ∘ c₁) : F[a] →_B H[a]

Γ ⊢ H ⇐ Obj(Functor_cart(B₀, B))    Γ ; a :^nat A ⊢_cell^m c : S[a] →_{B₀} T[a]
─────────────────────────────────────────────────────────────────────────────── (CELL-WHISKER)
Γ ; a :^nat A ⊢_cell^m H[c] : H[S[a]] →_B H[T[a]]

Γ ; a :^nat K ; u :^fun E[a] ⊢_disp b : D[a]
──────────────────────────────────────────────────────────────────────── (CELL-FUNCD)
Γ ; a :^nat K ⊢_cell^m (λ^f (u : E[a]). b) : E[a] →_{Cat_cart(u)} D[a]
```

where `⊢_disp` admits the fibre variable `u` (`disp-var` when `E ≡ D`), base-independent constants `c : Obj(C)` (`disp-const` when `D ≡ Const_K(C)`), displayed functor application `FF[a][b]` (`disp-app-funcd` for `FF : Functord_K(M, D)`), and fixed fibre functor application `H[b]` (`disp-app-fixed-fun`). Every derivation of `⊢_cell^m` synthesizes both `.atObj` and `.laxity` structurally.

### 6.3 Directed Families `Catd`, `Functord`, `Π_K E`, & Represented Hom

For any base ω-category `K : GrayCat(v)` and level `u`:

```text
Catd_u(K)        :=  Functor_cart(K, Cat_cart(u))
Functord_K(E, D) :=  Transf^1_lax(K, Cat_cart(u); E, D)
Π_K E            :=  Transf^1_lax(K, Cat_cart(u); Const_K(𝟙_cat), E)     (: StrictCat(max(v, u + 1)))
```

**Theorem (Constant-Family Dependent Product Isomorphism at All ω-Dimensions)**:
For every `K : GrayCat(v)` and `C : StrictCat(u)`, the kernel primitives `const_sec_to_fun` and `fun_to_const_sec` establish a strict isomorphism of ω-categories

```text
Π_K (Const_K(C))  ≅  Functor_lax(K, C)
```

satisfying `const_sec_to_fun(fun_to_const_sec(F)) ≡ F` judgmentally at **every cell dimension `k = 0, 1, 2, …, ω`**.
*Proof sketch*: At `k = 0`, a lax transformation `s : Const_K(𝟙_cat) ⇒_lax Const_K(C)` in `Cat_cart(u)` assigns to each `x : Obj(K)` a functor `s_x : 𝟙_cat → C` (`≅ Obj(C)`) and to each `f : x →_K y` a strict natural transformation `s_lax(f) : Const(s_x) ⇒_cart Const(s_y)` (`≅ Hom_C(s_x, s_y)`), coherent on composition spines; at `k ≥ 1`, `(k+1)`-transfor cylinder fillers in `Cat_cart(u)` carry `k`-transfor cylinder fillers in `C` via `Transf^1_cart(𝟙_cat, C; Const(a), Const(b)) ≅ Hom_C(a, b)`. ∎

For `C : StrictCat(u)` and `x : Obj(C)`, the covariant represented family `Rep_C(x) := λ^f (y : C). Hom_C(x, y) : Catd_u(C)` (`hom-rep-fun`) acts on `f : y →_C z` by `postcomp_C(x, y, z, f)` at all ω-dimensions.

### 6.4 Q-Free 2-Periodic Grothendieck Constructions `Σ^+(K, E)` and `Σ^-(B, H)`

Given a covariant family `E : Catd_u(K)` (`pol = +`) or a contravariant family `H : Catd_u(Dual(T, B))` (`pol = −`), the total ω-categories `Σ^+(K, E)` and `Σ^-(B, H)` have object groupoids `Σ (x : Obj Base), Obj(Fam[x])` and **mutually recursive 2-periodic Hom ω-categories**:

```text
Hom_{Σ^+(K, E)}((x, u), (y, v))  ≡  Σ^-(Hom_K(x, y),  Homd^+_E(u, v))
Hom_{Σ^-(B, H)}((x, u), (y, v))  ≡  Σ^+(Hom_B(x, y),  Homd^-_H(u, v))
```

where the first-class dependent hom families (`homd-fam`, `homd-cat`, and internal displayed action `fdapp1-int-cell` in `v2.7.0`) are defined without any profunctor universe `Q` by:
- `Homd^+_E(u, v) : Catd_u(Dual(T, Hom_K(x, y)))`, sending `f : x →_K y` to `Hom_{E[y]}(E[f](u), v)` and `α : f ⇒_K f'` to precomposition `(- ∘_{E[y]} E[α]_u)`;
- `Homd^-_H(u, v) : Catd_u(Hom_B(x, y))`, sending a forward base arrow `p : x →_B y` (`p^op : y →_{B^op} x`) to `Hom_{H[x]}(u, H[p^op](v))` and `β : p ⇒_B p'` to postcomposition `(H[β^op]_v ∘_{H[x]} -)`.

Notice the clean 2-periodic polarity alternation: in `Σ^-(B, H)` (`u : Obj(H[x])`, `v : Obj(H[y])`), a 1-morphism `(x, u) → (y, v)` consists of a forward base arrow `p : x →_B y` paired with a fibre arrow `φ : u →_{H[x]} H[p^op](v)` in `H[x]`, while a 2-cell `(p, φ) ⇒ (p', φ')` consists of `β : p ⇒_B p'` together with a 2-cell `(H[β^op]_v ∘ φ) ← φ'` in `Σ^-(Hom^2_B, …)`. Thus `Σ^+` alternates to `Σ^-` over `Hom_K(x, y)` and `Σ^-` alternates back to `Σ^+` over `Hom_B(x, y)` at all ω-dimensions!

The signed totals have projections, fibre inclusions and maps on
displayed actions. `sigma-transport-cell` supplies a cell over the
given arrow. For a family valued in `CatLax`, `DispSigma` keeps
the ordered action and its interchanger. Comma categories use
`comma-cat`. The structured Hom of `struct-cat` requires the
propositionality proof for the displayed Hom predicate.

### 6.5 Naturality and dependent lifts

For a path-valued naturality square, the two laws on the supplied
path are part of the construction.

```text
Γ ⊢ A, B cat_strict    Hom_B(F[x], G[y]) ≡ Path(M(x, y))
Γ ⊢ α₀ ⇐ Π x : Obj(A), M(x, x)    Γ ⊢ α_nat ⇐ Π x y (p : x →_A y), G[p] ∘ α₀(x) = α₀(y) ∘ F[p]
Γ ⊢ α_id ⇐ Π x, α_nat(x, x, id_x) = refl    Γ ⊢ α_comp ⇐ Π x y z q p, α_nat(x, z, q ∘ p) = paste(α_nat(q), α_nat(p))
─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────── (CART-TRANSF-MK)
Γ ⊢ cart_transf_mk(A, B, F, G, α₀, α_nat, α_id, α_comp) ⇒ Obj(Transf^1_natural(A, B; F, G))
```

On neutral inputs the evaluator retains the supplied path.
Conversion compares both the components and the naturality witness.
A path-natural map supports fixed whiskering. The joint Cartesian
evaluation requires a stronger judgment.

In a strict ambient an incoming slice at z is the opposite of the
positive total of the family x ↦ Hom(x,z) over the opposite category.
An arrow from (x,h) to (y,g) has base f and a filling gf ⇒ h.
`HigherCategory.IncomingData` maps this filling by the local functor
and precomposes it with the comparison for (f,g). The outgoing
construction uses the reverse comparison. At the identity filling
the local identity law recovers the chosen comparison.
`HigherCategory.MarkedSite` formulates the extension law for
changing the long edge again. A further lift needs an action at
the next Hom with the required orientation.

`HigherCategory.Chosen` indexes an inverse witness by the actual
arrow. Observing the root gives the inverse, unit and counit. Each
comparison has its own child. `WitnessImage.send` applies a strict
functor to the inverse and applies its Hom restrictions to the
two children. `HigherCategory.EquivalenceAction` projects a
displayed choice over the given witness. `HigherCategory.WeakSquares`
makes the return comparison for postcomposition explicit.

#### Ordered maps with weak endpoints

Write M for the category of directed lax maps from A to B, with the
ordinary lax direction for transformations. Its object type is
`WObj (LaxMap A B)`. For maps F,G choose T = M(F,G), P = A(x,y) and
D = B(Fx,Gy). At α in T and f in P the comparison goes from
Gf αₓ to αᵧ Ff. Before choosing α or f the two rows are maps from
T into the category of maps P → D. The comparison between these
rows uses the complementary direction in T. Its action on m from
α to β goes from β_f (Gf ▷ mₓ) to (mᵧ ◁ Ff) α_f.

For a map F with directed structure use the unit 1 → F1 and the
compositor Fg Ff → F(gf). Its action on a filling gf → h first uses
the compositor, then the local image of the filling. At the identity
filling the unit of that local action supplies a comparison from the
compositor. It need not compute to an equality. See
`HigherCategory.FillingAction`. The weak profile additionally
provides indexed coherent choices of reversals.

For two raw observations of different types, the compatibility
judgment changes the category of fillings before comparing the
observations. Its two maps, unit, counit and agreement use the two
original sequences of Hom arguments. No rule fills an arbitrary
boundary or makes a directed comparison into a path.

In `HigherCategory.WeakFibre`, the positive family supplies a whole
operation A(x,y) → WeakMap(Dx,Dy) for each x,y. For p in A(x,y)
the new fibre is Dy(E(p)u,v). Evaluating first at u and then
precomposing into v constructs the negative family over A(x,y).
The dual input gives Dx(u,E(p)v) and uses postcomposition for the
next positive family. This repeats at every supplied Hom. The
assumptions for composing movements in a total are separate. In
particular a positive paste must leave F(gf)u by a reverse turn.
The negative paste uses the forward comparison at its last step.
See `HigherCategory.SignedComposition` and `HigherCategory.NativePasting`.

These formation and calculation rules do not give a general
strictification or normalization theorem for weak categories.

### 6.6 Directed contexts and the scope of higher action

In `HigherCategory.DirectedContexts`, zero decodes to K. A successor
records the previous code and a functor from its total into CatCart(0).
The decoded extension is its positive total. For D over Σ⁺(K,E) an
arrow over (p,a) has last component b ∶ D[(p,a)]s → t. Varying a
can change this type while p stays fixed. The whole prefix identity
recovers ordinary fibre Hom. The type of a choice of objects in the
fibres carries no automatic variance.

For strict K and L, f ∶ K → L and a CatCart family E, the Core
`sigma-reindex-fun` maps Σ⁺(K,E∘f) to Σ⁺(L,E). Its negative form uses
E∘Op(f) and the negative total. Both act by (x,u) ↦ (f[x],u), then
recur on the base Hom functor and the actual total Homs. Ordinary
totals alternate polarity. The surface accepts one explicitly typed
binder per total, or a base and an entire family.

The Core `hom-action-transf` packages the local functors of a strict
F ∶ A → B between strict ambients as the Cartesian action from
Hom_A(x,−) to Hom_B(Fx,F−). The universe is the maximum of the two levels.
`HigherCategory.ContextualSimplexAction` combines this operation with
Σ(FF) and reindexing. It proves action on flags at arbitrary internal
depth, including identity and composition. Its tetrahedron retains all
four faces and the volume. In a positive total, precomposition by a
canonical lift changes the base of the Hom and keeps its fibre. The
dual equation is postcomposition in a negative total. Both require the
identity in the lifted coordinate.

`HigherCategory.WeakActionCorrespondence` projects the second component
of the lifted unary compositor between two pastes involving the source
and target associators. Incoming maps on `Ambient.paths` compute by J on the three
edges and the two triangle comparisons. An additional lift retains a
whisker of the next cell. Open weak maps can carry unreduced higher data.
Strict-target coherence of weak transformations and the general
pseudo-target operations have different hypotheses.

Conversion of stuck J compares its two motives on fresh y and p ∶ x = y.
Comparing only the base cases would make every loop contractible.
The regression uses the circle. A successful replay checks the named
terms relative to the current kernel. Consistency of the whole calculus
remains a metatheoretic question.

### 6.7 Contextual Hom and represented sections

Let Γ be a directed prefix and s,t the two projections of its
generic movement δ. For a checked positive family Γ ⊢ᶠ E ∶ CatCart,
the mixed judgment and extension rule are

```text
Γ↝, u ∶ Obj E[s], v ∶ Obj E[t] ⊢ Hom E δ u v ∶ StrictCat
(Γ.E)↝ has entries δ, u, v, a with a ∶ Obj (Hom E δ u v)
```

The notation for entries describes a telescope. When the endpoints
are paired, the new arrow is (δ,a). The next extension uses that
pair. Restriction to the identity of Γ recovers the ordinary fibre
Hom. Substitution along a functor takes the actual image of δ.
An ordinary Π binder supplies only its path judgment unless a
directed action is checked. This is why the notation Γ↝ needs the
mode of each binder.

Surface `fun^m` expands each scoped binder into its two endpoints
and movement. A displayed result is checked by a section or a map
of totals. Its second projection has the mixed type above. The
surface `onMovement` eliminates already checked maps at the stated
movement. Neither form adds a Core constructor. Reifying the
telescope as a category is useful for iteration and optional for
writing a local action.

For a positive family E over a directed prefix Γ, a movement p ∶ x → y
and endpoints u ∶ E[x], v ∶ E[y], the local category is

```text
Hom E p u v ≡ Hom (E[y]) (E[p]u) v
```

In the negative case transport v toward x. In both cases substitution
by σ sends p to its full image under σ. The first argument u varies
negatively and v positively. For fixed x,y the remaining movement
varies negatively in a positive family, positively in a negative one.
With a relative map F ∶ D ⇒ E the positive target becomes F[y]v.
The negative version applies the oplax component to u. The checker
preserves these signs under partial application. The whole family
and the Hom of a total use the same computation.

`Sigma (x : K; u : D.map0 x; v : E.map0 (x,u))` forms a directed
telescope with the full pair as the second base. Independent ordered
stages keep their Gray profile. A function on objects acts on paths. It needs
further structure to act on general directed arrows. The generic movement lives over the
lax square category of the identity on K. Its two projections,
action on substitutions and action on a displayed map are checked
composites. For example, the latter yields a modification before
one chooses an edge or a fibre point.

For the represented coefficient, let U be the Cartesian universe of
fibres. P(I) = Op(FunCatLax I (Op U)), and Q(A,B) = FunCatCart A (P B).
The primary operations of the represented fragment are the arrows
associated to a functor, their mates, and restriction. The tabulation
uses R = Σ⁺ K D with projection π. Set Jₓ(r) = Hom_K(x,πr). Let
V be a Cartesian universe containing U and the base Homs. Put
W = FunCatLax (Op R) (Op V). The section category uses Hom in C₂W
from the constant diagram at Op U to the opposite of Jₓ. The
positive root target is the opposite of that section category.
This accounts for the shift of the x-index. It is distinct from the
opposite inside P(I).

The strict root is formed for a strict prefix and a CatCart family.
Its source is the same family in the larger universe. Its value at
x,u is the entire lax transformation of diagrams determined by the
represented Hom in R. Its higher actions restrict the pre- and
postcomposition functors to the indicated fibres, taking the identity
on the base at every vertical step. Between constant diagrams, the
components and successive laxities of a lax transformation determine
a functor into the Hom. Restricting the section to the y-fibre this way
yields the whole Q-component. Restricting along (q,id) gives the
forward comparison. Cartesian naturality in the fibre follows from
the two factorizations of (q,D[q]g). For general F, restriction along
Op(ΣF) acts on the whole section. The resulting comparison sends a to
F.laxity(q)[v] ∘ E[q][a]. No coend operation or equivalence with an
unrestricted profunctor calculus is asserted.

The module `HigherCategory.DependentHom` presents a Cartesian
observation of the section before weakening. Write [A,B]c for
FunCatCart A B. For I = Hom_K(x,y) the opposite operation on
categories induces the functor

```text
Op [I, Op U]c → [Op I, U]c .
```

After x,u,y it gives a whole functor D[y] → [Op I,U]c. The
comparison along q ∶ y → z is a transformation of such functors.
It is computed before v or p is chosen. At x = y, u = F[y]v,
p = id and a = id the image is exactly F's comparison at q,v.
The negative construction first shifts the base and then reverses
the fibres by total duality. It starts from an oplax map over Op K
and reads the endpoints in the other order. The internal root at
the identity, the section restriction and the comparison are
checked Core operations. The relative roots, Cartesian observations
and recovery equations are library terms.

#### Strict action and the Gray diagonal

Given adjacent strict Hom columns, jointly composing the two
coordinate changes is independent of their order in the product.
This remains true for the local functor obtained at each pair
of endpoints. The two compositions can therefore occupy
nonadjacent dimensions. Reassociation of three columns uses the
same cuts at all earlier dimensions. A higher cell between
composites need not come with a factorization. Its action then
retains the entire application when a reduction would have the
wrong endpoints. The local equations do not give a general
confluence proof.

For H ∶ A → FunCatLax A B and A,B strict, the diagonal D has
D[x] = H[x][x]. At x,y its Hom action pairs the action of H[x]
with the action at y of the transposed family and composes them
in B. This is a whole functor, including the next Hom. The
compositor D[g]D[f] → D[gf] still uses the directed interchange.
The comparison on a change of f produced by the right cylinder
points opposite to that required by an incoming slice. An
equivalence of that cylinder supplies the reverse. An arbitrary
directed cell has no such rule. Local functoriality and the
direction of a slice comparison are separate premises.

#### The two parameter judgments

Given θ ∶ Θ and a directed family K θ of prefixes, the full total is
Σ⁺(Path Θ, K). Its Hom from (θ,u) to (φ,v) is the positive total over
ρ ∶ θ = φ with fibre Hom in K φ from transport of u to v. A path of a
dependent tuple includes the changes of all its components over the
previous ones. In a relative judgment, specialize ρ to refl. The
transport computes to identity, and the remaining directed movement
still carries all its components. Nothing forces an explicit directed
Path entry to be stationary.

For t ∶ Π θ. Obj(K θ), path induction supplies a comparison from the
transported t θ to t φ, using the identity at reflexivity. The
elaborator constructs the Cartesian naturality witnesses, including
the composition equation by induction on two paths. A family of
directed functors between two such diagrams has a comparison between
the two composites with the transports. This requires the actual
functor in every fibre. Independent reindexing along an arbitrary
base functor is a separate operation.

For the represented case `MovingHom.wholeOver` acts along a path
of the data through q. At reflexivity the result is the identity
on the residual transformation. The latter can have noninvertible
components. It retains v and p as arguments. After selecting v,
taking p and a to be the corresponding identities recovers F’s laxity.

### 6.8 Conversion and the evidence boundary

The earlier distributed checker accepted a closed Empty through a
comma lift whose fourth comparison discarded its input. The revised
calculation descends on both legs and on the actual comparison.
It retains open walking arguments, distinguishes parallel Gray
comparisons and computes paired actions recursively. Where a
whiskering or interchange has an unresolved boundary, the original
application can remain unevaluated. Comparing the sides alone
cannot determine the top cell. Recheck previous results from source
with a corrected checker before relying on them. The regression
tests and zero-axiom counts are finite evidence. They do not prove
normalization, consistency or general coherence at every dimension.

---

### 6.9 Weak directed abstraction and coherent restriction

There are two independent choices in a mapping judgment. First
choose the strength of the objects of the mapping category. Then
choose which transformations will be its arrows. Iterating the Hom
retains those decisions at the actual endpoints.

| Category | Objects | Arrows | Level for A ∶ i and B ∶ j |
| --- | --- | --- | --- |
| `WeakMap A B` | Weak maps | Lax transformations | max(i,j) |
| `LaxMap A B` | Maps with directed unit and composition comparisons | Lax transformations | max(i,j) |
| `WCoherent A B` | Weak maps | Coherent transformations | max(i,j+1) |

Here the first two rows use the ordinary lax orientation. Their
other ordered profiles share the same map objects. Choose the
orientation at formation. No change of profile converts one
arbitrary transformation to another.

For each i, `WCat.{i}` has level i+1 and objects `WeakCat i`.
Its Hom at A and B is `WCoherent.{i,i} A B`. A weak category has
identities, composition and reversible structure. Its Hom P at
x,y is another weak category and the same formation rule applies
to any two objects of P. No integer parameter bounds this recursion.

#### Introduction and substitution

Write Γ, x ∶ʷ A ⊢ t ⇝ H ∶ B for a body with derived action H.
The following notation displays the information needed to check
the introduction. The action is determined by the derivation.

```text
 Γ ⊢ A : WeakCat i     Γ, x ∶ʷ A ⊢ t ⇝ H : B     Γ ⊢ B : WeakCat j
 ───────────────────────────────────────────────────────────────────
 Γ ⊢ (fun^w (x : A) => t) : WObj (WeakMap A B)

 body                         action
 x                            identity of A
 G(x), G fixed and weak       G
 G(t), t ⇝ H, G fixed         G after H
 F(x)(u), u fixed             evaluation at u after F
```

The judgment is restricted. Each fixed term is checked outside
the new directed scope. In the last case the checker inspects the
actual mapping category of F, including its orientation. An arbitrary
function `WObj A → WObj B` supplies no action. The variable case
is a map identity, whereas the composite case retains its binary
grouping. Neutral weak composition cannot be flattened by the
strict reduction of Section 8.2.

Substitution acts on the binder, its domain, the data of the
application and the target. If the argument is itself a transformation,
use the local action at the two substituted endpoints. In particular
the identity of a promoted strict functor and a fresh transformation
between two promoted functors have different elimination behavior.
Substitution of the endpoints alone gives no reduction of that fresh
transformation to a strict one.

With independent variables and a coherent intermediate family,
abstraction over one argument followed by the other can transpose
evaluation. The same syntax cannot exchange arbitrary ordered inputs
or duplicate a directed variable. Exchanging dependent arguments of
a transformation between raised diagrams is a further rule with a
comparison on the whole remaining argument. It needs more structure
than exchange of independent parameters.

#### The two rows of a coherent transformation

Let s be a cell F ⇒ G in `WCoherent A B`. Fix x,y in A, put
P = A(x,y) and D = B(Fx,Gy). The following judgment is before
application to any arrow of P.

```text
 L, R : weak maps P → D         L(f) = G(f) sₓ      R(f) = sᵧ F(f)
 ─────────────────────────────────────────────────────────────────
 WLocalComparison A B F G s x y : cell L ⇒ R in WCoherent P D
```

Read the row equations as evaluation formulas with the indicated
order of composition. The premise includes s and its endpoints.
Forgetting this restriction gives the ordinary joint comparison
at the image of s under `WCoherentForget`. Applying it at a change
of f retains the whiskerings by both original components.

At a nonempty sequence of input pairs q in P, observing the chosen
reverse by `WTurn` reads the choice of s at the longer sequence
beginning with x,y and continuing with q. This reduces the number
of restrictions by one. Both cancellation witnesses remain indexed
by their own endpoints. Induction on that sequence explains the
finite-height result in `Yoneda.CoherentRestriction`. A modification
changing s uses another sequence of pairs. Equalities about one
axis do not identify the other.

In particular sₓ need not be an equivalence. The chosen reversal
is at a mixed comparison. The library can also ask whether an
ordinary cell satisfies a proposition about its comparisons.
`Yoneda.ActualNat` and `Yoneda.TransformationFamilies` retain
the tested cell or the specified varying family. No rule infers
coherence, chooses a reverse or supplies a mapping category from
that predicate.

### 6.10 Represented totals and column introduction

Let F ∶ A → B be weak and b an object of B. For an edge over
p ∶ x → y, the label depends on p and on the two displayed ends.

| Total | Object at x | Label for an edge from (x,u) to (y,v) |
| --- | --- | --- |
| `WElements A B F b` | u ∶ b → Fx | F(p)u → v |
| `WCoElements A B F b` | u ∶ Fx → b | u → vF(p) |

The projection to A is weak. For the incoming total, its local
action is the projection from the outgoing total over A(x,y)
classified by p ↦ F(p)u, at v. In the outgoing case use the
incoming total classified by p ↦ vF(p), at u. In particular a
surface over a fixed p can be formed by taking a Hom between two
parallel labels. If p moves as well, the next signed total is
required. Erasing its first coordinate loses the action responsible
for the change of boundary.

For introduction take strict A, B and H ∶ A → B in their weak
views. Let K be weak. Write M = LaxMap K A, N = LaxMap K B,
H∗ ∶ M → N for postcomposition, Δb for the constant diagram and
T⁺,T⁻ for the two totals. Then the introductions have types

```text
 J⁺ : weak map T⁺(H∗,Δb) → LaxMap K T⁺(H,b)
 J⁻ : weak map T⁻(H∗,Δb) → LaxMap K T⁻(H,b).
```

The applications `WPairIn` and `WPairOut` take a lax diagram
D together with a leg Δb ⇒ HD or HD ⇒ Δb. The image sends x to
(Dx,sₓ) and f to (Df,s_f). The local comparison at a change of
f comes from the same leg. Unit and binary comparisons use the
corresponding contractions. The weak action of J on its arguments
and the lax structure of its value are distinct grades.

`HigherCategory.SignedColumn` and `Yoneda.RepresentedTower`
use the original ends at each restriction. For weak H, the total
still exists. The analogous introduction would have to insert the
compositor and unit comparisons of H with the correct orientations.
The strict-classifier rule does not establish that extension.

### 6.11 Evaluation at the identity

Fix a in A and a weak diagram F of weak categories. Form the
covariant representable A(a,−). The proof varies the transformation
and the input arrow before it evaluates at an identity. This is
why equality of component functions would give too little.

* First take a weak diagram in a strict target B and a parameter
  U in B. On the coslice with distinguished point c = (a,1), a lax transformation from the constant at U to the pulled-back
  diagram has a directed comparison from the extension of its value at c
  to the given section. For a constant diagram at the walking arrow a section that
  traverses its generator has a return with no reverse. A different
  obstruction in `Yoneda.CoherentSections` shows why demanding
  coherence on every vertical movement changes the problem.
* Now take F into `WCat`. In the coherent Hom out of the
  representable, evaluation gives a categorical equivalence with
  the appropriately raised value of F(a). `Yoneda.CoherentYoneda`
  constructs the inverse and the indexed higher witnesses.
  It does not assume a function turning modifications into paths.
* For space coefficients and a parameter J, take coherent
  transformations to the diagram x ↦ Path(J → F(x)). The type comparison
  with J → F(a) uses local univalence at the appropriate
  transformation category. The separate statement for a diagram
  on the coslice uses a decoder taking compatible modifications
  to paths. Function extensionality on ordinary component
  functions alone supplies neither assumption.

The fixed-leg reflection theorem uses the same reversible outer
leg through every finite input height. Changing that leg can
change the comparison one must reflect. The result supplies no
cancellation for a general lax arrow. See Volume 0, Section 29.11.

## 7. Directed & Topos Higher Inductive Types

### 7.1 `WalkingEnd` (The Free Directed Monoid / Loop ω-Category)

- **Formation & Constructors**: `WalkingEnd : StrictCat(0)`, with base object `⋆ : Obj(WalkingEnd)` (`walking-base`), non-invertible generating 1-arrow `loop : ⋆ →_{WalkingEnd} ⋆` (`walking-loop`), and local 0-truncation witness `walking_is_1cat : Π (x y : Obj WalkingEnd), IsSet(Obj(Hom(x, y)))`.
- **Contextual Displayed Eliminator (`walking-ind-funcd`)**:

  ```text
  Γ ⊢ E, D ⇐ Obj(Catd_u(WalkingEnd))
  Γ ⊢ F₀ ⇐ Obj(Functor_cart(E[⋆], D[⋆]))
  Γ ⊢ α  ⇐ Obj(Transf^1_lax(E[⋆], D[⋆]; D[loop] ∘ F₀, F₀ ∘ E[loop]))
  ────────────────────────────────────────────────────────────────── (WE-IND)
  Γ ⊢ walking_ind_funcd(u, E, D, F₀, α) ⇒ Obj(Functord_{WalkingEnd}(E, D))
  ```

- **Judgmental Spine Computation (`≡`)**: Let `ℐ := walking_ind_funcd(u, E, D, F₀, α)`. Then:
  - At the base object: `ℐ_⋆ ≡ F₀ : Functor_cart(E[⋆], D[⋆])`.
  - On the generating loop: `ℐ_lax(⋆, ⋆)_{loop} ≡ α`.
  - On any composite spine `loop^n = loop ∘ ⋯ ∘ loop`: `ℐ` unfolds outward by the iterated Leibniz law (`n = 0 ↦ id_{F₀}`, `n = k + 1 ↦ (ℐ_lax(loop^k) ∘ E[loop]) ∘_v (D[loop^k] ∘ α)`). In particular, over constant families `E = Const(𝟙_cat)`, `D = Const(C)`, `ℐ` yields a functor `WalkingEnd → C` sending `loop^n ↦ c_loop^n` **judgmentally**.

### 7.2 `WalkingArrow` (`𝕀 = {0 → 1}`) & Directed Join `A ⋆ B`

- **`WalkingArrow : StrictCat(0)`**: Objects `0, 1`, generating arrow `seg : 0 → 1` (`Hom(0,0) ≃ 1`, `Hom(0,1) ≃ 1`, `Hom(1,1) ≃ 1`, `Hom(1,0) ≃ Empty`). Eliminates into functors `walking_arrow_rec(C, c₀, c₁, f) : Functor(WalkingArrow, C)` (`0 ↦ c₀`, `1 ↦ c₁`, `seg ↦ f` judgmentally) and into lax/oplax transformations `walking_arrow_ind_transf(m, C, F, G, α₀, α₁, sq) : Transf^1_m(WalkingArrow, C; F, G)` from boundary 1-cells `α₀, α₁` and a 2-cell square `sq`.
- **Directed Join `A ⋆ B`**: Inclusions `inl : A → A ⋆ B` and `inr : B → A ⋆ B` with unique terminal cross-arrows `χ_{a,b} : inl(a) → inr(b)` and empty reverse hom `Hom(inr b, inl a) ≡ Path(Empty)`. Eliminates into any `C` via `join_elim(F_L, F_R, γ) : Functor(A ⋆ B, C)` where `γ : Transf^1_lax(A^op × B, C; F_L ∘ π₁, F_R ∘ π₂)`, satisfying **judgmental 3-component `β` and `η`**:
  `join_elim(F_L, F_R, γ) ∘ inl ≡ F_L`, `join_elim(F_L, F_R, γ) ∘ inr ≡ F_R`, `join_observe_cross(join_elim(F_L, F_R, γ)) ≡ γ`, and `join_elim(H ∘ inl, H ∘ inr, join_observe_cross(H)) ≡ H`.

### 7.3 Free Groupoidification `Groupoidify(C)` (`Groupoidify ⊣ Path`)

For `C : StrictCat(u)`, `Groupoidify(C) : Grpd(u)` has the following rules.
- Point constructor `pt(x) : Groupoidify(C)` for `x : Obj(C)`, and universal ω-functor `η_C : Functor(C, Path(Groupoidify(C)))` satisfying `η_C[x] ≡ pt(x)` and **judgmental spine homomorphism**:
  `η_C[id_x] ≡ refl_{pt(x)}` and `η_C[g ∘ f] ≡ η_C[g] ∙ η_C[f]`;
- Recursor `groupoidify_rec(C, X, F, s) : X` for `X : Grpd(w)` and `F : Functor(C, Path(X))`, with **judgmental point-`β`** `groupoidify_rec(C, X, F, pt(x)) ≡ F[x]` and **propositional arrow-`β`** `groupoidify_rec_beta(F, f) : ap_{rec(F)}(η_C[f]) = F[f]`;
- For a whole F ∶ Functor(C, Path X) and g ∶ Groupoidify(C) → X,
  define Ext(F) by recursion and Res(g) by Path(g) ∘ η_C. The trusted
  HIT laws give paths Res(Ext(F)) = F and Ext(Res(g)) = g. Only inputs
  at the indicated types are allowed. The checker computes both
  endpoints. Thus (Groupoidify(C) → X) ≃ Functor(C, Path X) as
  types for arbitrary groupoidal X.
- Homotopy induction `groupoidify_homotopy` on point and edge data
  alone requires the target to be a 1-type.

With C = Path X the unit acts recursively by ap. Reflection gives
Groupoidify(Path X) ≃ X, so a general 1-type bound would imply the
same bound on every X. The suspension of the circle refutes this in
`Completion.sphere`. A structural rule certifies the bound for the
terminal category, walking arrow, walking endomorphism and cones
formed by joining with a terminal factor. The optional 1-type
reflection `Groupoidify.trunc1` uses `Trunc 2` (level zero gives
propositions and level one gives sets).

### 7.4 Yoneda-Reindexed Grothendieck Sheafification `Sheafify(K, cov, P)`

For a small strict site `(K : StrictCat(0), cov)` with local path Homs or finite products of them and presheaf `P : Psh(K) := Functor(K^op, Grpd_cat(0))`, `Sheafify(K, cov, P) : Psh(K)` is a localization HIT in `Psh(K)` generated by:
- Pointwise inclusion `sheaf_ret(U, s) : Sheafify(P)[U]` (`s : P[U]`);
- **Yoneda-reindexed amalgamation `sheaf_glue(U, V, α : V →_K U, S, hCov, match) : Sheafify(P)[V]`**, closing under site restriction `α` so `(Sheafify P)[β](glue(U, V, α, …)) ≡ glue(U, W, α ∘ β, …)` holds **judgmentally on presheaf functoriality**;
- Fibrewise set truncation, local-section recovery and silent-cover
  coherence are explicit HIT evidence. The recursor requires a
  supplied map and a set-valued sheaf as target. The library checks
  terminal and binary-product preservation. General pullback
  preservation would require a further proof.

The pointwise product and the presheaf of component maps with their
naturality paths are library constructions. Restriction precomposes
both fields. With a set-valued target, the naturality law is
proposition-valued. A coherent higher mapping object requires
additional laws beyond this record.

---

## 8. Definitional Equality via NbE & Explicit Metatheoretic Status

### 8.1 Generic Functorial Variables vs. Object Variables

The checker compares functors on a fresh functorial input. It also
checks their open arrow action when movement is possible, including
through composites and projections. For explicitly reconstructed
Hom actions it compares the residual functors. A neutral F out of
Path X need not be definitionally equal to the Path lift rebuilt
from its object action. The latter acts by ap. Path induction
can give a comparison at an observed path. Substituting one
functor for the other by conversion alone would fail under an
observer of their action.

Why must `𝐱 :^fun A` be distinguished from `x₀ :^obj Obj(A)`? Consider `A = WalkingEnd`, where `Obj(WalkingEnd) ≡ Unit`. An ordinary object variable `x₀ :^obj Unit` triggers `Unit`-`η` (`x₀ ≡ ⋆`), which would evaluate both `id_{WalkingEnd}[x₀]` and `(const ⋆)[x₀]` to `⋆`—and if conversion only inspected objects or collapsed `𝐱` to `⋆`, functoriality invariants on `loop : ⋆ → ⋆` would break under substitution! In `endash`, `𝐱 :^fun A` reduces to `⋆` **if and only if `A ≡ 𝟙_cat`**; on `WalkingEnd`, `𝐱` remains neutral while `fapp1` distinguishes `id[loop] ≡ loop` from `(const ⋆)[loop] ≡ id_⋆`.

### 8.2 Canonical Došen Spines & Sesquicategory Whiskering

In non-structural Hom categories, 1-cells normalize to flat associative spines `[f_n, …, f_1]` representing `f_n ∘ ⋯ ∘ f_1` (`[] = id`) governed by five confluence-preserving rules:
1. **Identity drop**: `id` is omitted on insertion.
2. **Inward neutral functor fusion**: For neutral `F : A → B` with `A ≢ 𝟙_cat`, `F[g] ∘ F[f] ↦ F[g ∘ f]` and `F[id] ↦ []`.
3. **Outward concrete/eliminator homomorphism**: Concrete `λ^f` and HIT eliminator functors distribute over spines `H[f_n ∘ ⋯ ∘ f_1] ↦ H[f_n] ∘ ⋯ ∘ H[f_1]`.
4. **One-sided neutral transformation unfolding**: Neutral `ε : F ⇒ G` (`cart`/`lax`) unfolds `ε[p] ↦ ε_y ∘ F[p]` (never two-sided rewrite absorption, which would create a critical pair at `A = 𝟙_cat` forcing `α ∘ β ≡ β ∘ α` on arbitrary endomorphisms!).
5. **Sesquicategory whiskering normal form (`dim ≥ 2`)**: Higher whiskering distributes over vertical spines, decomposes multi-atom 1-cell whiskers `(g₂ ∘ g₁) ▷ α ↦ g₂ ▷ (g₁ ▷ α)` and `α ◁ (f₂ ∘ f₁) ↦ (α ◁ f₂) ◁ f₁`, and commutes left/right whiskers to canonical outer-left order `(g ▷ α) ◁ f ↦ g ▷ (α ◁ f)`, making vertical composition of lax `k`-transfors strictly associative on cylinder fillers (`(θ₃ ∘ θ₂) ∘ θ₁ ≡ θ₃ ∘ (θ₂ ∘ θ₁)`).

### 8.3 Conversion of transformations and glued definitions

The conversion procedure can close identical heads by congruence. For
two transformations with a common source and target it can compare
their components at a fresh object. In a non-Cartesian mode it also
observes the comparison at a generic functorial arrow when the source
Hom is nonterminal. In Cartesian mode it compares explicit naturality
witnesses at a fresh arrow when present and the source Hom is
nonterminal. Conversion of the resulting values depends on the type
of the target. This test does not enumerate the arrows of WalkingEnd.
Each additional Hom or cylinder requested by a term still needs its own
action. These conversion checks alone establish no extensionality
theorem for arbitrary infinite towers.

For a transparent definition the evaluator stores its head, arguments
and a delayed body. It can compare matching heads by checking the
arguments before forcing the bodies. Argument conversion can be costly.
A mismatch can require unfolding, ordered by definition height. Theorem
bodies are opaque. These rules are separate from the mathematical
question of termination for the full calculus.

### 8.4 Explicit Metatheoretic Status & Open Boundaries

| Property | Status in `endash` |
| --- | --- |
| Explicit Core typechecking & `0`-axiom verification of the entire standard & monograph library | **Machine-checked** (`printAxioms === []` through the `35,320 LOC` TCB) |
| Concrete internal consistency witnesses (`WalkingEnd` modeled by `(ℕ, +, 0)` and `List(Unit)`; `¬IsSet(𝕊¹)`; `¬IsIso(WalkingEnd.loop)`; `¬IsIso(WalkingArrow.seg)`) | **Machine-checked** (`0` axioms) |
| Regression coverage (`NC-1` through `NC-52b`, 361 active test files, 24 historical files excluded) | **Machine-checked** (rejecting `GrayCat` interchange, `Hom_C(x, x)` variance clashes, `Unit`-`η` collapse on `WalkingEnd`, UIP on `𝕊¹`, dim-`k` transfor truncation, & `sorry`/tampered snapshots) |
| User-extensible general schema for arbitrary higher-dimensional directed HIT cell complexes | **Open research boundary** (each active directed/topos HIT is individually specified in the kernel) |
| Global strong normalization, canonicity, & decidability of conversion across the full combined calculus | **Open metatheoretic research questions** |
| Denotational soundness & completeness in a full weak `(∞, ω)`-category / `(∞, 2)`-sheaf model | **Open metatheoretic research question** |

---

## 9. Worked Formal Micro-Derivations

### 9.1 Derivation A: `Obj(Hom_{WalkingEnd}(⋆, ⋆)) ≃ ℕ` and `¬IsIso(loop)`

1. **Action Functor into `Grpd_cat(0)`**: Instantiate `(WE-IND)` (composed with `const_sec_to_fun`, §6.3) over `E := Const_{WalkingEnd}(𝟙_cat)` and `D := Const_{WalkingEnd}(Grpd_cat(0))` (`Hom_{Grpd_cat(0)}(X, Y) ≡ Path(X → Y)`) with base object `ℕ : Grpd(0)` and generating endomorphism `succ : ℕ → ℕ`. This yields a strict ω-functor
   `act : Functor(WalkingEnd, Grpd_cat(0))`
   satisfying `act[⋆] ≡ ℕ` and `act[loop] ≡ succ : ℕ → ℕ`.
2. **Encoding Morphisms as Natural Numbers**: For any endomorphism `w : Obj(Hom_{WalkingEnd}(⋆, ⋆))`, `act[w]` has type `ℕ → ℕ`; define
   `encode(w) := act[w](0) : ℕ`.
3. **Judgmental Computation on Loop Powers**:
   By spine homomorphism of `walking_ind_funcd` (§7.1) and composition in `Grpd_cat(0)`:

   ```text
   encode(id_⋆)                ≡  act[id_⋆](0)                ≡  id_ℕ(0)              ≡  0
   encode(loop ∘ loop ∘ loop)  ≡  act[loop](act[loop](act[loop](0)))  ≡  succ(succ(succ(0)))  ≡  3
   ```

   Thus `encode(loop³) = 3` holds **by `refl_3`**! Conversely, `decode : ℕ → Obj(Hom_{WalkingEnd}(⋆, ⋆))` defined by `nat_elim` (`0 ↦ id_⋆`, `succ n ↦ loop ∘ decode(n)`) satisfies `encode(decode(n)) = n` by `ℕ`-induction and `decode(encode(w)) = w` by contextual `walking_ind_funcd` induction, yielding `Obj(Hom_{WalkingEnd}(⋆, ⋆)) ≃ ℕ`.
4. **Refuting Invertibility (`¬IsIso(loop)`)**:
   Suppose `g : ⋆ →_{WalkingEnd} ⋆` satisfies `p : g ∘ loop = id_⋆` (or `loop ∘ g = id_⋆`). Applying `ap_{encode}` to `loop ∘ g = id_⋆` yields `succ(encode(g)) =_ℕ 0`, which eliminates into `Empty` via large elimination on `Grpd(0)` (`0 ↦ Unit`, `succ _ ↦ Empty`). Hence `IsIso(loop) → Empty` (`0` axioms).

### 9.2 Derivation B: `Groupoidify(WalkingEnd) ≃ 𝕊¹`

1. **Forward Map `Φ : Groupoidify(WalkingEnd) → 𝕊¹`**:
   Using `(WE-IND)` into `Path(𝕊¹)`, construct the strict ω-functor `L : Functor(WalkingEnd, Path(𝕊¹))` with `L[⋆] ≡ base` and `L[loop] ≡ circle_loop : base =_{𝕊¹} base`. By `groupoidify_rec` (§7.3), `Φ := groupoidify_rec(WalkingEnd, 𝕊¹, L)` satisfies:
   - `Φ(pt(⋆)) ≡ base` (judgmentally by `refl`), and
   - `groupoidify_rec_beta(L, loop) : ap_Φ(η[loop]) = circle_loop`.
2. **Backward Map `Ψ : 𝕊¹ → Groupoidify(WalkingEnd)`**:
   The level-checked eliminator `circle_ind` (§4.3) applies to `(pt(⋆), η[loop] : pt(⋆) = pt(⋆))`, yielding `Ψ : 𝕊¹ → Groupoidify(WalkingEnd)` with:
   - `Ψ(base) ≡ pt(⋆)` (judgmentally by `refl`), and
   - `circle_ind_loop_beta : ap_Ψ(circle_loop) = η[loop]`.
3. **Roundtrip Homotopies**:
   - On `𝕊¹`: `Φ(Ψ(base)) ≡ base` holds by `refl`, and on `circle_loop`, functoriality `ap_{Φ ∘ Ψ}(circle_loop) = ap_Φ(ap_Ψ(circle_loop)) = ap_Φ(η[loop]) = circle_loop` closes `Π (z : 𝕊¹), Φ(Ψ(z)) = z` by `circle_ind`.
   - The separate 1-type witness for `Groupoidify(WalkingEnd)` allows
     the following comparison by homotopy on points and edges.
     `Ψ(Φ(pt(⋆))) ≡ pt(⋆)` holds by `refl`, and `ap_{Ψ ∘ Φ}(η[loop]) = η[loop]` closes `Π (w : Groupoidify(WalkingEnd)), Ψ(Φ(w)) = w` via `groupoidify_homotopy` + `(WE-IND)`. Applying `ua` yields `Groupoidify(WalkingEnd) =_{Grpd(0)} 𝕊¹` with `0` axioms.
