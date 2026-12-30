<a id="chapter-15"></a>

# Chapter 15. The Native Boolean Univalence Obstruction and Quotient `ua(xor)` Resolution

When Homotopy Type Theory meets Kleene realizability, a striking tension emerges between
**univalence** on the two-element type $\mathbf{2} = \mathsf{Bool}$ and **single-name
native basepoints** (@hct[14.2], @hct[15.2]). In `endash`'s ambient groupoid universe
`Grpd 0` (@vol0[chapter-26]), univalence turns negation $\mathrm{not} : \mathbf{2} \simeq \mathbf{2}$
into a non-trivial loop `Realizability.uaBoolFlip` ($p_{\mathrm{flip}} : \mathbf{2} = \mathbf{2}$)
satisfying $\mathsf{coe}(p_{\mathrm{flip}}, \mathsf{false}) \equiv \mathsf{true}$ judgmentally.
Yet in any native assembly universe whose $\mathbf{2}$-point carries a single fixed
realizer $r_{\mathbf{2}}$, both $\mathsf{refl}_{\mathbf{2}}$ and $p_{\mathrm{flip}}$ live over
the *same* realizer $r_{\mathbf{2}}$ (@hct[15.1])—making uniform computational tracking
of $\mathsf{coe}$ across ambient loops provably impossible (`NC-30` Part i)!

> **Alignment Box 15.1 — Swan–Uemura Separation, Native Obstruction, & Quotient `uaXor` Resolution (@hct[14.2] / @hct[15.1] / @hct[15.2] / @hct[15.4] / @hct[15.5]).**
>
> - **Classical Model-Theoretic Separation:** Constructs external cubical assembly models
>   showing that naive univalent universes fail Church's Thesis unless universe loops carry
>   non-trivial computational realizers.
> - **Synthetic `endash` Formulation (`Realizability.BooleanUnivalence`, `0` axioms):**
>   `Realizability.uaBoolFlip` (`Realizability.uaBoolFlip_ne_refl`) witnesses ambient
>   Boolean univalence, and `Realizability.commonName_loop_code_invariant` proves that
>   constant-realizer native loops preserve codes. On the modest $\mathbf{2}$-fibre
>   `Realizability.BoolAssembly` (`Realizability.boolAssembly_isModest`),
>   `Realizability.native_boolean_univalence_obstruction` refutes uniform native transport
>   (`NativeUnivalentBoolFamily -> Empty`, `NC-30` Part i).
> - **Quotient $BC_2$ Resolution & No-Lex-Back Corollary:** Indexing equivalences by
>   $b : \mathbf{2}$ via `Realizability.xorEquiv` and `Realizability.uaXor` equips each
>   loop with realizer `boolToBitCode b`, allowing the closed `CodeVal` program
>   `Realizability.codeXorPair` to track $\mathsf{coe}(\mathsf{uaXor}(b), x)$ in $6$ ticks
>   (`Realizability.trackedBoolTransport_correct`), while
>   `Realizability.no_lex_univalent_functor_to_native_asm` (`NC-30` Part ii)
>   refutes the proposed common-name transport in
>   `Realizability.LexCollapseToNativeBool`.

## 15.1 Ambient Boolean Univalence and the Native Basepoint Obstruction

Applying `ua` to the involutive equivalence `Realizability.boolFlipEquiv` produces
`Realizability.uaBoolFlip` with `Realizability.coe_uaBoolFlip_false` ($\mathsf{coe}(p_{\mathrm{flip}}, \mathsf{false}) = \mathsf{true}$)
and `Realizability.uaBoolFlip_ne_refl`. Suppose a native assembly family
(`Realizability.NativeUnivalentBoolFamily`) assigns a single realizer $r_{\mathbf{2}}$ to
its $\mathbf{2}$-basepoint and tracks $\mathsf{coe}(p, -)$ on `Realizability.BoolAssembly`
via a single program $c_{\mathrm{tr}}$. Evaluating $c_{\mathrm{tr}}$ on $\langle r_{\mathbf{2}}, 0 \rangle$
must halt with output $0$ for $p = \mathsf{refl}$ and output $1$ for $p = p_{\mathrm{flip}}$,
violating `Computability.evalUniv_unique` (`Realizability.native_boolean_univalence_obstruction`).
<!-- evidence:VOL3-CH15-NATIVE-BOOLEAN-OBSTRUCTION -->

## 15.2 Quotient $C_2$-Tracked `uaXor` Resolution and No-Lex-Collapse

Tracking the two loops separately (@vol0[chapter-27], @hct[15.4])
distinguishes the identity and negation loops by explicit bit realizers $b \in \{\mathsf{false}, \mathsf{true}\}$
via `Realizability.uaXor`. The internal universal program `Realizability.codeXorPair`
branches on the loop realizer bit and computes exact univalent transport in $6$ steps
(`Realizability.trackedBoolTransport_correct`), whereas collapsing those tracked loops
back to a single native realizer (`Realizability.LexCollapseToNativeBool`) is refuted by
`Realizability.no_lex_univalent_functor_to_native_asm` (@hct[15.5]).
The contradiction takes one fixed input name and one program
computing both transports. A statement about all left-exact
functors would have to derive this condition from the proposed
preservation laws.
<!-- evidence:VOL3-CH15-TRACKED-XOR-AND-NO-LEX -->

```en
import Realizability.BooleanUnivalence

namespace Vol3.Ch15

theorem xor_loop_flips_false_in_six_ticks :
    Computability.evalUniv
      6
      Realizability.codeXorPair
      (Computability.CodeVal.pair
        (Computability.boolToBitCode true)
        (Computability.boolToBitCode false))
    = Option.some (Computability.boolToBitCode (coe (Realizability.uaXor true) false)) :=
  Realizability.trackedBoolTransport_correct true false

end Vol3.Ch15
```
