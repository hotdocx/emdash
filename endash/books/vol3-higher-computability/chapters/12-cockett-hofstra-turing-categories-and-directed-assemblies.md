<a id="chapter-12"></a>

# Chapter 12. Cockett–Hofstra Turing Categories and Directed Functorial Assemblies

Rather than treating PCAs and assemblies as isolated set-theoretic structures, Cockett
and Hofstra showed that computability is governed categorically by **Turing objects**—objects
$T$ equipped with a universal partial application morphism $T \times T \rightharpoonup T$
through which every parameterized partial map factors via currying (@hct[11.4]). In
Functorial Type Theory (@vol0[chapter-10]), we unite Turing factorization with Karoubi
split-idempotent retracts and **directed `WalkingEnd` functorial assemblies**.

> **Alignment Box 12.1 — Turing Factorization, Split Retracts, & Directed Clock Assemblies (@hct[11.4]).**
>
> - **Classical Restriction Categories:** Formulate partiality via idempotent restriction
>   endomorphisms $\bar{f} : X \to X$ on set-enriched categories.
> - **Synthetic `endash` Formulation (`Realizability.DirectedTuringCats`, `0` axioms):**
>   `Realizability.PartEquiv` compares computations in `Computability.Part` across
>   both halting equivalences and extracted outputs, and
>   `Realizability.codeVal_turing_factorization` proves that `Computability.CodeVal`
>   with `Computability.evalPart` and `Computability.s11` forms a canonical Turing object.
>   Computable retracts (`Realizability.SplitRetractOnCodeVal`) lift to modest Karoubi
>   assemblies (`Realizability.retractAssembly`, `Realizability.retractAssembly_isModest`),
>   and autonomous tracked endomorphisms carry actions of the directed clock `WalkingEnd`
>   (`Realizability.runDirectedClockAssembly`).

## 12.1 Canonical Turing Factorization of `CodeVal`

For two partial computations $u, v : \mathsf{Part}(T)$, `Realizability.PartEquiv`
packages a halting equivalence $e : \mathsf{Halts}(u.\mathrm{fst}) \simeq \mathsf{Halts}(v.\mathrm{fst})$
with output agreement $\prod_{h} \bigl(u.\mathrm{snd}(h) = v.\mathrm{snd}(e(h))\bigr)$.
Combining `Realizability.s11_halts_equiv` with output determinism
`Realizability.s11_part_val_agree` establishes `Realizability.codeVal_turing_factorization`:

$$
\mathsf{evalPart}\bigl(s^1_1(p, a),\, x\bigr)
\ \simeq_{\mathsf{Part}}
\ \mathsf{evalPart}\bigl(p,\, \langle a, x \rangle\bigr).
$$
<!-- evidence:VOL3-CH12-TURING-FACTORIZATION -->

## 12.2 Split-Retract Modest Assemblies and `WalkingEnd` Iteration

Given any computable split retract $A \xrightarrow{\mathrm{sec}} \mathsf{CodeVal} \xrightarrow{\mathrm{retr}} A$
(`Realizability.SplitRetractOnCodeVal`), `Realizability.retractAssembly` defines a
Karoubi assembly whose modesty holds unconditionally (`Realizability.retractAssembly_isModest`).
Equipping any assembly $X$ with a tracked step morphism $\mathrm{step} : \mathsf{AsmMorphism}(X, X)$
induces the `WalkingEnd` clock action `Realizability.runDirectedClockAssembly` via Došen
encoding. The program reads the hom element by `WalkingEnd.encode`
and iterates the tracked endomorphism that many times. The
underlying function at zero ticks is the identity by reflexivity
(`Realizability.runDirectedClockAssembly_zero`). The clock
itself has no negative tick. Even if a particular step happens
to be reversible, that extra fact supplies no reverse to the
clock generator.
<!-- evidence:VOL3-CH12-KAROUBI-AND-DIRECTED-ASSEMBLIES -->

```en
import Realizability.DirectedTuringCats

namespace Vol3.Ch12

theorem directed_nat_assembly_zero_tick :
    (Realizability.runDirectedClockAssembly
      Realizability.NatAssembly
      (Realizability.asmId Realizability.NatAssembly)
      (WalkingEnd.power 0)).fst
    = (fun (n : Nat) => n) := rfl

end Vol3.Ch12
```
