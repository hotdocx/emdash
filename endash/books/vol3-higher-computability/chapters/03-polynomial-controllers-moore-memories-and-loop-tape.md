<a id="chapter-3"></a>

# Chapter 3. Polynomial Controllers, Moore Memories, and Loop-Tape Geometry

A finite-state Mealy machine bounds the information retained across clock ticks to its
internal carrier $S$. Unbounded computation arises when a finite or well-founded
**controller** is coupled to an extensible **memory** whose operations remain strictly
local at every step (@hct[2.5], @hct[3.2]). In set-theoretic presentations of Turing
machines, the tape is modeled as a global function $\mathbb{Z} \to \Sigma$ and locality
is proved by case-splitting over integer coordinates $i \in \mathbb{Z}$.

In `endash` (`Computability.ReadControlTape`), we replace coordinate arithmetic with
two native structural mechanisms from @vol0[chapter-5] and @vol0[chapter-26]:

1. **Polynomial `WType` Controllers (`Computability.PolyCtrl`):** Well-founded command
   trees built via kernel Martin-Löf $W$-types (`WType`), coupled compositionally to
   stateful Moore memories (`Computability.MooreMem`) by structural elimination
   `Computability.coupleCtrlMem`.
2. **Bilateral Zipper Tapes (`Computability.Tape`):** Centered triples
   $(\ell_{\mathrm{rev}}, (h, r)) : \mathsf{List}(\Sigma) \times (\Sigma \times \mathsf{List}(\Sigma))$
   whose head reads, writes, and single-cell shifts compute in $O(1)$ judgmental steps
   while preserving cells outside the active radius identically.

> **Alignment Box 3.1 — Polynomial Controller Coupling & Zipper Locality (@hct[2.5] / @hct[3.2]).**
>
> - **Classical Coordinate Tape:** Global arrays $t : \mathbb{Z} \to \Sigma$ with
>   pointwise frame lemmas $\forall j \neq i,\, t'(j) = t(j)$.
> - **Synthetic `endash` Formulation (`Computability.ReadControlTape`, `0` axioms):**
>   `Computability.PolyCtrl` models command-response protocols as
>   `WType (Sum Ret Cmd) ...`, and `Computability.Tape` centers the tape at the active
>   head so `Computability.moveLeft_moveRight_cons`, `Computability.writeHead_preserves_wings`,
>   and `Computability.moveRight_preserves_outer_tail` hold **judgmentally by `rfl`**.
> - **Homotopical Displacement & Certified Execution:** Signed head displacements
>   $\mathrm{disp} : \mathbb{Z}$ roundtrip through fundamental-group loops
>   $\Omega(S^1, \mathsf{base}) \simeq \mathbb{Z}$ (`Computability.tapeDisplacement_loop_roundtrip`),
>   and 1-tape unary increment is certified with `0` axioms by `by cas_trace`
>   (`Computability.unaryIncTape_cert`).

## 3.1 Well-Founded Polynomial Controllers and Moore Coupling

Fix a command space $\mathsf{Cmd} : \mathsf{Grpd}(0)$, a command-indexed response family
$\mathsf{Resp} : \mathsf{Cmd} \to \mathsf{Grpd}(0)$, and a return space
$\mathsf{Ret} : \mathsf{Grpd}(0)$. Defining the polynomial branching family
`Computability.polyCtrlBranch` to be $\mathsf{Empty}$ on $\mathrm{inl}(v)$ and
$\mathsf{Resp}(c)$ on $\mathrm{inr}(c)$, the initial polynomial controller algebra is

$$
\mathsf{PolyCtrl}(\mathsf{Cmd}, \mathsf{Resp}, \mathsf{Ret})
:= \mathsf{WType}\bigl(\mathsf{Ret} + \mathsf{Cmd},\ \mathsf{polyCtrlBranch}\bigr).
$$

Given any stateful Moore memory $M$ equipped with $\mathrm{exec} : M \to \Pi_{c : \mathsf{Cmd}} \bigl(M \times \mathsf{Resp}(c)\bigr)$
(`Computability.MooreMem`), `Computability.coupleCtrlMem` eliminates the controller tree
into $M \to M \times \mathsf{Ret}$ with judgmental $\beta$-laws
`Computability.coupleCtrlMem_ret` and `Computability.coupleCtrlMem_issue`.
<!-- evidence:VOL3-CH3-POLYCTRL-MOORE-COUPLING -->

## 3.2 Bilateral Zipper Tapes, Locality Frame Laws, and `Circle` Winding

For tape alphabet $\Sigma : \mathsf{Grpd}(0)$, `Computability.Tape` represents a
centered window $(\ell_{\mathrm{rev}}, (h, r))$ where $h : \Sigma$ lies directly under
the head, $\ell_{\mathrm{rev}}$ lists cells to the left in outward order, and $r$ lists
cells to the right. Writing $w$ (`Computability.writeHead`) leaves both wings
$(\ell_{\mathrm{rev}}, r)$ judgmentally unchanged (`Computability.writeHead_preserves_wings`),
and shifting right then left on an inhabited window (`Computability.moveLeft_moveRight_cons`)
computes to the identity by `rfl`. Moreover, net integer head displacements map
isomorphically to pointed loops on `Circle` via `Computability.tapeDisplacementToLoop`
(`Computability.tapeDisplacement_loop_roundtrip`), while `Computability.unaryIncTape_cert`
certifies multi-step 1-tape execution via `by cas_trace`.
<!-- evidence:VOL3-CH3-ZIPPER-TAPE-AND-WINDING -->

```en
import Computability.ReadControlTape

namespace Vol3.Ch3

theorem tape_shift_roundtrip_judgmental :
    Computability.moveLeft false
      (Computability.moveRight false (Computability.mkTape [true] false [true, false]))
    = Computability.mkTape [true] false [true, false] := rfl

theorem tape_winding_displacement_minus_two :
    Circle.encodeBase (Computability.tapeDisplacementToLoop (Int.negSucc 1))
      = Int.negSucc 1 :=
  Computability.tapeDisplacement_loop_roundtrip (Int.negSucc 1)

end Vol3.Ch3
```
