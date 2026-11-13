#!/usr/bin/env python3
"""Finite strict 2-category checks for the inverse-assembly proof boundary.

B^2(M) has one object, one 1-cell, and the commutative monoid M as its
2-cells. Both 2-cell compositions use M's operation. The source is the
walking arrow. Constant diagrams have identity 1-cell action, so a normal
lax transformation is determined by its comparison a in M. A modification
from a to b with components (m0,m1) obeys b+m0=m1+a.

This is independent semantic evidence, not an implementation or an omega
inverse-assembly theorem. In particular, failure of specified unit paths to
assemble does not imply nonexistence of another coherent unit choice.
"""
from itertools import product
import json


def check_monoid(name, op):
    cells = (0, 1)
    for a in cells:
        assert op(0, a) == a == op(a, 0)
    for a, b, c in product(cells, repeat=3):
        assert op(op(a, b), c) == op(a, op(b, c))
    for a, b in product(cells, repeat=2):
        assert op(a, b) == op(b, a)
    for a, b, c, d in product(cells, repeat=4):
        assert op(op(a, b), op(c, d)) == op(op(a, c), op(b, d))
    invertible = tuple(a for a in cells if any(op(a, b) == 0 == op(b, a) for b in cells))

    def modification(a, b, m0, m1):
        return op(b, m0) == op(m1, a)

    def reversible_modification(a, b):
        return [(m0, m1) for m0, m1 in product(invertible, repeat=2)
                if modification(a, b, m0, m1)]

    return name, op, cells, invertible, modification, reversible_modification


def main():
    _, join, cells, units, mod, reversible = check_monoid("Boolean join", max)
    assert units == (0,)
    # Every component 1-cell is literally the identity, hence invertible.
    # The non-strict comparison 1 cannot have a whole inverse transformation.
    attempts = {str(b): reversible(join(1, b), 0) for b in cells}
    assert all(not values for values in attempts.values())

    _, add, cells, units, mod, reversible = check_monoid("Z/2", lambda a, b: (a + b) % 2)
    assert units == cells
    # Strict forward D and independently strict inverse E have comparison 0.
    # The chosen component units h0=0,h1=1 do not form a modification E D=>id.
    assert not mod(0, 0, 0, 1)
    # Keeping those same component units is possible with a canonical inverse
    # whose invertible comparison is 1. Its component 1-cells are unchanged.
    assert mod(add(0, 1), 0, 0, 1)
    assert (0, 1) in reversible(1, 0)
    assert mod(0, 1, 0, 1)  # inverse modification (negation equals itself)
    assert (add(0, 0), add(1, 1)) == (0, 0)
    # The independently strict inverse also has coherent, different units.
    assert mod(0, 0, 0, 0)

    print(json.dumps({
        "model": "walking-arrow diagrams in the finite strict 2-categories B^2(M)",
        "axioms_checked": ["units", "associativity", "commutativity", "interchange"],
        "unrestricted_lax_counterexample": {
            "monoid": "Boolean join", "forward_comparison": 1,
            "all_component_1_cells_identity": True,
            "inverse_comparison_candidates": attempts,
            "whole_inverse_exists": False,
        },
        "chosen_unit_coherence": {
            "monoid": "Z/2", "strict_forward_comparison": 0,
            "component_units": [0, 1],
            "independently_strict_inverse_preserves_chosen_units": False,
            "inverse_comparison_preserving_those_units": 1,
            "component_1_cells_changed": False,
            "different_coherent_units_for_strict_inverse": [0, 0],
        },
        "limits": [
            "Not a proof of any general omega inverse criterion.",
            "Does not refute inversion of a strict or pseudonatural transformation.",
            "Does not prove that the specific nerve encoder has no coherent units.",
            "Does not qualify the extracted laxity action of the LP proposal.",
        ],
    }, indent=2))


if __name__ == "__main__":
    main()
