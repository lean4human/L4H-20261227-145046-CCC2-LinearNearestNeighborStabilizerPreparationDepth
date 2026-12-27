# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Preparation depth for stabilizer states on a line

## Original statement

    Every $n$-qubit stabilizer state on a line can be prepared from $|0\rangle^{\otimes n}$ at CNOT depth at most $n+\lceil n/2\rceil+3$ with fixed output order.

## Source or original work

    The authors analyze exact synthesis of Clifford operators and preparation of stabilizer states on a line in their December 2026 preprint.

## Definitions and assumptions

    Use $n\ge1$ qubits on a line, with adjacent CNOT gates in either direction. Each CNOT layer may contain only gates with disjoint supports. Count the number of CNOT layers and allow single-qubit Clifford gates at zero CNOT depth. The circuit uses exactly those wires and preserves the assigned output labels.
