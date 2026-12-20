# Bounded truth-table degrees

Lean 4.37.0 and Mathlib. The goal is to prove that every order automorphism
of the bounded truth-table degrees is the identity. **The proof is in progress.**

## Checked results

* [Basic](Btt/Basic.lean) defines fixed Boolean circuits with computable
  oracle wires, proves closure under composition and a uniform bound on
  computable nonadaptive query lists, and constructs the partially ordered
  quotient by mutual reducibility.
* [Tables](Btt/Tables.lean) proves that these circuits are exactly the padded
  truth tables with a fixed finite list of computable queries and a computable
  bit for each possible answer pattern. The padding bound is per reduction.
* [Interference](Btt/Interference.lean) proves that a single-coordinate XOR
  mask forces essential dependencies through the query set of the test.
  It also proves that for a finitely determined bit its essential coordinates
  suffice. The supports themselves need not be computable.
* [Decoding](Btt/Decoding.lean) proves that copying two templates block by
  block decodes all selected bits given the spacing and interference conditions.
* [Rigidity](Btt/Rigidity.lean) proves the copy uses one oracle query and
  derives the **conditional** theorem `Btt.rigidity_of_decoders`.
  Its arguments include decoders for the automorphism and its inverse.

## What remains

The missing mathematical theorem is existence of a decoder for every
automorphism. This includes Borel representation, local finite dependence
and interpolation, computable use bounds, the simultaneous category
argument producing the normalized mask tests and recovery equation,
and the effective coloring and spacing construction. The mask test
in this project is a hypothesis after fixing the selector and absorbing
its parameters. The passage to that form from a comeager rectangle
still needs proof.

## Build and audit

```sh
lake exe cache get Mathlib.Computability.Partrec Mathlib.Order.RelIso.Basic
lake build
lake env lean scripts/Audit.lean
```
