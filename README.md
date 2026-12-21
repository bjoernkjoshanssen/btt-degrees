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
* [Selection](Btt/Selection.lean) produces a computable increasing sequence
  avoiding earlier positions in each bounded interference list. It thins
  the sequence once per query slot. The choice of case for each slot need
  not be effective in an index for the list function.
* [Spacing](Btt/Spacing.lean) spaces that sequence for two computable use
  bounds. Neither bound needs to be monotone.
* [Construction](Btt/Construction.lean) builds the two computable templates
  and constructs the decoder from normalized local data. Its theorem
  `Btt.rigidity_of_localData` is the current conditional endpoint.
* [MaskInfo](Btt/MaskInfo.lean) and [Locality](Btt/Locality.lean) show
  how relative continuity and simultaneous dense mask tests yield a total
  extension with uniformly finite supports. For d mask queries the proof
  bounds the support size by 2^d, sufficient for interpolation.
* [Interpolation](Btt/Interpolation.lean) proves the Boolean difference
  identity and its degree consequence. If each output depends on at most
  k positions, a common upper degree for the values at the non-base
  vertices of a cube of dimension greater than k bounds the base value.

## What remains

The goal is to construct `LocalData π` for an arbitrary order automorphism.
The fields require two total maps H and K with the corresponding degree
upper bounds, computable use bounds, recovery on the tail of a zero-prefix
cylinder, and a mask test with computable uniformly bounded interference
lists. The decoder and template construction then applies in both directions.

The outstanding steps include Borel representation, the Baire category
arguments producing the dense tests, removal of generic parameters after
interpolation, the proof of computable use bounds and simultaneous
uniformization of recovery and mask tests. The locality and interpolation
results are independent lemmas until those arguments are supplied.

## Build and audit

```sh
lake exe cache get Mathlib.Computability.Partrec Mathlib.Order.RelIso.Basic
lake build
lake env lean scripts/Audit.lean
```
