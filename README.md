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
  and constructs the decoder from normalized local data. It proves
  `Btt.rigidity_of_localData`.
* [MaskInfo](Btt/MaskInfo.lean) and [Locality](Btt/Locality.lean) show
  how relative continuity and simultaneous dense mask tests yield a total
  extension with uniformly finite supports. For d mask queries the proof
  bounds the support size by 2^d, sufficient for interpolation.
* [Interpolation](Btt/Interpolation.lean) proves the Boolean difference
  identity and its degree consequence. If each output depends on at most
  k positions, a common upper degree for the values at the non-base
  vertices of a cube of dimension greater than k bounds the base value.
* [Category](Btt/Category.lean), [GenericTools](Btt/GenericTools.lean),
  [Uniform](Btt/Uniform.lean) and [Triple](Btt/Triple.lean) develop the
  Cantor-space category argument using cylinders. A generic predicate
  contains the intersection of countably many sets each of which contains
  a subcylinder of every cylinder. Fusion proves this intersection is nonempty.
* [Enumeration](Btt/Enumeration.lean) counts circuits using computable wires
  and finite trees. [Removal](Btt/Removal.lean) removes an arbitrary generic
  parameter by forcing every candidate reduction to fail if the degree
  inequality is false.
* [LocalLift](Btt/LocalLift.lean) proves `Representative.localLift`. From a
  representative continuous on a generic domain, it obtains a total map
  correct generically with a uniform finite dependence bound.
  [GenericBound](Btt/GenericBound.lean) proves `LocalLift.upper` at every
  input by removing one Boolean difference direction at a time.
* [Wires](Btt/Wires.lean), [Propagation](Btt/Propagation.lean) and
  [DenseTest](Btt/DenseTest.lean) give `UseWitness.computableUse`.
  Given the normalized shift equations and dense mask test, a single
  sensitive position propagates to all later positions. Iterating
  computable upper bounds on witness locations suffices.
* [Recovery](Btt/Recovery.lean) derives the decoder hypotheses from local
  lifts with use witnesses and a normalized recovery equation with a dense
  mask test. The conditional endpoint is `Btt.rigidity_of_recovery`.

## What remains

For each direction of an automorphism we still need to construct the
following data.

1. A `Representative` from an arbitrary automorphism, e.g. by the Borel
   representation argument. The first local lift then follows.
2. A `UseWitness` after restricting the local lift. This requires
   simultaneous uniformization of the two shift equations and the mask
   equation, with compatible fixed prefixes.
3. A `Recovery` from the resulting lifts for the automorphism and its
   inverse. This requires a second simultaneous uniformization and
   normalization on a common rectangle.

The conditional endpoint takes explicit data as arguments. No axiom
asserts the existence of any of these witnesses.

## Build and audit

```sh
lake exe cache get Mathlib.Computability.PartrecCode Mathlib.Order.RelIso.Basic
lake build
lake env lean scripts/Audit.lean
```
