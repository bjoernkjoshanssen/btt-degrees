# Bounded truth-table degrees

Every order automorphism of the bounded truth-table degrees is the identity.
The main theorem in [Main](Btt/Main.lean) has no regularity assumptions.

```lean
theorem Btt.rigidity (π : Btt.Degree ≃o Btt.Degree) :
    π = OrderIso.refl Btt.Degree
```

Here an oracle is a function from ℕ to Bool. The query bound is a constant
for the entire reduction. Both the query positions and the truth table can
vary computably with the input. See [Tables](Btt/Tables.lean) for the
equivalence with the circuit definition used to construct the quotient.

## Palomar statement

[Challenge.lean](Challenge.lean) imports only Mathlib. Read its two definitions
first. The list of query functions is chosen **before** the input n. If its
length is k, only the 2^k Boolean answer patterns of that length are used.
The values of the row function at other lengths have no effect.

* `Btt.Palomar.exists_presentation` proves that a partial order with exactly
  this comparison exists. [Solution.lean](Solution.lean) uses the circuit
  quotient and `Btt.table_iff_circuit` to verify both directions.
* `Btt.Palomar.rigidity` proves that every order automorphism in every such
  presentation is the identity and that the automorphism group has
  cardinality one. Choosing representatives yields an order isomorphism
  with the quotient. Conjugating by that isomorphism reduces the claim to
  `Btt.rigidity`.

The two deliberate `sorry` declarations in the Challenge specify the proof
obligations. The Solution and the development it imports contain no proof
placeholders. [comparator.json](comparator.json) selects both theorems.
[formalization.yaml](formalization.yaml) records the draft, prior work,
AI contributions and review status.

## Proof outline

1. Construct a countable family of Borel candidates for the image of each
   degree by pulling back independent columns. A comparison on generic
   lists detects the correct candidates by a Borel test. Select a Borel
   representative and restrict it to a common residual set on which every
   output bit is continuous.
2. Use masks to obtain a lift with uniformly bounded finite dependence.
   Boolean interpolation and generic parameter removal give the degree
   upper bound everywhere. Simultaneous shift and mask equations yield a
   computable bound on the positions of the dependencies.
3. Combine lifts for the two directions on a common rectangle. Thin a
   computable sequence to avoid interference and decode by copying two
   templates. Applying the resulting inequalities in both directions gives
   rigidity.

## Guide to the proof

* [BorelGenericMeet](Btt/BorelGenericMeet.lean) constructs a Borel selector
  for existing meets. [BorelMask](Btt/BorelMask.lean) constructs the candidates.
* [BorelGenericList](Btt/BorelGenericList.lean),
  [BorelTranslatedList](Btt/BorelTranslatedList.lean) and
  [BorelCompareRows](Btt/BorelCompareRows.lean) prove the comparison criterion.
  [BorelCategoryQuantifier](Btt/BorelCategoryQuantifier.lean) and
  [BorelRigidity](Btt/BorelRigidity.lean) give `BttRep.inducedByBorel`.
  [Main](Btt/Main.lean) converts residual sets to generic predicates and
  applies `Btt.rigidity_of_representatives` to both directions.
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
  mask test. This gives `Btt.rigidity_of_recovery`.
* [Rectangles](Btt/Rectangles.lean) and [MaskRectangle](Btt/MaskRectangle.lean)
  refine simultaneous equations and normalize the mask test.
* [EffectiveLift](Btt/EffectiveLift.lean) and [Represented](Btt/Represented.lean)
  construct use witnesses and recovery circuits. The theorem
  `Btt.rigidity_of_representatives` needs only representatives continuous
  on generic domains for the automorphism and its inverse.

## Source of the representation argument

The Borel modules adapt the
[tt-auto proof](https://github.com/bjoernkjoshanssen/tt-auto/tree/968b04527849fc6e2e3b055f53733b6c06ae7fdb/RequestProject/TT)
to btt circuits. Coordinatewise XOR replaces 2-adic addition. Each sum bit
uses just one bit of each operand, and repeating the translation cancels it.
The adapted files are included under Apache-2.0. See the
[license](third_party/tt-auto/LICENSE) and [notice](third_party/tt-auto/NOTICE).
The project has no dependency on the tt-auto repository.

## Build and audit

With Lean 4.37.0 and the pinned Mathlib version, run

```sh
lake exe cache get Mathlib.Computability.PartrecCode Mathlib.Order.RelIso.Basic \
  Mathlib.Topology.Baire.BaireMeasurable Mathlib.Topology.Baire.Lemmas \
  Mathlib.Topology.Baire.CompleteMetrizable Mathlib.Topology.MetricSpace.PiNat \
  Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
lake build
lake env lean scripts/Audit.lean
```

The audit includes the core theorem and both Palomar theorems. Their
only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

For an independent comparison, use a fresh checkout on Linux with
Bubblewrap installed. Fetch the same Mathlib cache and run
`lake comparator --config comparator.json`. The read-only GitHub workflow
runs the pinned Palomar mechanical preflight on the PR head and on main.
It does not submit an entry to the registry.

This project is distributed under the [Apache License 2.0](LICENSE).
