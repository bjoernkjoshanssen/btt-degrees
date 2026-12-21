module

public import Mathlib.Computability.Partrec
public import Mathlib.Order.RelIso.Basic
public import Mathlib.SetTheory.Cardinal.Defs

/-!
# Rigidity of the bounded truth-table degrees

An oracle is the characteristic function of a subset of the natural numbers.
We specify the full degree order by its comparison on representatives.
Existence prevents the rigidity statement from holding vacuously.
-/

@[expose] public section
set_option autoImplicit false

namespace Btt.Palomar

/-- A fixed list of computable query functions gives a single bound for all
inputs n. For each possible answer pattern, a computable function supplies
the truth-table entry at n. Only patterns of length qs.length are used,
so there are finitely many relevant rows. Shorter tables can be padded. -/
def BoundedTT (X Y : ℕ → Bool) : Prop :=
  ∃ (qs : List (ℕ → ℕ)) (row : List Bool → ℕ → Bool),
    (∀ q ∈ qs, Computable q) ∧ (∀ bs, Computable (row bs)) ∧
    ∀ n, X n = row (qs.map fun q => Y (q n)) n

/-- Surjectivity includes all degrees. Antisymmetry identifies exactly
the pairs of oracles mutually reducible by bounded truth tables. -/
def Presents {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) : Prop :=
  Function.Surjective d ∧ ∀ X Y, d X ≤ d Y ↔ BoundedTT X Y

/-- The degree order exists. -/
theorem exists_presentation :
    ∃ (D : Type) (ord : PartialOrder D) (d : (ℕ → Bool) → D), @Presents D ord d := by
  sorry

/-- Every order automorphism is the identity, so the automorphism group
has cardinality one. No regularity of the automorphism is assumed. -/
theorem rigidity {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) (hd : Presents d) :
    (∀ π : D ≃o D, π = OrderIso.refl D) ∧ Cardinal.mk (D ≃o D) = 1 := by
  sorry

end Btt.Palomar
