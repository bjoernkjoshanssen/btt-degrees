module

public import Btt
public import Mathlib.SetTheory.Cardinal.Defs

/-! The circuit quotient realizes the independent truth-table specification. -/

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

theorem canonical : Presents deg := by
  refine ⟨Quotient.exists_rep, fun X Y => ?_⟩
  rw [deg_le]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨qs, row, hq, hr, eq⟩ := table_iff_circuit.mpr hf
    exact ⟨qs, row, hq, hr, eq Y⟩
  · rintro ⟨qs, row, hq, hr, eq⟩
    exact ⟨fun Z n => row (answers qs Z n) n,
      table_iff_circuit.mp ⟨qs, row, hq, hr, fun _ _ => rfl⟩, (funext eq).symm⟩

/-- The degree order exists. -/
theorem exists_presentation :
    ∃ (D : Type) (ord : PartialOrder D) (d : (ℕ → Bool) → D), @Presents D ord d := by
  exact ⟨Degree, inferInstance, deg, canonical⟩

/-- Every order automorphism is the identity, so the automorphism group
has cardinality one. No regularity of the automorphism is assumed. -/
theorem rigidity {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) (hd : Presents d) :
    (∀ π : D ≃o D, π = OrderIso.refl D) ∧ Cardinal.mk (D ≃o D) = 1 := by
  choose rep hr using hd.1
  let e : D → Degree := fun a => deg (rep a)
  have cmp (a b : D) : e a ≤ e b ↔ a ≤ b := by
    unfold e
    rw [canonical.2, ← hd.2, hr, hr]
  have inj : Function.Injective e := fun a b h =>
    le_antisymm ((cmp a b).mp h.le) ((cmp b a).mp h.ge)
  have surj : Function.Surjective e := by
    intro a
    obtain ⟨X, rfl⟩ := canonical.1 a
    refine ⟨d X, le_antisymm ?_ ?_⟩ <;> unfold e <;> rw [canonical.2, ← hd.2, hr]
  let E : D ≃o Degree := ⟨Equiv.ofBijective e ⟨inj, surj⟩, cmp _ _⟩
  have fixed (π : D ≃o D) : π = OrderIso.refl D := by
    ext a
    apply E.injective
    have h := DFunLike.congr_fun (Btt.rigidity ((E.symm.trans π).trans E)) (E a)
    simpa using h
  let _ : Subsingleton (D ≃o D) := ⟨fun π σ => (fixed π).trans (fixed σ).symm⟩
  let _ : Nonempty (D ≃o D) := ⟨OrderIso.refl D⟩
  exact ⟨fixed, Cardinal.mk_eq_one _⟩

end Btt.Palomar
