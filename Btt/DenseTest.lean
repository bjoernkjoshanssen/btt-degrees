module
public import Btt.Propagation
public import Btt.GenericBound

/-! Passing from dense masks to an actual finite query list. -/
@[expose] public section
namespace Btt

/-- After normalizing prefixes the third oracle is y. No continuity of
the auxiliary answer g z is required. -/
structure DenseTest (R F : Real → Real) where
  valid : Real → Prop
  dense : ∀ x : Real, ∀ m : ℕ, ∃ z, valid z ∧ ∀ i < m, z i = x i
  P : Real → Real
  fin : Finitary P
  g : Real → Real
  C : Real → Real
  circuit : Circuit C
  eqn : ∀ z, valid z → ∀ w y, R w = C (join (join (P (masked w z (F y))) (g z)) y)

namespace DenseTest
variable {R F : Real → Real} (w : DenseTest R F)

theorem specialize (j i : ℕ) :
    ∃ z, ∀ x y, R x j = w.C (join (join (w.P (mask i x (F y))) (w.g z)) y) j := by
  obtain ⟨u,_,hu⟩ := w.circuit.use
  obtain ⟨m,hm⟩ := w.fin.prefixBound (u j)
  obtain ⟨z,hz,hsel⟩ := w.dense (fun a => decide (a = i)) m
  refine ⟨z,?_⟩
  intro x y
  rw [w.eqn z hz x y]
  apply hu j
  apply join_agree _ (fun _ _ => rfl)
  apply join_agree _ (fun _ _ => rfl)
  intro k hk
  apply hm k hk
  intro a ha
  simp only [masked,mask,hsel a ha]
  by_cases e : a = i <;> simp [e]

include w in
theorem lists :
    ∃ (d : ℕ) (q : ℕ → List ℕ), Computable q ∧ (∀ j, (q j).length ≤ d) ∧
      MaskTest R F (fun j a => a ∈ q j) := by
  obtain ⟨d,q,cq,hq⟩ := w.circuit.lastQueries
  refine ⟨d,q,cq,fun j => (hq j).1,?_⟩
  intro j i
  obtain ⟨z,hz⟩ := w.specialize j i
  exact ⟨fun x y => w.C (join (join (w.P x) (w.g z)) y) j,
    fun _ _ _ h => (hq j).2 _ _ _ h,hz⟩

include w in
theorem bound : ∃ c : ℕ → ℕ, Computable c ∧ MaskTest R F (fun j a => a < c j) := by
  obtain ⟨u,cu,hu⟩ := w.circuit.use
  refine ⟨u,cu,?_⟩
  intro j i
  obtain ⟨z,hz⟩ := w.specialize j i
  exact ⟨fun x y => w.C (join (join (w.P x) (w.g z)) y) j,
    fun _ _ _ h => hu j _ _ (join_agree (fun _ _ => rfl) h),hz⟩

end DenseTest

/-- Input left after the category and prefix-normalization steps of the
use argument. The two R and D maps are restrictions of the inverse lift. -/
structure UseWitness (F : Real → Real) where
  R : Real → Real
  D : Real → Real
  l : ℕ
  finiteR : Finitary R
  finiteF : Finitary F
  tail : ∀ x y : Real, (∀ i, l ≤ i → x i = y i) → R x = R y
  represented : ∃ σ : Degree ≃o Degree, Generic (fun x => deg (R x) = σ (deg x))
  shift : ShiftEquation R D l 1
  back : ShiftEquation D R l 0
  test : DenseTest R F

theorem UseWitness.computableUse {F : Real → Real} (w : UseWitness F) :
    ∃ u, Computable u ∧ Use F u := by
  obtain ⟨c,hc,ht⟩ := w.test.bound
  obtain ⟨σ,correct⟩ := w.represented
  exact use_of_tests w.finiteR w.finiteF w.tail (nonconstant_of_generic correct) w.shift w.back hc ht

end Btt
