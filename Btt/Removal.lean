module
public import Btt.Category
public import Btt.Enumeration

/-! Eliminate a generic parameter. If a reduction worked on no cylinder,
one could force it to fail, simultaneously for the countable circuit family. -/
@[expose] public section
namespace Btt

theorem computable_patch (x : Real) (n : ℕ) :
    Computable (patch n x (fun _ => false)) :=
  (patch_circuit n x).computable_output (Computable.const false)

theorem force_failure {f : Real → Real} (hf : Circuit f) {x z : Real}
    (bad : ¬ deg z ≤ deg x) : Enforce (fun y => f (join x y) ≠ z) := by
  intro n y
  let p := patch n y (fun _ => false)
  have ne : f (join x p) ≠ z := by
    intro h
    apply bad
    rw [← h]
    exact (hf.le _).trans (join_le le_rfl
      ((computable_iff_le_all _).mp (computable_patch y n) _))
  have : ∃ i, f (join x p) i ≠ z i := by
    by_contra h
    exact ne (funext fun i => Classical.byContradiction fun hi => h ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := this
  obtain ⟨u,_,hu⟩ := hf.use
  refine ⟨max n (u i),p,le_max_left _ _,fun j hj => by simp [p,patch,hj],?_⟩
  intro w hw e
  apply hi
  exact (hu i _ _ (join_agree (fun _ _ => rfl)
    (fun j hj => hw j (lt_of_lt_of_le hj (le_max_right _ _))))).trans (congrFun e i)

theorem remove_generic {a : Degree} {x : Real}
    (h : Generic fun y => a ≤ deg (join x y)) : a ≤ deg x := by
  induction a using Quotient.inductionOn with
  | _ z =>
    by_contra bad
    obtain ⟨E,cover⟩ := circuit_enumeration
    have avoid : Generic (fun y => ∀ i, (E i).val (join x y) ≠ z) :=
      ⟨_, fun i => force_failure (E i).property bad,fun _ h => h⟩
    obtain ⟨y,hy,hn⟩ := (h.and avoid).exists_point
    obtain ⟨f,hf,eq⟩ := deg_le.mp hy
    obtain ⟨i,he⟩ := cover ⟨f,hf⟩
    apply hn i
    rw [he]
    exact eq

theorem remove_image (π : Degree ≃o Degree) {a : Degree} {x : Real}
    (h : Generic fun y => a ≤ π (deg (join x y))) : a ≤ π (deg x) := by
  have le : π.symm a ≤ deg x := remove_generic
    (h.mono fun y hy => by simpa using π.symm.monotone hy)
  simpa using π.monotone le

end Btt
