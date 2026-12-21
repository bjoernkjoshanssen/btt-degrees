module
public import Btt.Removal
public import Btt.Locality

/-! Remove the generic exceptions one Boolean difference at a time.
The induction carries a fixed real parameter, to which the next
direction is adjoined before applying the induction hypothesis. -/

@[expose] public section
namespace Btt

theorem plus_comm (x y : Real) : plus x y = plus y x := by
  funext i
  simp [plus,Bool.xor_comm]

private theorem base_step (π : Degree ≃o Degree) (F : Real → Real) (p x : Real)
    (gen : Generic fun y => deg (F y) ≤ π (deg (join y p)))
    (diff : ∀ h, deg (plus (F x) (F (plus x h))) ≤ π (deg (join (join x p) h))) :
    deg (F x) ≤ π (deg (join x p)) := by
  apply remove_image π
  apply (gen.translate x).mono
  intro h hh
  have ex : deg x ≤ deg (join (join x p) h) :=
    (left_le_join _ _).trans (left_le_join _ _)
  have ep : deg p ≤ deg (join (join x p) h) :=
    (right_le_join _ _).trans (left_le_join _ _)
  have bound : deg (F (plus x h)) ≤ π (deg (join (join x p) h)) := by
    rw [plus_comm x h]
    exact hh.trans (π.monotone (join_le (deg_plus (right_le_join _ _) ex) ep))
  have e : plus (plus (F x) (F (plus x h))) (F (plus x h)) = F x := by
    funext i
    simp [plus]
  exact e ▸ (show deg (plus (plus (F x) (F (plus x h))) (F (plus x h))) ≤
    π (deg (join (join x p) h)) from deg_plus (diff h) bound)

theorem lift_differences (π : Degree ≃o Degree) (F : Real → Real) (p : Real) (d : ℕ)
    (van : ∀ i, Vanishes d (fun x => F x i))
    (gen : Generic fun y => deg (F y) ≤ π (deg (join y p))) :
    ∀ x, deg (F x) ≤ π (deg (join x p)) := by
  induction d generalizing F p with
  | zero =>
    intro x
    apply base_step π F p x gen
    intro h
    have e : plus (F x) (F (plus x h)) = fun _ => false := by
      funext i
      exact van i [h] (by simp) x
    rw [e]
    exact (computable_iff_le_all _).mp (Computable.const false) _
  | succ d ih =>
    intro x
    apply base_step π F p x gen
    intro h
    let G := fun y => plus (F y) (F (plus y h))
    have vg : ∀ i, Vanishes d (fun y => G y i) := by
      intro i l hl y
      exact van i (h :: l) (by simpa using hl) y
    have gg : Generic fun y => deg (G y) ≤ π (deg (join y (join p h))) := by
      apply (gen.and (gen.translate h)).mono
      intro y hy
      have ey := left_le_join y (join p h)
      have ep := (left_le_join p h).trans (right_le_join y _)
      have eh := (right_le_join p h).trans (right_le_join y _)
      exact deg_plus (hy.1.trans (π.monotone (join_le ey ep)))
        (hy.2.trans (π.monotone (join_le (deg_plus ey eh) ep)))
    exact (ih G (join p h) vg gg x).trans (π.monotone (join_le
      ((left_le_join x p).trans (left_le_join _ _))
      (join_le ((right_le_join x p).trans (left_le_join _ _)) (right_le_join _ _))))

/-- The degree inequality holds at every input of a normalized local lift,
including points outside the original dense domain. -/
theorem generic_to_global (π : Degree ≃o Degree) {F : Real → Real} {d : ℕ}
    (locality : ∀ i, ∃ q : List ℕ, q.length ≤ d ∧ Reads F i (· ∈ q))
    (gen : Generic fun y => deg (F y) ≤ π (deg y)) :
    ∀ x, deg (F x) ≤ π (deg x) := by
  let p : Real := fun _ => false
  have van (i) : Vanishes d (fun x => F x i) := by
    obtain ⟨q,hq,hr⟩ := locality i
    intro l hl
    exact vanishes_of_reads (f := fun x => F x i) q hr l (lt_of_le_of_lt hq hl)
  have gp : Generic fun y => deg (F y) ≤ π (deg (join y p)) :=
    gen.mono fun y hy => hy.trans (π.monotone (left_le_join y p))
  intro x
  have hp : Computable p := Computable.const false
  exact (lift_differences π F p d van gp x).trans
    (π.monotone (join_le le_rfl ((computable_iff_le_all p).mp hp _)))


/-- A generic input is outside every fixed principal ideal. -/
theorem generic_escape (a : Degree) : Generic fun x => ¬ deg x ≤ a := by
  induction a using Quotient.inductionOn with
  | _ y =>
    obtain ⟨E,cover⟩ := circuit_enumeration
    refine ⟨fun i x => (E i).val y ≠ x,?_,?_⟩
    · intro i n x
      let v : Real := fun j => if j = n then !((E i).val y n) else x j
      refine ⟨n+1,v,by omega,fun j hj => by simp [v,ne_of_lt hj],?_⟩
      intro z hz e
      have h := hz n (Nat.lt_succ_self n)
      rw [← e] at h
      simp [v] at h
    · intro x hx le
      obtain ⟨f,hf,eq⟩ := deg_le.mp le
      obtain ⟨i,hi⟩ := cover ⟨f,hf⟩
      exact hx i (by rw [hi]; exact eq)

theorem nonconstant_of_generic {F : Real → Real} {π : Degree ≃o Degree}
    (h : Generic fun x => deg (F x) = π (deg x)) : ∃ x y, F x ≠ F y := by
  let z : Real := fun _ => false
  obtain ⟨x,hx,hn⟩ := (h.and (generic_escape (π.symm (deg (F z))))).exists_point
  refine ⟨x,z,fun e => hn ?_⟩
  rw [← e,hx]
  simp

/-- The finite-dependence and generic-correctness properties of a lift.
The all-input inequality is a consequence, not a field. -/
structure LocalLift (π : Degree ≃o Degree) where
  F : Real → Real
  d : ℕ
  locality : ∀ i, ∃ q : List ℕ, q.length ≤ d ∧ Reads F i (· ∈ q)
  correct : Generic fun x => deg (F x) = π (deg x)

theorem LocalLift.upper {π : Degree ≃o Degree} (f : LocalLift π) :
    ∀ x, deg (f.F x) ≤ π (deg x) :=
  generic_to_global π f.locality (f.correct.mono fun _ e => le_of_eq e)

theorem LocalLift.finitary {π : Degree ≃o Degree} (f : LocalLift π) :
    Finitary f.F := by
  intro i
  obtain ⟨q,_,h⟩ := f.locality i
  obtain ⟨m,hm⟩ := list_cutoff q
  exact ⟨m,fun x y e => h x y fun j hj => e j (hm j hj)⟩

end Btt
