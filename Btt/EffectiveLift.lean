module
public import Btt.MaskRectangle

/-! First simultaneous uniformization. Refine the two translation rectangles
in turn, then refine their first coordinate with the mask rectangle. -/
@[expose] public section
namespace Btt

def shift (k : ℕ) (x : Real) : Real := fun i => x (i+k)

theorem shift_circuit (k : ℕ) : Circuit (shift k) :=
  .query (Primrec.nat_add.to_comp.comp Computable.id (Computable.const k))

variable {π : Degree ≃o Degree}

theorem shift_rectangle (g : LocalLift π) (k l : ℕ) (a b : Real) :
    ∃ (n : ℕ) (p q : Real) (A : Real → Real), Circuit A ∧ l ≤ n ∧
      Agree l a p ∧ Agree l b q ∧ ∀ x y, Agree n p x → Agree n q y →
        g.F x = A (join (g.F (plus x (shift k y))) (g.F y)) := by
  have op := shear_open (shift_circuit k).finite
  apply refine_pair (F := fun x _ => g.F x)
    (G := fun x y => join (g.F (plus x (shift k y))) (g.F y))
    (g.finitary.comp (side_open false).fin)
    ((g.finitary.comp op.fin).pair (g.finitary.comp (side_open true).fin)) _ l a b
  apply ((op.pull g.correct).and ((side_open true).pull g.correct)).mono
  intro w h
  let x := side false w
  let y := side true w
  have le : deg x ≤ deg (join (plus x (shift k y)) y) := by
    have v := deg_plus (left_le_join (plus x (shift k y)) y)
      (((shift_circuit k).le y).trans (right_le_join _ _))
    rwa [cancel_plus] at v
  apply (g.upper x).trans
  apply (π.monotone le).trans
  apply image_join_le
  · rw [← h.1]; exact left_le_join _ _
  · rw [← h.2]; exact right_le_join _ _

theorem effective_lift (f : LocalLift π) (g : LocalLift π.symm) : Nonempty (Lift π) := by
  obtain ⟨l,a,b,A,ca,_,_,_,ha⟩ :=
    shift_rectangle g 1 0 (fun _ => false) (fun _ => false)
  obtain ⟨k,b',a',B,cb,lk,eb,ea,hb⟩ := shift_rectangle g 0 l b a
  obtain ⟨n,m,p,q,kn,_,ep,_,⟨test⟩⟩ := dense_refinement g f k a' a'
  let R := g.restrict n p
  let D := g.restrict n b'
  let F := f.restrict m q
  have rp (x) := ep.trans (agree_patch n p x) kn
  have dp (y) := (agree_patch n b' y).weaken kn
  have forward : ShiftEquation R.F D.F n 1 := by
    refine ⟨p,b',g.F,A,ca,?_⟩
    intro x y
    exact ha _ _ (ea.trans (rp x) lk) (eb.trans (dp y) lk)
  have back : ShiftEquation D.F R.F n 0 := by
    refine ⟨b',p,g.F,B,cb,?_⟩
    intro y x
    exact hb _ _ (dp y) (rp x)
  have tail : ∀ x y : Real, (∀ i, n ≤ i → x i = y i) → R.F x = R.F y := by
    intro x y e
    change g.F (patch n p x) = g.F (patch n p y)
    congr 1
    funext i
    by_cases h : i < n
    · simp [patch,h]
    · simp [patch,h,e i (by omega)]
  exact ⟨⟨F,⟨R.F,D.F,n,R.finitary,F.finitary,tail,⟨π.symm,R.correct⟩,forward,back,test⟩⟩⟩

end Btt
