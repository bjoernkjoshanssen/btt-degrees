module
public import Btt.LocalLift
public import Btt.Recovery

/-! Uniformization on arbitrarily small subrectangles for finitary maps.
All parameters below are absolute bit positions. -/
@[expose] public section
namespace Btt

theorem agree_self (n : ℕ) (x : Real) : Agree n x x := fun _ _ => rfl

theorem agree_patch (n : ℕ) (p x : Real) : Agree n p (patch n p x) :=
  fun i hi => by simp [patch,hi]

theorem Agree.fixed {n p x} (e : Agree n p x) : Btt.patch n p x = x := by
  funext i
  by_cases h : i < n
  · simp [Btt.patch,h,e i h]
  · simp [Btt.patch,h]

theorem Finitary.relative {f : Real → Real} (h : Finitary f) (P : Real → Prop) :
    Relative P f := by
  intro j x _
  obtain ⟨m,hm⟩ := h j
  exact ⟨m,fun y _ => hm x y⟩

theorem Finitary.pair {f g : Real → Real} (hf : Finitary f) (hg : Finitary g) :
    Finitary (fun x => join (f x) (g x)) := by
  intro j
  obtain ⟨m,hm⟩ := hf j.div2
  obtain ⟨n,hn⟩ := hg j.div2
  refine ⟨max m n,?_⟩
  intro x y e
  simp only [join,hm x y (fun i h => e i (lt_of_lt_of_le h (le_max_left _ _))),
    hn x y (fun i h => e i (lt_of_lt_of_le h (le_max_right _ _)))]

theorem Finitary.xor {f g : Real → Real} (hf : Finitary f) (hg : Finitary g) :
    Finitary (fun x => plus (f x) (g x)) := by
  intro j
  obtain ⟨m,hm⟩ := hf j
  obtain ⟨n,hn⟩ := hg j
  refine ⟨max m n,?_⟩
  intro x y e
  simp only [plus,hm x y (fun i h => e i (lt_of_lt_of_le h (le_max_left _ _))),
    hn x y (fun i h => e i (lt_of_lt_of_le h (le_max_right _ _)))]

theorem Circuit.finite {f : Real → Real} (hf : Circuit f) : Finitary f := by
  obtain ⟨_,_,u⟩ := hf.use
  exact u.finitary

theorem cancel_plus (x y : Real) : plus (plus x y) y = x := by
  funext i
  simp [plus]

/-- The second input is held fixed while lifting a change in the output. -/
theorem shear_open {f : Real → Real} (hf : Finitary f) :
    OpenMap (fun x => plus (side false x) (f (side true x))) := by
  refine ⟨(side_open false).fin.xor (hf.comp (side_open true).fin),?_⟩
  intro n x z e
  let w := plus z (f (side true x))
  have hw : Agree n (side false x) w := by
    intro i hi
    have eq := e i hi
    unfold plus at eq
    simp [w,plus,← eq]
  refine ⟨join w (side true x),?_,?_⟩
  · simpa using AgreementJoin hw (agree_self n (side true x))
  · simp [w,cancel_plus]

theorem uniform_total {F G : Real → Real} (hf : Finitary F) (hg : Finitary G)
    (le : Generic fun x => deg (F x) ≤ deg (G x)) :
    ∃ (n : ℕ) (p : Real) (A : Real → Real), Circuit A ∧
      ∀ x, Agree n p x → F x = A (G x) := by
  obtain ⟨n,p,A,ca,h⟩ := uniform le (hf.relative _) (hg.relative _) (fun _ hx => hx)
  refine ⟨n,p,A,ca,?_⟩
  intro x hx
  funext i
  obtain ⟨m,hm⟩ := hf i
  obtain ⟨k,hk⟩ := (ca.finite.comp hg) i
  obtain ⟨y,hy,e⟩ := le.dense x (max n (max m k))
  have a : Agree (max n (max m k)) x y := fun j hj => (e j hj).symm
  exact (hm _ _ (a.weaken (by omega))).trans ((congrFun (h y hy
    (hx.trans a (by omega))) i).trans (hk x y (a.weaken (by omega))).symm)

/-- Refine a prescribed cylinder. The equality extends to all its points. -/
theorem refine_uniform {F G : Real → Real} (hf : Finitary F) (hg : Finitary G)
    (le : Generic fun x => deg (F x) ≤ deg (G x)) (l : ℕ) (t : Real) :
    ∃ (n : ℕ) (p : Real) (A : Real → Real), Circuit A ∧ l ≤ n ∧ Agree l t p ∧
      ∀ x, Agree n p x → F x = A (G x) := by
  obtain ⟨m,p,A,ca,h⟩ := uniform_total (hf.comp (patch_circuit l t).finite)
    (hg.comp (patch_circuit l t).finite) (le.patch l t)
  refine ⟨max l m,patch l t p,A,ca,le_max_left _ _,agree_patch _ _ _,?_⟩
  intro x hx
  have ht := (agree_patch l t p).trans hx (le_max_left _ _)
  have eq : patch l t (patch l p x) = x := by
    funext i
    by_cases hi : i < l
    · simp [patch,hi,ht i hi]
    · simp [patch,hi]
  have v := h (patch l p x) (fun i hi => by
    by_cases il : i < l
    · simp [patch,il]
    · simpa [patch,il] using hx i (by omega))
  rwa [eq] at v

theorem refine_pair {F G : Real → Real → Real}
    (hf : Finitary fun x => F (side false x) (side true x))
    (hg : Finitary fun x => G (side false x) (side true x))
    (le : Generic fun x => deg (F (side false x) (side true x)) ≤
      deg (G (side false x) (side true x))) (l : ℕ) (a b : Real) :
    ∃ (n : ℕ) (p q : Real) (A : Real → Real), Circuit A ∧ l ≤ n ∧
      Agree l a p ∧ Agree l b q ∧ ∀ x y, Agree n p x → Agree n q y → F x y = A (G x y) := by
  obtain ⟨n,t,A,ca,hn,ht,h⟩ := refine_uniform hf hg le (2*l) (join a b)
  have e (s : Bool) : Agree l (side s (join a b)) (side s t) := by
    intro i hi
    apply ht
    cases s <;> simp [Nat.bit_val] <;> omega
  refine ⟨n,side false t,side true t,A,ca,by omega,by simpa using e false,
    by simpa using e true,?_⟩
  intro x y hx hy
  have k : Agree n t (join x y) := by simpa using AgreementJoin hx hy
  simpa only [side_left,side_right] using h _ k

end Btt
