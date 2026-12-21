module
public import Btt.Rectangles

/-! Obtain the mask equation on any prescribed rectangle. The variable in
the first slot is free, so translating it by any finitary function of the
other two slots preserves genericity. -/
@[expose] public section
namespace Btt

theorem Finitary.land {f g : Real → Real} (hf : Finitary f) (hg : Finitary g) :
    Finitary (fun x i => f x i && g x i) := by
  intro j
  obtain ⟨m,hm⟩ := hf j
  obtain ⟨n,hn⟩ := hg j
  refine ⟨max m n,?_⟩
  intro x y e
  dsimp only
  rw [hm x y (fun i h => e i (lt_of_lt_of_le h (le_max_left _ _))),
    hn x y (fun i h => e i (lt_of_lt_of_le h (le_max_right _ _)))]

def LocalLift.restrict {π : Degree ≃o Degree} (f : LocalLift π) (n : ℕ) (p : Real) :
    LocalLift π where
  F x := f.F (patch n p x)
  d := f.d
  locality i := by
    obtain ⟨q,hq,hr⟩ := f.locality i
    refine ⟨q,hq,?_⟩
    intro x y e
    apply hr
    intro j hj
    simp only [patch,e j hj]
  correct := (f.correct.patch n p).mono fun x h => h.trans (congrArg π (patch_degree _ _ _))

theorem agree_side {l : ℕ} {x y : Real} (e : Agree (2*l) x y) (b : Bool) :
    Agree l (side b x) (side b y) := by
  intro i hi
  apply e
  cases b <;> simp [Nat.bit_val] <;> omega

theorem mask_cancel (x z y : Real) : masked (masked x z y) z y = x :=
  cancel_plus x (fun i => z i && y i)

variable {π : Degree ≃o Degree}

theorem mask_red (f : LocalLift π) (g : LocalLift π.symm) (x z y : Real)
    (hm : deg (f.F (masked x z (g.F y))) = π (deg (masked x z (g.F y))))
    (hz : deg (f.F z) = π (deg z)) :
    deg (f.F x) ≤ deg (join (join (f.F (masked x z (g.F y))) (f.F z)) y) := by
  have le := masked_le (masked x z (g.F y)) z (g.F y)
  rw [mask_cancel] at le
  apply (f.upper x).trans
  apply (π.monotone le).trans
  apply image_join_le
  · apply image_join_le
    · rw [← hm]; exact (left_le_join _ _).trans (left_le_join _ _)
    · rw [← hz]; exact (right_le_join _ _).trans (left_le_join _ _)
  · have e : π (deg (g.F y)) ≤ deg y := by simpa using π.monotone (g.upper y)
    exact e.trans (right_le_join _ _)

theorem mask_rectangle (f : LocalLift π) (g : LocalLift π.symm) (l : ℕ) (a b : Real) :
    ∃ (n : ℕ) (p r q : Real) (A : Real → Real), Circuit A ∧ l ≤ n ∧
      Agree l a p ∧ Agree l b q ∧ ∀ x z y, Agree n p x → Agree n r z → Agree n q y →
        f.F x = A (join (join (f.F (masked x z (g.F y))) (f.F z)) y) := by
  let L := side false
  let R := side true
  let M := fun t => masked (L t) (L (R t)) (g.F (R (R t)))
  have om : OpenMap M := shear_open
    ((side_open false).fin.land (g.finitary.comp (side_open true).fin))
  have oz := (side_open false).comp (side_open true)
  have fy := ((side_open true).comp (side_open true)).fin
  have gen := ((om.pull f.correct).and (oz.pull f.correct)).mono
    (fun t h => mask_red f g (L t) (L (R t)) (R (R t)) h.1 h.2)
  obtain ⟨n,t,A,ca,hn,e,h⟩ := refine_uniform
    (f.finitary.comp (side_open false).fin)
    (((f.finitary.comp om.fin).pair (f.finitary.comp oz.fin)).pair fy)
    gen (2*(2*l)) (join a (join b b))
  have ea := agree_side (e.weaken (by omega : 2*l ≤ 2*(2*l))) false
  have eb := agree_side (agree_side e true) true
  refine ⟨n,L t,L (R t),R (R t),A,ca,by omega,by simpa using ea,by simpa using eb,?_⟩
  intro x z y hx hz hy
  have et : Agree n t (join x (join z y)) := by
    simpa [L,R] using AgreementJoin hx (AgreementJoin hz hy)
  simpa only [M,L,R,side_left,side_right] using h _ et

/-- Fix a long enough prefix of y to make the first n bits of g constant.
These bits, including the fixed selector prefix, are absorbed into P. -/
theorem dense_refinement (f : LocalLift π) (g : LocalLift π.symm)
    (l : ℕ) (a b : Real) :
    ∃ (n m : ℕ) (p q : Real), l ≤ n ∧ n ≤ m ∧ Agree l a p ∧ Agree l b q ∧
      Nonempty (DenseTest (fun x => f.F (patch n p x)) (fun y => g.F (patch m q y))) := by
  obtain ⟨n,p,r,q,A,ca,ln,ep,eq,h⟩ := mask_rectangle f g l a b
  obtain ⟨k,hk⟩ := g.finitary.prefixBound n
  let m := max n k
  let t := masked p r (g.F q)
  let P := fun w => f.F (patch n t w)
  let C := fun w => A (join (side false w) (patch m q (side true w)))
  have cc : Circuit C := ca.comp ((Circuit.query (bit_comp false)).interleave
    ((patch_circuit m q).comp (Circuit.query (bit_comp true))))
  refine ⟨n,m,p,q,ln,le_max_left _ _,ep,eq,⟨⟨fun _ => True,
    fun x _ => ⟨x,trivial,fun _ _ => rfl⟩,P,f.finitary.comp (patch_circuit n t).finite,
    fun z => f.F (patch n r z),C,cc,?_⟩⟩⟩
  intro z _ w y
  have ey := agree_patch m q y
  have e : masked (patch n p w) (patch n r z) (g.F (patch m q y)) =
      patch n t (masked w z (g.F (patch m q y))) := by
    funext i
    by_cases hi : i < n
    · have gi := hk i hi q _ (ey.weaken (le_max_right n k))
      simp [masked,patch,hi,t,gi]
    · simp [masked,patch,hi]
  have hh := h _ _ _ (agree_patch n p w) (agree_patch n r z)
    (ey.weaken (le_max_left n k))
  rw [e] at hh
  simpa only [C,P,side_left,side_right] using hh

end Btt
