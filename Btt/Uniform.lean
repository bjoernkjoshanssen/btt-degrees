module
public import Btt.GenericTools

/-! Uniformizing a reduction on a generic domain of relative continuity. -/
@[expose] public section
namespace Btt

theorem Relative.prefix {D F} (h : Relative D F) {x} (hx : D x) (l : ℕ) :
    ∃ m, ∀ y, D y → Agree m x y → Agree l (F x) (F y) := by
  choose v hv using fun j => h j x hx
  exact ⟨envelope v l,fun y hy e i hi => hv i _ hy (e.weaken (envelope_bound hi))⟩

theorem Relative.pair {D F G} (h : Relative D F) (g : Relative D G) :
    Relative D (fun x => join (F x) (G x)) := by
  intro j x hx
  obtain ⟨m,hm⟩ := h j.div2 x hx
  obtain ⟨n,hn⟩ := g j.div2 x hx
  refine ⟨max m n,?_⟩
  intro y hy e
  simp only [join,hm _ hy (e.weaken (le_max_left _ _)),hn _ hy (e.weaken (le_max_right _ _))]

/-- A map that is finitary and can lift arbitrary changes outside the first
n positions while keeping the first n input positions unchanged. -/
structure OpenMap (A : Real → Real) : Prop where
  fin : Finitary A
  lift : ∀ n x z, Agree n (A x) z → ∃ y, Agree n x y ∧ A y = z

theorem OpenMap.pull {A} (a : OpenMap A) {P} (h : Generic P) :
    Generic (fun x => P (A x)) := by
  obtain ⟨Q,hq,good⟩ := h
  refine ⟨fun i x => Q i (A x),?_,fun _ => good _⟩
  intro i n x
  obtain ⟨m,z,_,e,b⟩ := hq i n (A x)
  obtain ⟨y,hy,ey⟩ := a.lift n x z (e.weaken le_rfl)
  obtain ⟨l,hl⟩ := a.fin.prefixBound m
  refine ⟨max n l,y,le_max_left _ _,hy,?_⟩
  intro w hw
  apply b
  rw [← ey]
  exact fun j hj => hl j hj _ _ (hw.weaken (le_max_right _ _))

theorem Relative.pre {D F A} (h : Relative D F) (a : Finitary A)
    {E : Real → Prop} (sub : ∀ x, E x → D (A x)) :
    Relative E (fun x => F (A x)) := by
  intro j x hx
  obtain ⟨m,hm⟩ := h j _ (sub x hx)
  obtain ⟨l,hl⟩ := a.prefixBound m
  exact ⟨l,fun y hy e => hm _ (sub y hy) fun i hi => hl i hi _ _ e⟩

/-- The equality holds everywhere on the relative domain in a cylinder. -/
theorem uniform {D : Real → Prop} {F G : Real → Real} (gen : Generic D)
    (f : Relative D F) (g : Relative D G) (le : ∀ x, D x → deg (F x) ≤ deg (G x)) :
    ∃ (n : ℕ) (x : Real) (A : Real → Real), Circuit A ∧
      ∀ y, D y → Agree n x y → F y = A (G y) := by
  obtain ⟨E,cover⟩ := circuit_enumeration
  by_contra bad
  have avoid (i : ℕ) : Enforce (fun y => D y → F y ≠ (E i).val (G y)) := by
    intro n x
    have : ∃ y, D y ∧ Agree n x y ∧ F y ≠ (E i).val (G y) := by
      by_contra hn
      exact bad ⟨n,x,_,(E i).property,fun y hy e =>
        Classical.byContradiction fun ne => hn ⟨y,hy,e,ne⟩⟩
    obtain ⟨y,hy,e,ne⟩ := this
    have : ∃ j, F y j ≠ (E i).val (G y) j := by
      by_contra hn
      exact ne (funext fun j => Classical.byContradiction fun hj => hn ⟨j,hj⟩)
    obtain ⟨j,hj⟩ := this
    obtain ⟨m,hm⟩ := f j y hy
    obtain ⟨u,_,hu⟩ := (E i).property.use
    obtain ⟨k,hk⟩ := g.prefix hy (u j)
    refine ⟨max n (max m k),y,by omega,e,?_⟩
    intro z hz dz eq
    apply hj
    exact (hm z dz (hz.weaken (by omega))).trans ((congrFun eq j).trans
      (hu j _ _ (hk z dz (hz.weaken (by omega)))).symm)
  have all : Generic (fun y => ∀ i, D y → F y ≠ (E i).val (G y)) :=
    ⟨_,avoid,fun _ h => h⟩
  obtain ⟨x,dx,hx⟩ := (gen.and all).exists_point
  obtain ⟨A,ha,eq⟩ := deg_le.mp (le x dx)
  obtain ⟨i,ei⟩ := cover ⟨A,ha⟩
  apply hx i dx
  rw [ei]
  exact eq.symm

end Btt
