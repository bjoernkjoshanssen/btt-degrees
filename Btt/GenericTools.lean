module
public import Btt.Removal

@[expose] public section
namespace Btt

/-- The standard Cantor-space definition of relative continuity, bit by bit. -/
def Relative (D : Real → Prop) (F : Real → Real) : Prop :=
  ∀ j x, D x → ∃ m : ℕ, ∀ y, D y → Agree m x y → F x j = F y j

theorem Agree.weaken {m n x y} (h : Agree m x y) (le : n ≤ m) : Agree n x y :=
  fun i hi => h i (lt_of_lt_of_le hi le)

theorem Agree.symm {n x y} (h : Agree n x y) : Agree n y x :=
  fun i hi => (h i hi).symm

theorem Agree.patch {n x y} (h : Agree n x y) (l : ℕ) (p : Real) :
    Agree n (Btt.patch l p x) (Btt.patch l p y) := by
  intro i hi
  simp only [Btt.patch,h i hi]

theorem Generic.all_nat {P : ℕ → Real → Prop} (h : ∀ i, Generic (P i)) :
    Generic (fun x => ∀ i, P i x) := by
  unfold Generic at h
  choose Q force good using h
  refine ⟨fun k => Q k.unpair.1 k.unpair.2,fun k => force _ _,?_⟩
  intro x hx i
  apply good i x
  intro j
  simpa using hx (Nat.pair i j)

theorem Generic.patch {P : Real → Prop} (h : Generic P) (l : ℕ) (p : Real) :
    Generic (fun x => P (Btt.patch l p x)) := by
  obtain ⟨Q,force,good⟩ := h
  refine ⟨fun k x => Q k (Btt.patch l p x),?_,fun x => good _⟩
  intro k n x
  obtain ⟨m,y,hm,a,b⟩ := force k (max n l) (Btt.patch l p x)
  refine ⟨m,Btt.patch n x y,by omega,fun i hi => by simp [Btt.patch,hi],?_⟩
  intro z hz
  apply b
  intro i hi
  have e := hz i hi
  by_cases il : i < l
  · have := a i (by omega)
    simpa [Btt.patch,il] using this.symm
  · by_cases inn : i < n
    · have r := a i (by omega)
      simp [Btt.patch,il,inn] at r e ⊢
      exact r.symm.trans e
    · simpa [Btt.patch,il,inn] using e

theorem Generic.dense {P : Real → Prop} (h : Generic P) (x : Real) (m : ℕ) :
    ∃ y, P y ∧ ∀ i < m, y i = x i := by
  obtain ⟨y,hy⟩ := (h.patch m x).exists_point
  exact ⟨_,hy,fun i hi => by simp [Btt.patch,hi]⟩

theorem comp_plus {x y : Real} (hx : Computable x) (hy : Computable y) :
    Computable (plus x y) :=
  (computable_iff_le_all _).mpr fun a =>
    deg_plus ((computable_iff_le_all _).mp hx a) ((computable_iff_le_all _).mp hy a)

def Core (D : Real → Prop) (x : Real) : Prop :=
  ∀ y : Real, Computable y → D (plus x y)

theorem Core.subset {D x} (h : Core D x) : D x := by
  have z : plus x (fun _ => false) = x := by funext i; simp [plus]
  simpa only [z] using h _ (Computable.const false)

theorem Generic.core {D : Real → Prop} (h : Generic D) : Generic (Core D) := by
  obtain ⟨E,cover⟩ := circuit_enumeration
  let zero : Real := fun _ => false
  apply (Generic.all_nat (fun i => h.translate ((E i).val zero))).mono
  intro x hx y cy
  obtain ⟨i,eq⟩ := cover ⟨_,Circuit.const cy⟩
  simpa [eq] using hx i

theorem Core.stable {D x} (h : Core D x) (y : Real) (i : ℕ)
    (off : ∀ a, a ≠ i → x a = y a) : Core D y := by
  let v := plus x y
  have eq : patch (i+1) v (fun _ => false) = v := by
    funext j
    by_cases hj : j < i+1
    · simp [patch,hj]
    · simp [patch,hj,v,plus,off j (by omega)]
  have cv : Computable v := eq ▸ computable_patch v (i+1)
  intro w cw
  have e : plus x (plus v w) = plus y w := by
    funext j
    simp only [plus,v]
    cases x j <;> cases y j <;> cases w j <;> rfl
  rw [← e]
  exact h _ (comp_plus cv cw)

end Btt
