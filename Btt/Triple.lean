module
public import Btt.Uniform

/-! Three independent Cantor-space variables represented by one real. -/
@[expose] public section
namespace Btt

def side (b : Bool) (x : Real) : Real := fun i => x (Nat.bit b i)

@[simp] theorem side_left (x y : Real) : side false (join x y) = x := by
  funext i; simp [side,join]

@[simp] theorem side_right (x y : Real) : side true (join x y) = y := by
  funext i; simp [side,join]

@[simp] theorem rejoin (x : Real) : join (side false x) (side true x) = x := by
  funext i
  have e := Nat.bit_bodd_div2 i
  unfold join side
  cases h : i.bodd <;> rw [h] at e <;> simp [e]

theorem AgreementJoin {n x y x' y'} (a : Agree n x x') (b : Agree n y y') :
    Agree n (join x y) (join x' y') := join_agree a b

theorem side_open (b : Bool) : OpenMap (side b) := by
  constructor
  · exact fun i => ⟨Nat.bit b i+1,fun x y h => h _ (Nat.lt_succ_self _)⟩
  · intro n x z e
    cases b
    · refine ⟨join z (side true x),?_,side_left _ _⟩
      simpa using AgreementJoin e (show Agree n (side true x) (side true x) from fun _ _ => rfl)
    · refine ⟨join (side false x) z,?_,side_right _ _⟩
      simpa using AgreementJoin (show Agree n (side false x) (side false x) from fun _ _ => rfl) e

theorem Finitary.comp {A B : Real → Real} (ha : Finitary A) (hb : Finitary B) :
    Finitary (fun x => A (B x)) := by
  intro i
  obtain ⟨m,hm⟩ := ha i
  obtain ⟨k,hk⟩ := hb.prefixBound m
  exact ⟨k,fun x y h => hm _ _ fun j hj => hk j hj _ _ h⟩

theorem OpenMap.comp {A B : Real → Real} (ha : OpenMap A) (hb : OpenMap B) :
    OpenMap (fun x => A (B x)) := by
  refine ⟨ha.fin.comp hb.fin,?_⟩
  intro n x z e
  obtain ⟨u,hu,eu⟩ := ha.lift _ _ _ e
  obtain ⟨y,hy,ey⟩ := hb.lift _ _ _ hu
  exact ⟨y,hy,by rw [ey,eu]⟩

def one (x : Real) := side false (side false x)
def two (x : Real) := side true (side false x)
def three (x : Real) := side true x
def mix (x : Real) := masked (one x) (two x) (three x)

theorem one_open : OpenMap one := (side_open false).comp (side_open false)
theorem two_open : OpenMap two := (side_open true).comp (side_open false)
theorem three_open : OpenMap three := side_open true

theorem mix_open : OpenMap mix := by
  constructor
  · intro i
    obtain ⟨u,hu⟩ := one_open.fin i
    obtain ⟨v,hv⟩ := two_open.fin i
    obtain ⟨w,hw⟩ := three_open.fin i
    refine ⟨max u (max v w),?_⟩
    intro x y h
    simp only [mix,masked,hu x y (fun j hj => h j (by omega)),
      hv x y (fun j hj => h j (by omega)),hw x y (fun j hj => h j (by omega))]
  · intro n x z e
    let a := masked z (two x) (three x)
    have ea : Agree n (one x) a := by
      intro i hi
      have he := e i hi
      simp [a,masked,← he,mix]
    refine ⟨join (join a (two x)) (three x),?_,?_⟩
    · have h := AgreementJoin (AgreementJoin ea (show Agree n (two x) (two x) from
        fun _ _ => rfl)) (show Agree n (three x) (three x) from fun _ _ => rfl)
      simpa [one,two,three] using h
    · simp only [mix,one,two,three,side_left,side_right]
      funext i
      simp [a,masked,two,three]

theorem masked_le (a b c : Real) : deg (masked a b c) ≤ deg (join (join a b) c) := by
  have hab := left_le_join (join a b) c
  have hb := (left_le_join b c)
  have land : deg (fun i => b i && c i) ≤ deg (join b c) := by
    obtain ⟨f,hf,ef⟩ := deg_le.mp hb
    obtain ⟨g,hg,eg⟩ := deg_le.mp (right_le_join b c)
    refine deg_le.mpr ⟨_,.mux hf hg (.const (Computable.const false)),?_⟩
    funext i
    simp [ef,eg]
  exact deg_plus ((left_le_join _ _).trans hab)
    (land.trans (join_le ((right_le_join _ _).trans hab) (right_le_join _ _)))

end Btt
