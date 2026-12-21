module
public import Btt.Wires

/-! Baire category on Cantor space using initial segments. A requirement
is enforceable if every cylinder has a subcylinder on which it holds. -/
@[expose] public section
namespace Btt

def Agree (n : ℕ) (x y : Real) := ∀ i < n, x i = y i

theorem Agree.trans {m n : ℕ} {x y z : Real} (a : Agree n x y) (b : Agree m y z)
    (h : n ≤ m) : Agree n x z :=
  fun i hi => (a i hi).trans (b i (lt_of_lt_of_le hi h))

def Enforce (P : Real → Prop) : Prop :=
  ∀ n x, ∃ m y, n ≤ m ∧ Agree n x y ∧ ∀ z, Agree m y z → P z

theorem Enforce.and {P Q} (hp : Enforce P) (hq : Enforce Q) :
    Enforce (fun z => P z ∧ Q z) := by
  intro n x
  obtain ⟨m,y,h,a,b⟩ := hp n x
  obtain ⟨k,z,i,c,d⟩ := hq m y
  exact ⟨k,z,le_trans h i,a.trans c h,fun r hr => ⟨b r (c.trans hr i),d r hr⟩⟩

theorem Enforce.translate {P} (hp : Enforce P) (v : Real) :
    Enforce (fun x => P (plus x v)) := by
  intro n x
  obtain ⟨m,y,h,a,b⟩ := hp n (plus x v)
  refine ⟨m,plus y v,h,?_,?_⟩
  · intro i hi
    simp [plus,← a i hi]
  · intro z hz
    apply b
    intro i hi
    simp [plus,← hz i hi]

/-- Existence of a point satisfying a sequence of enforceable requirements. -/
theorem fusion {P : ℕ → Real → Prop} (hp : ∀ n, Enforce (P n)) :
    ∃ x, ∀ n, P n x := by
  let State := ℕ × Real
  have next (s : ℕ) (u : State) : ∃ v : State, u.1 < v.1 ∧ Agree u.1 u.2 v.2 ∧
      ∀ z, Agree v.1 v.2 z → P s z := by
    obtain ⟨m,y,h,a,b⟩ := hp s (u.1+1) u.2
    exact ⟨(m,y),h,fun i hi => a i (by omega),b⟩
  choose step spec using next
  let r : ℕ → State := Nat.rec (motive := fun _ => State) (0,fun _ => false) step
  have mono : StrictMono (fun n => (r n).1) :=
    strictMono_nat_of_lt_succ fun n => (spec n (r n)).1
  have coh (n m : ℕ) (h : n ≤ m) : Agree (r n).1 (r n).2 (r m).2 := by
    induction m, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m h ih => exact ih.trans (spec m (r m)).2.1 (mono.monotone h)
  let x : Real := fun i => (r (i+1)).2 i
  have lim (n : ℕ) : Agree (r n).1 (r n).2 x := by
    intro i hi
    rcases le_total n (i+1) with h|h
    · exact coh _ _ h i hi
    · exact (coh _ _ h i (lt_of_lt_of_le (Nat.lt_succ_self i) (mono.id_le _))).symm
  exact ⟨x,fun n => (spec n (r n)).2.2 x (lim (n+1))⟩

def Generic (P : Real → Prop) : Prop :=
  ∃ Q : ℕ → Real → Prop, (∀ i, Enforce (Q i)) ∧ ∀ x, (∀ i, Q i x) → P x

namespace Generic

variable {P Q : Real → Prop}

theorem mono (hp : Generic P) (h : ∀ x, P x → Q x) : Generic Q := by
  obtain ⟨S,a,b⟩ := hp
  exact ⟨S,a,fun x hx => h x (b x hx)⟩

theorem and (hp : Generic P) (hq : Generic Q) : Generic (fun x => P x ∧ Q x) := by
  obtain ⟨S,a,b⟩ := hp
  obtain ⟨T,c,d⟩ := hq
  exact ⟨fun i x => S i x ∧ T i x,fun i => (a i).and (c i),
    fun x hx => ⟨b x fun i => (hx i).1,d x fun i => (hx i).2⟩⟩

theorem translate (hp : Generic P) (v : Real) : Generic (fun x => P (plus x v)) := by
  obtain ⟨S,a,b⟩ := hp
  exact ⟨fun i x => S i (plus x v),fun i => (a i).translate v,fun _ => b _⟩

theorem exists_point (hp : Generic P) : ∃ x, P x := by
  obtain ⟨S,a,b⟩ := hp
  obtain ⟨x,hx⟩ := fusion a
  exact ⟨x,b x hx⟩

end Generic
end Btt
