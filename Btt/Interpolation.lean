module
public import Btt.Basic

/-! Boolean interpolation without polynomial machinery. Each multiplication
by a coordinate raises the finite-difference degree by at most one. -/

@[expose] public section
namespace Btt

def plus (x y : Real) : Real := fun i => Bool.xor (x i) (y i)

theorem plus_swap (x y z : Real) : plus (plus x y) z = plus (plus x z) y := by
  funext i
  unfold plus
  cases x i <;> cases y i <;> cases z i <;> rfl

def delta (h : Real) (f : Real → Bool) : Real → Bool :=
  fun x => Bool.xor (f x) (f (plus x h))

def diffs : List Real → (Real → Bool) → Real → Bool
  | [], f => f
  | h :: hs, f => diffs hs (delta h f)

def Vanishes (d : ℕ) (f : Real → Bool) : Prop :=
  ∀ hs : List Real, d < hs.length → ∀ x, diffs hs f x = false

theorem diffs_zero (hs : List Real) : diffs hs (fun _ => false) = fun _ => false := by
  induction hs with
  | nil => rfl
  | cons h hs ih => exact ih

theorem Vanishes.const (d : ℕ) (b : Bool) : Vanishes d (fun _ => b) := by
  rintro (_|⟨h,hs⟩) hh x
  · simp at hh
  · cases b <;> exact congrFun (diffs_zero hs) x

theorem diffs_xor (hs : List Real) (f g : Real → Bool) (x : Real) :
    diffs hs (fun y => Bool.xor (f y) (g y)) x =
    Bool.xor (diffs hs f x) (diffs hs g x) := by
  induction hs generalizing f g with
  | nil => rfl
  | cons h hs ih =>
    have e : delta h (fun y => Bool.xor (f y) (g y)) =
        fun y => Bool.xor (delta h f y) (delta h g y) := by
      funext y
      simp only [delta]
      cases f y <;> cases g y <;> cases f (plus y h) <;> cases g (plus y h) <;> rfl
    simp only [diffs,e,ih]

variable {d : ℕ} {f g : Real → Bool}

theorem Vanishes.add (hf : Vanishes d f) (hg : Vanishes d g) :
    Vanishes d (fun x => Bool.xor (f x) (g x)) := by
  intro hs hh x
  rw [diffs_xor, hf hs hh, hg hs hh]
  rfl

theorem diffs_translate (hs : List Real) (f : Real → Bool) (x z : Real) :
    diffs hs (fun y => f (plus y z)) x = diffs hs f (plus x z) := by
  induction hs generalizing f with
  | nil => rfl
  | cons h hs ih =>
    have e : delta h (fun y => f (plus y z)) = fun y => delta h f (plus y z) := by
      funext y
      simp only [delta]
      rw [plus_swap y h z]
    simp only [diffs,e,ih]

theorem Vanishes.mul_bit (hf : Vanishes d f) (i : ℕ) :
    Vanishes (d+1) (fun x => x i && f x) := by
  induction d generalizing f with
  | zero =>
    rintro (_|⟨h,hs⟩) hh x
    · simp at hh
    · have e : delta h (fun y => y i && f y) = fun y => h i && f y := by
        funext y
        have eq : f y = f (plus y h) := by
          have := hf [h] (by simp) y
          simp [diffs,delta] at this
          exact this
        simp only [delta,← eq,plus]
        cases y i <;> cases h i <;> cases f y <;> rfl
      rw [diffs,e]
      cases hi : h i
      · simpa using congrFun (diffs_zero hs) x
      · simpa using hf hs (by simpa using hh) x
  | succ d ih =>
    rintro (_|⟨h,hs⟩) hh x
    · simp at hh
    · have e : delta h (fun y => y i && f y) =
          fun y => Bool.xor (y i && delta h f y) (h i && f (plus y h)) := by
        funext y
        simp only [delta,plus]
        cases y i <;> cases h i <;> cases f y <;>
          cases f (plus y h) <;> rfl
      have hd : Vanishes d (delta h f) :=
        fun l hl y => hf (h :: l) (by simpa using hl) y
      have ht : Vanishes (d+1) (fun y => h i && f (plus y h)) := by
        cases h i
        · simpa using Vanishes.const (d+1) false
        · simp only [Bool.true_and]
          intro l hl y
          rw [diffs_translate, hf l hl]
      rw [diffs,e]
      exact ((ih hd).add ht) hs (by simpa using hh) x

/-- Boolean expansion in one coordinate at a time. Repeated query positions
are harmless and no effectiveness is needed. -/
theorem vanishes_of_reads (q : List ℕ)
    (h : ∀ x y : Real, (∀ i ∈ q, x i = y i) → f x = f y) :
    Vanishes q.length f := by
  induction q generalizing f with
  | nil =>
    have he : f = fun _ => f (fun _ => false) :=
      funext fun x => h _ _ (by simp)
    rw [he]
    exact .const _ _
  | cons i q ih =>
    let setBit (b : Bool) (x : Real) : Real := fun j => if j = i then b else x j
    let g (b : Bool) (x : Real) := f (setBit b x)
    have low (b) : Vanishes q.length (g b) := by
      apply ih
      intro x y he
      apply h
      intro j hj
      by_cases e : j = i
      · simp [setBit,e]
      · simp [setBit,e,he j (by simpa [e] using hj)]
    have expand : f = fun x => Bool.xor (g false x) (x i && Bool.xor (g false x) (g true x)) := by
      funext x
      have hself : f x = g (x i) x := by
        apply h
        intro j _
        by_cases e : j = i <;> simp [setBit,e]
      rw [hself]
      cases x i <;> simp
    rw [expand]
    have l : Vanishes (q.length+1) (g false) :=
      fun hs hh => low false hs (by omega)
    exact l.add (((low false).add (low true)).mul_bit i)

theorem deg_plus {x y : Real} {a : Degree} (hx : deg x ≤ a) (hy : deg y ≤ a) :
    deg (plus x y) ≤ a := by
  induction a using Quotient.inductionOn with
  | _ z =>
    obtain ⟨f,hf,rfl⟩ := deg_le.mp hx
    obtain ⟨g,hg,rfl⟩ := deg_le.mp hy
    apply deg_le.mpr
    refine ⟨_, .mux hf (.mux hg (.const (Computable.const false))
      (.const (Computable.const true))) hg, ?_⟩
    funext i
    simp only [plus]
    cases f z i <;> cases g z i <;> rfl

/-- Apply P at every vertex except the base, with vertices indexed by
subsets of the list of directions (even when some vertices coincide). -/
def OffBase : List Real → (Real → Prop) → Real → Prop
  | [], _, _ => True
  | h :: hs, P, x => P (plus x h) ∧ OffBase hs (fun y => P y ∧ P (plus y h)) x

theorem OffBase.imp {hs : List Real} {P Q : Real → Prop} {x : Real}
    (h : OffBase hs P x) (e : ∀ y, P y → Q y) : OffBase hs Q x := by
  induction hs generalizing P Q with
  | nil => trivial
  | cons z zs ih =>
    rw [OffBase] at h ⊢
    exact ⟨e _ h.1, ih h.2 (fun _ hy => ⟨e _ hy.1, e _ hy.2⟩)⟩

theorem recover_base (hs : List Real) (F : Real → Real) (x : Real) (a : Degree)
    (good : OffBase hs (fun y => deg (F y) ≤ a) x)
    (top : deg (fun i => diffs hs (fun y => F y i) x) ≤ a) : deg (F x) ≤ a := by
  induction hs generalizing F with
  | nil => exact top
  | cons h hs ih =>
    rw [OffBase] at good
    have dl := ih (fun y => plus (F y) (F (plus y h)))
      (good.2.imp (fun _ hy => deg_plus hy.1 hy.2)) top
    have eq : plus (plus (F x) (F (plus x h))) (F (plus x h)) = F x := by
      funext i
      simp [plus]
    exact eq ▸ (show deg (plus (plus (F x) (F (plus x h))) (F (plus x h))) ≤ a from
      deg_plus dl good.1)

/-- Interpolation in degree form. All non-base values may use the same
arbitrary upper degree, including the degree of a finite join of parameters. -/
theorem interpolate {F : Real → Real} {d : ℕ}
    (locality : ∀ i, ∃ q : List ℕ, q.length ≤ d ∧ Reads F i (· ∈ q))
    {hs : List Real} (size : d < hs.length) {x : Real} {a : Degree}
    (good : OffBase hs (fun y => deg (F y) ≤ a) x) : deg (F x) ≤ a := by
  apply recover_base hs F x a good
  have zero : (fun i => diffs hs (fun y => F y i) x) = (fun _ => false) := by
    funext i
    obtain ⟨q,hq,hr⟩ := locality i
    exact vanishes_of_reads (f := fun y => F y i) q hr hs (lt_of_le_of_lt hq size) x
  rw [zero]
  induction a using Quotient.inductionOn with
  | _ z => exact deg_le.mpr ⟨_, .const (Computable.const false), rfl⟩

end Btt
