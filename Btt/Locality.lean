module
public import Btt.Interpolation
public import Btt.Interference

/-! Finite information in the mask variable bounds essential dependence.
Inputs are tail coordinates. We can work on a dense domain stable under
finite changes, since there are only countably many finite bit flips. -/
@[expose] public section

namespace Btt

/-- Agreement off one coordinate, relative to a domain. -/
def Sensitive (D : Real → Prop) (f : Real → Bool) (i : ℕ) : Prop :=
  ∃ x y, D x ∧ D y ∧ (∀ a, a ≠ i → x a = y a) ∧ f x ≠ f y

/-- On a dense domain stable under finite changes, relative continuity
lets us pass from single-bit witnesses to a determining set. -/
theorem relative_reads {D : Real → Prop} {f : Real → Bool}
    (stable : ∀ x y : Real, D x → ∀ i, (∀ a, a ≠ i → x a = y a) → D y)
    (cont : ∀ x, D x → ∃ m : ℕ, ∀ y, D y → (∀ i < m, x i = y i) → f x = f y)
    {x y : Real} (hx : D x) (hy : D y) (agree : ∀ i, Sensitive D f i → x i = y i) :
    f x = f y := by
  let z (m : ℕ) : Real := fun i => if i < m then y i else x i
  have step (m : ℕ) : ∀ a, a ≠ m → z m a = z (m+1) a := by
    intro a ha
    simp only [z]
    split <;> split <;> first | rfl | omega
  have aux (m) : D (z m) ∧ f x = f (z m) := by
    induction m with
    | zero => simpa [z] using hx
    | succ m ih =>
      have hz := stable _ _ ih.1 m (step m)
      refine ⟨hz, ih.2.trans ?_⟩
      by_contra hn
      have eq := agree m ⟨_,_,ih.1,hz,step m,hn⟩
      have he : z m = z (m+1) := by
        funext a
        by_cases h : a = m
        · subst a; simp [z,eq]
        · exact step m a h
      exact hn (congrArg f he)
  obtain ⟨m,hm⟩ := cont y hy
  exact (aux m).2.trans (hm _ (aux m).1 (fun i hi => by simp [z,hi])).symm

/-- Equal transcripts in the mask variable force agreement at every
sensitive coordinate. Only a finite alphabet of transcripts is needed. -/
structure MaskInfo (D : Real → Prop) (f : Real → Bool) (N : ℕ) where
  valid : Real → Prop
  dense : ∀ x : Real, ∀ m : ℕ, ∃ y, valid y ∧ ∀ i < m, y i = x i
  tag : Real → ℕ
  bound : ∀ x, valid x → tag x < N
  distinguish : ∀ x y, valid x → valid y → tag x = tag y →
    ∀ i, Sensitive D f i → x i = y i

/-- Each attainable tag that singles out a sensitive bit names at most
one such bit. Use a valid mask whose first true bit is at i. Then i is
the least sensitive position forced true by its tag. -/
theorem MaskInfo.finite {D f N} (m : MaskInfo D f N) :
    ∃ q : List ℕ, q.length ≤ N ∧ ∀ i, Sensitive D f i → i ∈ q := by
  classical
  let uniqueAt (t i : ℕ) := Sensitive D f i ∧
    ∀ z, m.valid z → m.tag z = t → z i = true
  let first (t i : ℕ) := uniqueAt t i ∧ ∀ j < i, ¬ uniqueAt t j
  let pick (t : ℕ) := if h : ∃ i, first t i then h.choose else 0
  refine ⟨(List.range N).map pick, by simp, ?_⟩
  intro i hi
  obtain ⟨y,hy,he⟩ := m.dense (fun a => decide (a = i)) (i+1)
  have one : first (m.tag y) i := by
    refine ⟨⟨hi,?_⟩,?_⟩
    · intro z hz ht
      rw [m.distinguish z y hz hy ht i hi, he i (by omega)]
      simp
    · intro j hj h
      have h₀ := h.2 y hy rfl
      rw [he j (by omega)] at h₀
      simp [ne_of_lt hj] at h₀
  have ex : ∃ j, first (m.tag y) j := ⟨i,one⟩
  have hs := ex.choose_spec
  have eq : ex.choose = i := by
    rcases lt_trichotomy ex.choose i with h|h|h
    · exact (one.2 _ h hs.1).elim
    · exact h
    · exact (hs.2 _ h one.1).elim
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr (m.bound y hy), by simp [pick,ex,eq]⟩

private theorem list_cutoff (q : List ℕ) : ∃ m : ℕ, ∀ i ∈ q, i < m := by
  induction q with
  | nil => exact ⟨0,by simp⟩
  | cons i q ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨max m (i+1),?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · omega
    · have := hm j h
      omega

/-- Extend the representative one output bit at a time. This step needs
no effective choice of supports. The resulting map is total and meets the
locality hypothesis of interpolate. -/
theorem extend_local {D : Real → Prop} {F : Real → Real} {N : ℕ}
    (dense : ∀ x : Real, ∀ m : ℕ, ∃ y, D y ∧ ∀ i < m, y i = x i)
    (stable : ∀ x y : Real, D x → ∀ i, (∀ a, a ≠ i → x a = y a) → D y)
    (cont : ∀ j x, D x → ∃ m : ℕ, ∀ y, D y → (∀ i < m, x i = y i) → F x j = F y j)
    (info : ∀ j, MaskInfo D (fun x => F x j) N) :
    ∃ G : Real → Real, (∀ x, D x → G x = F x) ∧
      ∀ j, ∃ q : List ℕ, q.length ≤ N ∧ Reads G j (· ∈ q) := by
  choose q small covers using fun j => (info j).finite
  choose m hm using fun j => list_cutoff (q j)
  choose point valid agrees using dense
  let G (x : Real) (j : ℕ) := F (point x (m j)) j
  have he (j : ℕ) (x y : Real) (hx : D x) (hy : D y)
      (h : ∀ i ∈ q j, x i = y i) : F x j = F y j :=
    relative_reads (f := fun z => F z j) stable (cont j) hx hy
      (fun i hi => h i (covers j i hi))
  refine ⟨G,?_,?_⟩
  · intro x hx
    funext j
    exact he j _ _ (valid _ _) hx (fun i hi => agrees x _ i (hm j i hi))
  · intro j
    refine ⟨q j,small j,?_⟩
    intro x y h
    apply he j _ _ (valid _ _) (valid _ _)
    intro i hi
    rw [agrees x _ i (hm j i hi), agrees y _ i (hm j i hi), h i hi]

end Btt
