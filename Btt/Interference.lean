module

public import Btt.Basic

/-! A one-bit mask turns two witnesses of essential dependence into a
collision. This proves the combinatorial implication in Section 3, after
normalizing prefixes and obtaining the tests by category. -/

@[expose] public section

namespace Btt

def Essential (F : Real → Real) (j i : Nat) : Prop :=
  ∃ x y, (∀ a, a ≠ i → x a = y a) ∧ F x j ≠ F y j

theorem Essential.mem {F : Real → Real} {j i : Nat} {S : Nat → Prop}
    (he : Essential F j i) (hr : Reads F j S) : S i := by
  obtain ⟨x, y, h, hne⟩ := he
  by_contra hn
  exact hne (hr x y fun a ha => h a (by rintro rfl; contradiction))

/-- Finite dependence allows us to discard all inessential coordinates. -/
theorem reads_essential {F : Real → Real} {j : Nat} (q : List Nat)
    (h : Reads F j (· ∈ q)) : Reads F j (Essential F j) := by
  intro x y he
  suffices ∀ l : List Nat, ∀ z : Real, (∀ i, Essential F j i → z i = y i) →
      (∀ i, i ∈ q → i ∉ l → z i = y i) → F z j = F y j from
    this q x he (fun _ hi hn => False.elim (hn hi))
  intro l
  induction l with
  | nil => exact fun z _ hz => h z y fun i hi => hz i hi (by simp)
  | cons a l ih =>
    intro z hz hg
    let w : Real := fun i => if i = a then y i else z i
    have same : ∀ i, i ≠ a → z i = w i := fun i hi => by simp [w, hi]
    have step : F z j = F w j := by
      by_contra hn
      have ha := hz a ⟨z,w,same,hn⟩
      have eq : z = w := by
        funext i
        by_cases hi : i = a
        · subst i; simp [w, ha]
        · exact same i hi
      exact hn (congrArg (fun v => F v j) eq)
    rw [step]
    apply ih w
    · intro i hi
      simp [w, hz i hi]
    · intro i hi hn
      by_cases ha : i = a
      · simp [w,ha]
      · exact (same i ha).symm.trans (hg i hi (by simp [ha,hn]))

def mask (i : Nat) (w k : Real) : Real :=
  fun a => if a = i then Bool.xor (w a) (k a) else w a

/-- For a fixed selector i the auxiliary parameters of the uniform test
can be absorbed into E. Only the queries to y matter here. -/
def MaskTest (H K : Real → Real) (T : Nat → Nat → Prop) : Prop :=
  ∀ j i, ∃ E : Real → Real → Bool,
    (∀ u y z, (∀ a, T j a → y a = z a) → E u y = E u z) ∧
    ∀ w y, H w j = E (mask i w (K y)) y

theorem MaskTest.through {H K : Real → Real} {T : Nat → Nat → Prop}
    (test : MaskTest H K T) (j i : Nat) (ho : Essential H j i)
    (a : Nat) (hi : Essential K i a) : T j a := by
  obtain ⟨x,w,hx,hn⟩ := ho
  obtain ⟨y,z,hy,hk⟩ := hi
  have hxw : x i ≠ w i := by
    intro he
    apply hn
    have eq : x = w := funext fun b => if h : b = i then h.symm ▸ he else hx b h
    rw [eq]
  have collision : mask i x (K y) = mask i w (K z) := by
    funext b
    by_cases hb : b = i
    · subst b
      simp only [mask, ite_true]
      revert hxw hk
      cases x i <;> cases w i <;> cases K y i <;> cases K z i <;> decide
    · simp [mask,hb,hx b hb]
  obtain ⟨E,hE,eq⟩ := test j i
  by_contra ha
  apply hn
  rw [eq x y,eq w z,collision]
  exact hE _ _ _ fun b hb => hy b (by rintro rfl; contradiction)

/-- Turn uniform masks and spacing bounds into the schedule used by decode.
The two use lists are allowed to be arbitrarily long. -/
def Schedule.ofMaskTest {H K : Real → Real} {T : Nat → Nat → Prop}
    (test : MaskTest H K T) (n block : Nat → Nat)
    (q r : Nat → List Nat)
    (hq : ∀ j, Reads H j (· ∈ q j)) (hr : ∀ i, Reads K i (· ∈ r i))
    (avoid : ∀ s t, t < s → ¬ T (n s) (n t))
    (outer : ∀ s i, i ∈ q (n s) → block i ≤ s)
    (inner : ∀ i t, n t ∈ r i → t ≤ block i) : Schedule H K where
  n := n
  block := block
  outer := Essential H
  inner := Essential K
  interference := T
  outer_reads j := reads_essential _ (hq j)
  inner_reads i := reads_essential _ (hr i)
  through := test.through
  avoids := avoid
  outer_bound s i h := outer s i (h.mem (hq _))
  inner_bound i t h := inner i t (h.mem (hr _))

end Btt
