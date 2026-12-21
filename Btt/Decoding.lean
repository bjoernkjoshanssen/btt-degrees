module

public import Std

/-! The block argument of Section 3. All indices are absolute, including the
fixed prefix. The sets in the proof are predicates, so the supports need
not be effectively enumerable. -/

@[expose] public section

namespace Btt

abbrev Real := Nat → Bool

/-- The coordinates in S suffice to determine a bit of a map. -/
def Reads (F : Real → Real) (i : Nat) (S : Nat → Prop) : Prop :=
  ∀ x y, (∀ j, S j → x j = y j) → F x i = F y i

/-- Arithmetic and support hypotheses for the final decoding step. Functions
on cylinders can be made total by overwriting the fixed initial segment. -/
structure Schedule (H K : Real → Real) where
  n : Nat → Nat
  block : Nat → Nat
  outer : Nat → Nat → Prop
  inner : Nat → Nat → Prop
  interference : Nat → Nat → Prop
  outer_reads : ∀ j, Reads H j (outer j)
  inner_reads : ∀ i, Reads K i (inner i)
  through : ∀ j i, outer j i → ∀ a, inner i a → interference j a
  avoids : ∀ s t, t < s → ¬ interference (n s) (n t)
  outer_bound : ∀ s i, outer (n s) i → block i ≤ s
  inner_bound : ∀ i t, inner i (n t) → t ≤ block i

namespace Schedule

variable {H K : Real → Real} (d : Schedule H K)

/-- At any intermediate position used to recover bit s, a selected input
that matters must be precisely s, and the block must be s as well. -/
theorem isolate {s i t : Nat} (ho : d.outer (d.n s) i) (hi : d.inner i (d.n t)) :
    t = s ∧ d.block i = s := by
  have h₁ := d.outer_bound s i ho
  have h₂ := d.inner_bound i t hi
  have h₃ : ¬ t < s := fun h => d.avoids s t h (d.through _ _ ho _ hi)
  omega

/-- All unselected positions have the same value in the two templates and
in the encoding. No computability of the whole encoding map is needed. -/
structure Encoding (n : Nat → Nat) where
  put : Real → Real
  selected : ∀ X s, put X (n s) = X s
  background : ∀ a, (∀ t, n t ≠ a) → ∀ X Y, put X a = put Y a

def copy (e : Encoding d.n) (X : Real) : Real :=
  fun i => K (e.put (fun _ => X (d.block i))) i

theorem decode (e : Encoding d.n)
    (left : ∀ X s, H (K (e.put X)) (d.n s) = e.put X (d.n s))
    (X : Real) (s : Nat) : H (d.copy e X) (d.n s) = X s := by
  calc
    _ = H (K (e.put X)) (d.n s) := by
      apply d.outer_reads
      intro i hi
      apply d.inner_reads
      intro a ha
      by_cases h : ∃ t, d.n t = a
      · obtain ⟨t, rfl⟩ := h
        obtain ⟨ht, hb⟩ := d.isolate hi ha
        rw [e.selected, e.selected, hb, ht]
      · exact e.background a (fun t he => h ⟨t, he⟩) _ _
    _ = _ := (left X s).trans (e.selected X s)

end Schedule
end Btt
