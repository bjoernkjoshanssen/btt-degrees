module
public import Btt.Wires

/-! Propagation of essential coordinates in the use-bound argument.
The use functions need only be computable, not uniformly bounded. -/

@[expose] public section
namespace Btt

/-- Simultaneously varying x at n and y at n+k leaves the translated
argument unchanged. The arbitrary map P absorbs fixed prefix conventions. -/
def ShiftEquation (R D : Real → Real) (l k : ℕ) : Prop :=
  ∃ (t v : Real) (P A : Real → Real), Circuit A ∧
    ∀ x y, R x = A (join (P (plus (patch l t x)
      (fun j => patch l v y (j+k)))) (D y))

theorem ShiftEquation.push {R D l k} (h : ShiftEquation R D l k) :
    ∃ u : ℕ → ℕ, Computable u ∧ ∀ i n, l ≤ n → Essential R i n →
      ∃ j < u i, Essential D j (n+k) := by
  obtain ⟨t,v,P,A,hA,eq⟩ := h
  obtain ⟨u,cu,hu⟩ := hA.use
  refine ⟨u,cu,?_⟩
  intro i n hn he
  obtain ⟨x,x',off,ne⟩ := he
  have bit : x n ≠ x' n := by
    intro hbit
    apply ne
    rw [show x = x' from funext fun j => if h : j = n then h.symm ▸ hbit else off j h]
  let y : Real := fun _ => false
  let z : Real := fun j => decide (j = n+k)
  have collision : plus (patch l t x) (fun j => patch l v y (j+k)) =
      plus (patch l t x') (fun j => patch l v z (j+k)) := by
    funext j
    by_cases e : j = n
    · subst j
      simp only [plus,patch,not_lt.mpr hn,not_lt.mpr (show l ≤ n+k by omega),
        ite_false,y,z,decide_true]
      revert bit
      cases x n <;> cases x' n <;> decide
    · simp [plus,patch,off j e,y,z,e]
  by_contra bad
  apply ne
  rw [eq x y,eq x' z,collision]
  apply hu i
  apply join_agree (fun _ _ => rfl)
  intro j hj
  by_contra hne
  exact bad ⟨j,hj,y,z,fun a ha => by simp [y,z,ha],hne⟩

/-- One witness from a nonconstant finitary map suffices. -/
theorem seed {R : Real → Real} {l : ℕ} (fin : Finitary R)
    (tail : ∀ x y : Real, (∀ i, l ≤ i → x i = y i) → R x = R y)
    (diff : ∃ x y, R x ≠ R y) : ∃ n, l ≤ n ∧ ∃ i, Essential R i n := by
  obtain ⟨x,y,hne⟩ := diff
  by_contra h
  apply hne
  funext i
  apply fin.essential i
  intro n he
  have hn : l ≤ n := by
    by_contra hn
    obtain ⟨a,b,ab,hb⟩ := he
    exact hb (congrFun (tail a b fun j hj => ab j (by omega)) i)
  exact (h ⟨n,hn,i,he⟩).elim

/-- Bound the *locations* of witnesses, without computing any witness
beyond the initial one. This is where unbounded iteration is harmless. -/
theorem trace_support {R D : Real → Real} {l n₀ : ℕ}
    (a : ShiftEquation R D l 1) (b : ShiftEquation D R l 0)
    (hn : l ≤ n₀) (start : ∃ i, Essential R i n₀) :
    ∃ p : ℕ → ℕ, Computable p ∧ ∀ n, n₀ ≤ n → ∃ i < p n, Essential R i n := by
  obtain ⟨u,cu,ha⟩ := a.push
  obtain ⟨v,cv,hb⟩ := b.push
  obtain ⟨i₀,hi⟩ := start
  let step m := envelope v (envelope u m)
  let r := orbit step (i₀+1)
  have cr : Computable r :=
    computable_orbit ((envelope_comp cv).comp (envelope_comp cu)) _
  have aux (s : ℕ) : ∃ i < r s, Essential R i (n₀+s) := by
    induction s with
    | zero => exact ⟨i₀,Nat.lt_succ_self _,hi⟩
    | succ s ih =>
      obtain ⟨i,hii,hri⟩ := ih
      obtain ⟨j,hjj,hdj⟩ := ha i _ (by omega) hri
      obtain ⟨k,hkk,hrk⟩ := hb j _ (by omega) hdj
      have jlt := lt_of_lt_of_le hjj (envelope_bound (v := u) hii)
      exact ⟨k,lt_of_lt_of_le hkk (envelope_bound (v := v) jlt),hrk⟩
  refine ⟨_,cr.comp (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const n₀)),?_⟩
  intro n h
  simpa [Nat.add_sub_of_le h] using aux (n-n₀)

/-- The normalized version of the computable use bound. -/
theorem use_of_tests {R D F : Real → Real} {l : ℕ}
    (fr : Finitary R) (ff : Finitary F)
    (tail : ∀ x y : Real, (∀ i, l ≤ i → x i = y i) → R x = R y)
    (diff : ∃ x y, R x ≠ R y)
    (a : ShiftEquation R D l 1) (b : ShiftEquation D R l 0)
    {c : ℕ → ℕ} (hc : Computable c) (test : MaskTest R F (fun i j => j < c i)) :
    ∃ u : ℕ → ℕ, Computable u ∧ Use F u := by
  obtain ⟨n₀,hn,start⟩ := seed fr tail diff
  obtain ⟨p,cp,hp⟩ := trace_support a b hn start
  obtain ⟨m,hm⟩ := ff.prefixBound n₀
  refine ⟨_,Primrec.nat_max.to_comp.comp (Computable.const m) ((envelope_comp hc).comp cp),?_⟩
  intro n x y e
  by_cases h : n < n₀
  · exact hm n h x y fun j hj => e j (lt_of_lt_of_le hj (le_max_left _ _))
  obtain ⟨i,hi,he⟩ := hp n (by omega)
  apply ff.essential n
  intro j hj
  have hji : j < c i := test.through i n he j hj
  exact e j (lt_of_lt_of_le hji (le_trans (envelope_bound hi) (le_max_right _ _)))

end Btt
