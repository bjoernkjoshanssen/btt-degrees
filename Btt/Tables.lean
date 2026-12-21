module

public import Btt.Basic

/-! A conventional truth table, padded to one fixed arity. Each column of
query indices and each row of answers is computable in the output index. -/
@[expose] public section

namespace Btt

def answers (qs : List (Nat → Nat)) (X : Real) (i : Nat) : List Bool :=
  qs.map fun q => X (q i)

def Table (f : Real → Real) : Prop :=
  ∃ (qs : List (Nat → Nat)) (row : List Bool → Real),
    (∀ q ∈ qs, Computable q) ∧ (∀ bs, Computable (row bs)) ∧
    ∀ X i, f X i = row (answers qs X i) i

theorem table_iff_circuit {f : Real → Real} : Table f ↔ Circuit f := by
  constructor
  · rintro ⟨qs,row,hq,hr,h⟩
    suffices ∀ r : List Bool → Real, (∀ bs, Computable (r bs)) →
        Circuit (fun X i => r (answers qs X i) i) by
      rw [show f = _ from funext fun X => funext (h X)]
      exact this row hr
    clear h hr row
    induction qs with
    | nil => exact fun r h => .const (h [])
    | cons q qs ih =>
      intro r h
      have tail := ih (fun p hp => hq p (by simp [hp]))
      have ht := tail (fun bs => r (true :: bs)) (fun bs => h _)
      have hf := tail (fun bs => r (false :: bs)) (fun bs => h _)
      refine (show _ = (fun X i => r (answers (q :: qs) X i) i) from ?_) ▸
        Circuit.mux (Circuit.query (hq q (by simp))) ht hf
      funext X i
      simp only [answers,List.map_cons]
      cases X (q i) <;> rfl
  · intro hf
    induction hf with
    | @const c hc => exact ⟨[], fun _ => c, by simp, fun _ => hc, fun _ _ => rfl⟩
    | @query q hq =>
      exact ⟨[q], fun bs _ => bs.headD false, by simpa, fun _ => Computable.const _,
        fun _ _ => rfl⟩
    | mux _ _ _ ih₁ ih₂ ih₃ =>
      obtain ⟨p,a,hp,ha,ea⟩ := ih₁
      obtain ⟨q,b,hq,hb,eb⟩ := ih₂
      obtain ⟨r,c,hr,hc,ec⟩ := ih₃
      refine ⟨p ++ (q ++ r), fun bs i => cond (a (bs.take p.length) i)
        (b ((bs.drop p.length).take q.length) i)
        (c ((bs.drop p.length).drop q.length) i), ?_, ?_, ?_⟩
      · intro f h
        simp only [List.mem_append] at h
        exact h.elim (hp f) (fun h' => h'.elim (hq f) (hr f))
      · exact fun _ => Computable.cond (ha _) (hb _) (hc _)
      · intro X i
        dsimp only
        rw [ea,eb,ec]
        simp [answers]

end Btt
