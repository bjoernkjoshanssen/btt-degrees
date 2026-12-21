module
public import Btt.Selection

/-! Spacing the selected positions and producing the two computable templates. -/
@[expose] public section
namespace Btt

def envelope (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (v i) (envelope v i)

theorem envelope_bound {v : ℕ → ℕ} {i m : ℕ} (h : i < m) : v i ≤ envelope v m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [envelope]
    by_cases e : i = m
    · subst i; exact le_max_left _ _
    · exact le_trans (ih (by omega)) (le_max_right _ _)

theorem envelope_comp {v : ℕ → ℕ} (hv : Computable v) : Computable (envelope v) := by
  refine (Computable.nat_rec (h := fun _ p => max (v p.1) p.2) Computable.id
    (Computable.const 0) (Primrec.nat_max.to_comp.comp
      (hv.comp (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (max (v n)) ih

/-- The first s with i < cut s. We do not require monotonicity of cut. -/
theorem locate {cut : ℕ → ℕ} (hc : Computable cut) (hl : ∀ s, s < cut s) :
    ∃ b : ℕ → ℕ, Computable b ∧ (∀ i, i < cut (b i)) ∧ ∀ i s, i < cut s → b i ≤ s := by
  have h (i : ℕ) : ∃ s, i < cut s := ⟨i, hl i⟩
  exact ⟨_, computable_find (P := fun i s => i < cut s)
    (Primrec.nat_lt.decide.to_comp.comp Computable.fst (hc.comp Computable.snd)).to₂ h,
    fun i => Nat.find_spec (h i), fun i _ => Nat.find_min' (h i)⟩

theorem spaced {T : ℕ → List ℕ} (hT : Computable T) (d : ℕ) (hd : ∀ i, (T i).length ≤ d)
    {u v : ℕ → ℕ} (hu : Computable u) (hv : Computable v) (start : ℕ) :
    ∃ n b : ℕ → ℕ, Computable n ∧ Computable b ∧ StrictMono n ∧
      (∀ s, start ≤ n s) ∧ (∀ s t, t < s → n t ∉ T (n s)) ∧
      (∀ s i, i < u (n s) → b i ≤ s) ∧ (∀ i t, n t < v i → t ≤ b i) := by
  obtain ⟨p,hp,sp,avoid⟩ := select hT d hd
  let width i := max (i+1) (u i)
  have cw : Computable width := Primrec.nat_max.to_comp.comp Computable.succ hu
  let step i := max (i+1) (envelope v (width (p i)))
  have cs : Computable step := Primrec.nat_max.to_comp.comp Computable.succ
    ((envelope_comp hv).comp (cw.comp hp))
  let r := orbit step start
  have sr : StrictMono r := orbit_strict (fun i => lt_of_lt_of_le (Nat.lt_succ_self i)
    (le_max_left _ _)) start
  let n s := p (r s)
  have cn : Computable n := hp.comp (computable_orbit cs start)
  have sn : StrictMono n := sp.comp sr
  have pid : ∀ i, i ≤ p i := sp.id_le
  have large (i) : i < width (n i) :=
    lt_of_le_of_lt (sn.id_le i) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  obtain ⟨b,hb,above,below⟩ := locate (cw.comp cn) large
  refine ⟨n,b,cn,hb,sn,fun s => le_trans (show start ≤ r s from sr.monotone
    (Nat.zero_le s)) (pid _), fun _ _ ht => avoid _ _ (sr ht), ?_, ?_⟩
  · intro s i hi
    exact below i s (lt_of_lt_of_le hi (le_max_right _ _))
  · intro i t hi
    by_contra h
    have hn : v i ≤ n (b i + 1) :=
      le_trans (envelope_bound (v := v) (above i))
        (le_trans (le_max_right (r (b i)+1) _) (pid (r (b i+1))))
    exact (not_lt_of_ge (le_trans hn (sn.monotone (by omega : b i + 1 ≤ t)))) hi

end Btt
