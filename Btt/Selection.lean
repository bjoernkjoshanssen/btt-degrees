module

public import Btt.Rigidity

/-! Select a computable increasing sequence avoiding the earlier targets of
a computable list of bounded length. The finite case split is nonuniform:
the statement asserts existence of a computable sequence, not a uniform
algorithm on indices. -/

@[expose] public section
namespace Btt

theorem computable_find {P : ℕ → ℕ → Prop} [DecidableRel P]
    (hp : Computable₂ fun i j => decide (P i j)) (h : ∀ i, ∃ j, P i j) :
    Computable fun i => Nat.find (h i) := by
  apply (Partrec.rfind hp.partrec₂).of_eq_tot
  intro i
  rw [Nat.mem_rfind]
  constructor
  · simp [Nat.find_spec (h i)]
  · intro m hm
    simp [Nat.find_min (h i) hm]

def orbit (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | s+1 => f (orbit f a s)

theorem computable_orbit {f : ℕ → ℕ} (hf : Computable f) (a : ℕ) :
    Computable (orbit f a) := by
  refine (Computable.nat_rec (h := fun _ p => f p.2) Computable.id
    (Computable.const a) (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem orbit_strict {f : ℕ → ℕ} (hf : ∀ x, x < f x) (a : ℕ) :
    StrictMono (orbit f a) :=
  strictMono_nat_of_lt_succ fun s => hf (orbit f a s)

/-- Thin one increasing sequence to avoid a single computable target. -/
theorem thin {p f : ℕ → ℕ} (hp : Computable p) (sp : StrictMono p)
    (hf : Computable f) :
    ∃ r : ℕ → ℕ, Computable r ∧ StrictMono r ∧
      ∀ s t, t < s → f (p (r s)) ≠ p (r t) := by
  let g i := min i (f (p i))
  have hg : Computable g := Primrec.nat_min.to_comp.comp Computable.id (hf.comp hp)
  have pid : ∀ i, i ≤ p i := sp.id_le
  by_cases h : ∀ u, ∃ i, u < g i
  · let next i := Nat.find (h (p i))
    have cn : Computable next := (computable_find (P := fun u i => u < g i)
      (Primrec.nat_lt.decide.to_comp.comp Computable.fst (hg.comp Computable.snd)).to₂ h).comp hp
    have spec (i) : p i < next i ∧ p i < f (p (next i)) :=
      lt_min_iff.mp (Nat.find_spec (h (p i)))
    have sr := orbit_strict (f := next) (fun i => lt_of_le_of_lt (pid i) (spec i).1) 0
    refine ⟨_, computable_orbit cn 0, sr, ?_⟩
    rintro (_|s) t ht
    · omega
    · exact ne_of_gt (lt_of_le_of_lt (sp.monotone (sr.monotone (Nat.le_of_lt_succ ht)))
        (spec (orbit next 0 s)).2)
  · simp only [not_forall, not_exists, not_lt] at h
    obtain ⟨b,hb⟩ := h
    refine ⟨fun i => i + (b+1), Primrec.nat_add.to_comp.comp Computable.id
      (Computable.const _), fun i j h => by dsimp; omega, ?_⟩
    intro s t _
    have hh := hb (s + (b+1))
    unfold g at hh
    have := pid (t + (b+1))
    dsimp only
    omega

/-- A computable independent subsequence for the backward edges of an
arbitrary computable query list of uniformly bounded length. -/
theorem select {T : ℕ → List ℕ} (hT : Computable T) (d : ℕ) (hd : ∀ i, (T i).length ≤ d) :
    ∃ p : ℕ → ℕ, Computable p ∧ StrictMono p ∧ ∀ s t, t < s → p t ∉ T (p s) := by
  let f (k i : ℕ) := (T i)[k]?.getD 0
  have hf (k) : Computable (f k) := Primrec.option_getD.to_comp.comp
    (Computable.list_getElem?.comp hT (Computable.const k)) (Computable.const 0)
  have aux (m : ℕ) : ∃ p : ℕ → ℕ, Computable p ∧ StrictMono p ∧
      ∀ k < m, ∀ s t, t < s → f k (p s) ≠ p t := by
    induction m with
    | zero => exact ⟨id, Computable.id, strictMono_id, fun k hk => by omega⟩
    | succ m ih =>
      obtain ⟨p,hp,sp,avoid⟩ := ih
      obtain ⟨r,hr,sr,new⟩ := thin hp sp (hf m)
      refine ⟨_, hp.comp hr, sp.comp sr, ?_⟩
      intro k hk s t ht
      by_cases he : k = m
      · subst k; exact new s t ht
      · exact avoid k (by omega) _ _ (sr ht)
  obtain ⟨p,hp,sp,avoid⟩ := aux d
  refine ⟨p,hp,sp,?_⟩
  intro s t ht h
  obtain ⟨k,hk,he⟩ := List.getElem_of_mem h
  apply avoid k (lt_of_lt_of_le hk (hd _)) s t ht
  simp [f, List.getElem?_eq_getElem hk, he]

end Btt
