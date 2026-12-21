module
public import Btt.Locality

/-! Distinguishing mask transcripts by perturbing two inputs simultaneously. -/
@[expose] public section
namespace Btt

def masked (A B C : Real) : Real := fun j => Bool.xor (A j) (B j && C j)

/-- Encode a list of oracle answers, including repetitions. -/
def transcript (x : Real) : List ℕ → ℕ
  | [] => 0
  | i :: q => 2 * transcript x q + (if x i then 1 else 0)

theorem transcript_lt (x : Real) (q : List ℕ) : transcript x q < 2 ^ q.length := by
  induction q with
  | nil => simp [transcript]
  | cons i q ih =>
    rw [transcript,List.length_cons,pow_succ]
    split <;> omega

theorem transcript_agree {x y : Real} {q : List ℕ} (h : transcript x q = transcript y q) :
    ∀ i ∈ q, x i = y i := by
  induction q with
  | nil => simp
  | cons i q ih =>
    rw [transcript,transcript] at h
    have eq : x i = y i := by
      cases a : x i <;> cases b : y i <;> simp [a,b] at h ⊢ <;> omega
    rw [eq] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hm
    · exact eq
    · exact ih (by omega) j hm

/-- The simultaneous density premise is the form needed after choosing
two good sections of a comeager rectangle. R and S include all the fixed
prefixes, evaluators and other oracle answers. -/
def MaskInfo.of_dense_tests {D valid : Real → Prop} {f : Real → Bool}
    (dense : ∀ x : Real, ∀ m : ℕ, ∃ y, valid y ∧ ∀ i < m, y i = x i)
    (cont : ∀ x, D x → ∃ m : ℕ, ∀ y, D y → (∀ i < m, x i = y i) → f x = f y)
    (S : Real → Real) (R : Real → Real → Real → Bool)
    (q : List ℕ) {d : ℕ} (small : q.length ≤ d)
    (reads : ∀ a b x y, (∀ i ∈ q, x i = y i) → R a b x = R a b y)
    (pair : ∀ x y, valid x → valid y → ∀ A B : Real, ∀ m : ℕ, ∃ a b : Real,
      (∀ j < m, A j = a j ∧ B j = b j) ∧
      D (masked a b x) ∧ D (masked a b y) ∧
      f (masked a b x) = R a b (S x) ∧ f (masked a b y) = R a b (S y)) :
    MaskInfo D f (2^d) where
  valid := valid
  dense := dense
  tag x := transcript (S x) q
  bound x _ := lt_of_lt_of_le (transcript_lt _ _) (Nat.pow_le_pow_right (by decide) small)
  distinguish := by
    intro x y vx vy h i hi
    obtain ⟨w,z,hw,hz,off,ne⟩ := hi
    by_contra hxy
    let B : Real := fun j => decide (j = i)
    let A := masked w B x
    have e : masked A B x = w := by
      funext j
      simp [A,masked]
    have e' : masked A B y = z := by
      funext j
      by_cases hj : j = i
      · subst j
        have hne : w i ≠ z i := by
          intro he
          exact ne (congrArg f (funext fun k => if h : k = i then h.symm ▸ he else off k h))
        simp only [A,masked,B,decide_true,Bool.true_and]
        revert hne hxy
        cases w i <;> cases z i <;> cases x i <;> cases y i <;> decide
      · simp [A,masked,B,hj,off j hj]
    obtain ⟨u,hu⟩ := cont w hw
    obtain ⟨v,hv⟩ := cont z hz
    obtain ⟨a,b,ab,dx,dy,ex,ey⟩ := pair x y vx vy A B (max u v)
    have matchBits (c : Real) (j : ℕ) (hj : j < max u v) :
        masked A B c j = masked a b c j := by
      simp only [masked,(ab j hj).1,(ab j hj).2]
    apply ne
    calc
      f w = f (masked a b x) := hu _ dx (fun j hj =>
        (congrFun e j).symm.trans (matchBits x j (by omega)))
      _ = R a b (S x) := ex
      _ = R a b (S y) := reads _ _ _ _ (transcript_agree h)
      _ = f (masked a b y) := ey.symm
      _ = f z := (hv _ dy (fun j hj =>
        (congrFun e' j).symm.trans (matchBits y j (by omega)))).symm

end Btt
