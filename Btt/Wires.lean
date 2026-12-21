module

public import Btt.Construction
public import Btt.MaskInfo

/-! Interleaving, fixed prefixes and effective use bounds. -/
@[expose] public section
namespace Btt

def join (x y : Real) : Real := fun i => cond i.bodd (y i.div2) (x i.div2)

theorem Circuit.interleave {f g : Real → Real} (hf : Circuit f) (hg : Circuit g) :
    Circuit (fun x => Btt.join (f x) (g x)) :=
  .mux (.const Computable.nat_bodd) (hg.reindex Computable.nat_div2)
    (hf.reindex Computable.nat_div2)

theorem bit_comp (b : Bool) : Computable (Nat.bit b) := by
  cases b
  · exact (Primrec.nat_add.to_comp.comp Computable.id Computable.id).of_eq
      (fun n => by simp [Nat.bit,two_mul])
  · exact (Computable.succ.comp
      (Primrec.nat_add.to_comp.comp Computable.id Computable.id)).of_eq
      (fun n => by simp [Nat.bit,two_mul])

theorem left_le_join (x y : Real) : deg x ≤ deg (join x y) := by
  refine deg_le.mpr ⟨_, .query (bit_comp false), ?_⟩
  funext i
  simp [join]

theorem right_le_join (x y : Real) : deg y ≤ deg (join x y) := by
  refine deg_le.mpr ⟨_, .query (bit_comp true), ?_⟩
  funext i
  simp [join]

theorem join_le {x y : Real} {a : Degree} (hx : deg x ≤ a) (hy : deg y ≤ a) :
    deg (join x y) ≤ a := by
  induction a using Quotient.inductionOn with
  | _ z =>
    obtain ⟨f,hf,rfl⟩ := deg_le.mp hx
    obtain ⟨g,hg,rfl⟩ := deg_le.mp hy
    exact deg_le.mpr ⟨_,hf.interleave hg,rfl⟩

theorem Circuit.le {f : Real → Real} (hf : Circuit f) (x : Real) :
    deg (f x) ≤ deg x := deg_le.mpr ⟨_,hf,rfl⟩

def patch (l : ℕ) (p x : Real) : Real := fun i => if i < l then p i else x i

theorem patch_circuit (l : ℕ) (p : Real) : Circuit (patch l p) := by
  induction l with
  | zero => unfold patch; simpa using (Circuit.query Computable.id)
  | succ l ih =>
    have h := Circuit.mux (.const (Primrec.eq.decide.to_comp.comp Computable.id
      (Computable.const l))) (.const (Computable.const (p l))) ih
    convert h using 1
    funext x i
    by_cases e : i = l
    · subst i; simp [patch]
    · simp [patch,e,show (i < l+1) = (i < l) from propext (by omega)]

def Finitary (f : Real → Real) : Prop :=
  ∀ i, ∃ m, Reads f i (· < m)

theorem Use.finitary {f : Real → Real} {u : ℕ → ℕ} (h : Use f u) :
    Finitary f := fun i => ⟨_,h i⟩

theorem Finitary.essential {f : Real → Real} (h : Finitary f) (j : ℕ) :
    Reads f j (Essential f j) := by
  obtain ⟨m,hm⟩ := h j
  exact reads_essential (List.range m) (fun x y e =>
    hm x y fun i hi => e i (List.mem_range.mpr hi))

theorem Finitary.prefixBound {f : Real → Real} (h : Finitary f) (l : ℕ) :
    ∃ m, ∀ j < l, Reads f j (· < m) := by
  choose v hv using h
  exact ⟨envelope v l,fun j hj x y e =>
    hv j x y fun i hi => e i (lt_of_lt_of_le hi (envelope_bound hj))⟩

theorem Circuit.use {f : Real → Real} (hf : Circuit f) :
    ∃ u, Computable u ∧ Use f u := by
  induction hf with
  | const h => exact ⟨_,Computable.const 0,fun _ _ _ _ => rfl⟩
  | @query q h =>
    exact ⟨_,Computable.succ.comp h,fun i _ _ e => e (q i) (Nat.lt_succ_self _)⟩
  | mux _ _ _ a b c =>
    obtain ⟨u,hu,su⟩ := a
    obtain ⟨v,hv,sv⟩ := b
    obtain ⟨w,hw,sw⟩ := c
    refine ⟨_,Primrec.nat_max.to_comp.comp hu (Primrec.nat_max.to_comp.comp hv hw),?_⟩
    intro i x y e
    change ∀ j < max (u i) (max (v i) (w i)), x j = y j at e
    dsimp only
    rw [su i x y (fun j h => e j (by omega)),sv i x y (fun j h => e j (by omega)),
        sw i x y (fun j h => e j (by omega))]

theorem join_agree {x x' y y' : Real} {m : ℕ}
    (a : ∀ i < m, x i = x' i) (b : ∀ i < m, y i = y' i) :
    ∀ j < m, join x y j = join x' y' j := by
  intro j hj
  have h : j.div2 < m := by rw [Nat.div2_val]; omega
  simp only [join,a _ h,b _ h]

/-- Restrict the nonadaptive list to the last oracle, allowing redundant
queries. Its length is still bounded by the size of the circuit. -/
theorem Circuit.lastQueries {f : Real → Real} (hf : Circuit f) :
    ∃ (d : ℕ) (q : ℕ → List ℕ), Computable q ∧ ∀ j, (q j).length ≤ d ∧
      ∀ x y z : Real, (∀ i ∈ q j, y i = z i) → f (join x y) j = f (join x z) j := by
  obtain ⟨d,p,hp,h⟩ := hf.queries
  have cm : Primrec (fun l : List ℕ => l.map Nat.div2) :=
    Primrec.list_map Primrec.id (Primrec.nat_div2.comp Primrec.snd).to₂
  refine ⟨d,_,cm.to_comp.comp hp,?_⟩
  intro j
  refine ⟨by simpa using (h j).1,?_⟩
  intro x y z e
  apply (h j).2
  intro i hi
  simp only [join,e i.div2 (List.mem_map.mpr ⟨i,hi,rfl⟩)]

end Btt
