module
public import Btt.Basic
public import Mathlib.Computability.PartrecCode

/-! Countably many btt circuits. No effective enumeration of total programs
is needed. -/
@[expose] public section
namespace Btt

private abbrev Wire := {f : ℕ → ℕ // Computable f}
private abbrev Bit := {f : Real // Computable f}

private theorem countableBits : Countable Bit := by
  let enc : Bit → Wire := fun f => ⟨_,Computable.encode_iff.mpr f.property⟩
  have h : Function.Injective enc := by
    intro x y e
    apply Subtype.ext
    funext i
    exact Encodable.encode_injective (congrFun (congrArg Subtype.val e) i)
  exact h.countable

/-- Every expression can be padded to any sufficiently large depth. -/
private def Tree : ℕ → Type
  | 0 => Bit ⊕ Wire
  | d+1 => Tree d × Tree d × Tree d

@[instance_reducible]
private noncomputable def treeEnc (d : ℕ) : Encodable (Tree d) := by
  induction d with
  | zero =>
    let := countableBits
    let := Encodable.ofCountable Bit
    let := Encodable.ofCountable Wire
    change Encodable (Bit ⊕ Wire)
    infer_instance
  | succ d ih =>
    change Encodable (Tree d × Tree d × Tree d)
    infer_instance

private def evalTree : (d : ℕ) → Tree d → {f // Circuit f}
  | 0, t => (show Bit ⊕ Wire from t).elim (fun f => ⟨_,.const f.property⟩)
      (fun q => ⟨_,.query q.property⟩)
  | d+1, t => ⟨_,.mux (evalTree d t.1).property (evalTree d t.2.1).property
      (evalTree d t.2.2).property⟩

private theorem padTree {d} (t : Tree d) (m : ℕ) (h : d ≤ m) :
    ∃ s : Tree m, (evalTree m s).val = (evalTree d t).val := by
  induction m,h using Nat.le_induction with
  | base => exact ⟨t,rfl⟩
  | succ m h ih =>
    obtain ⟨s,e⟩ := ih
    refine ⟨(s,s,s),?_⟩
    rw [← e]
    funext x i
    change cond ((evalTree m s).val x i) ((evalTree m s).val x i)
      ((evalTree m s).val x i) = _
    cases (evalTree m s).val x i <;> rfl

private theorem covers {f} (h : Circuit f) : ∃ d, ∃ t : Tree d, (evalTree d t).val = f := by
  induction h with
  | const hc => exact ⟨0,Sum.inl ⟨_,hc⟩,rfl⟩
  | query hq => exact ⟨0,Sum.inr ⟨_,hq⟩,rfl⟩
  | mux _ _ _ a b c =>
    obtain ⟨i,p,rfl⟩ := a
    obtain ⟨j,q,rfl⟩ := b
    obtain ⟨k,r,rfl⟩ := c
    let m := max i (max j k)
    obtain ⟨x,hx⟩ := padTree p m (by unfold m; omega)
    obtain ⟨y,hy⟩ := padTree q m (by unfold m; omega)
    obtain ⟨z,hz⟩ := padTree r m (by unfold m; omega)
    rw [← hx,← hy,← hz]
    exact ⟨m+1,(x,y,z),rfl⟩

theorem circuit_enumeration :
    ∃ E : ℕ → {f // Circuit f}, Function.Surjective E := by
  let _ : ∀ d, Encodable (Tree d) := treeEnc
  let _ : Nonempty {f // Circuit f} := ⟨⟨_,.query Computable.id⟩⟩
  let eval : (Σ d, Tree d) → {f // Circuit f} := fun t => evalTree t.1 t.2
  have hs : Function.Surjective eval := by
    intro f
    obtain ⟨d,t,e⟩ := covers f.property
    exact ⟨⟨d,t⟩,Subtype.ext e⟩
  let := hs.countable
  exact exists_surjective_nat _

end Btt
