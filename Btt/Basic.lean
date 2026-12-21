module

public import Btt.Decoding
public import Mathlib.Computability.Partrec
public import Mathlib.Order.RelIso.Basic

/-! Fixed finite Boolean circuits with total computable input wires.
A circuit is shared by all output positions. Both the oracle indices and
the oracle-independent bits can depend computably on the position. -/

@[expose] public section

namespace Btt

/-- A fixed finite decision circuit. Branches are total, so all oracle
queries can be issued in parallel. -/
inductive Circuit : (Real → Real) → Prop
  | const {c : Real} (hc : Computable c) : Circuit (fun _ => c)
  | query {q : ℕ → ℕ} (hq : Computable q) : Circuit (fun X i => X (q i))
  | mux {f g h : Real → Real} (hf : Circuit f) (hg : Circuit g) (hh : Circuit h) :
      Circuit (fun X i => cond (f X i) (g X i) (h X i))

variable {f g : Real → Real}

theorem Circuit.reindex (hf : Circuit f) {q : ℕ → ℕ} (hq : Computable q) :
    Circuit (fun X i => f X (q i)) := by
  induction hf with
  | const hc => exact .const (hc.comp hq)
  | query hp => exact .query (hp.comp hq)
  | mux _ _ _ ih₁ ih₂ ih₃ => exact .mux ih₁ ih₂ ih₃

theorem Circuit.comp (hf : Circuit f) (hg : Circuit g) : Circuit (fun X => f (g X)) := by
  induction hf with
  | const hc => exact .const hc
  | query hp => exact hg.reindex hp
  | mux _ _ _ ih₁ ih₂ ih₃ => exact .mux ih₁ ih₂ ih₃

/-- Actual computable nonadaptive query lists of uniformly bounded length. -/
theorem Circuit.queries (hf : Circuit f) :
    ∃ (d : ℕ) (q : ℕ → List ℕ), Computable q ∧
      ∀ i, (q i).length ≤ d ∧ Reads f i (· ∈ q i) := by
  induction hf with
  | const hc =>
    exact ⟨0, fun _ => [], Computable.const [], fun _ => ⟨by simp, fun _ _ _ => rfl⟩⟩
  | @query p hp =>
    refine ⟨1, fun i => [p i], Computable.list_cons.comp hp (Computable.const []), ?_⟩
    exact fun i => ⟨by simp, fun _ _ h => h (p i) (by simp)⟩
  | mux _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨a, p, hp, ha⟩ := ih₁
    obtain ⟨b, q, hq, hb⟩ := ih₂
    obtain ⟨c, r, hr, hc⟩ := ih₃
    refine ⟨a+b+c, fun i => p i ++ q i ++ r i,
      Computable.list_append.comp (Computable.list_append.comp hp hq) hr, ?_⟩
    intro i
    refine ⟨by simp only [List.length_append]; exact Nat.add_le_add (Nat.add_le_add (ha i).1 (hb i).1) (hc i).1, ?_⟩
    intro x y h
    have h₁ := (ha i).2 x y fun j hj => h j (by simp [hj])
    have h₂ := (hb i).2 x y fun j hj => h j (by simp [hj])
    have h₃ := (hc i).2 x y fun j hj => h j (by simp [hj])
    dsimp only
    rw [h₁,h₂,h₃]

def Reduces (X Y : Real) : Prop := ∃ f, Circuit f ∧ f Y = X

theorem Reduces.refl (X : Real) : Reduces X X :=
  ⟨_, .query Computable.id, rfl⟩

theorem Reduces.trans {X Y Z : Real} (h : Reduces X Y) (k : Reduces Y Z) :
    Reduces X Z := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := k
  exact ⟨_, hf.comp hg, rfl⟩

def equiv : Setoid Real where
  r X Y := Reduces X Y ∧ Reduces Y X
  iseqv := ⟨fun X => ⟨.refl X, .refl X⟩, fun h => h.symm,
    fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

def Degree := Quotient equiv

def deg (X : Real) : Degree := Quotient.mk equiv X

instance : LE Degree where
  le := Quotient.lift₂ Reduces (by
    intro x y a b hx hy
    exact propext ⟨fun h => hx.2.trans (h.trans hy.1), fun h => hx.1.trans (h.trans hy.2)⟩)

theorem deg_le {X Y : Real} : deg X ≤ deg Y ↔ Reduces X Y := Iff.rfl

instance : PartialOrder Degree where
  le_refl x := Quotient.inductionOn x Reduces.refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ => Reduces.trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h k => Quotient.sound ⟨h,k⟩

end Btt
