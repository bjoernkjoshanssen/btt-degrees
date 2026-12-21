module
/- Adapted for bounded truth tables from tt-auto, RequestProject/TT/{CompareRows,BaireTopology}.lean.
   Apache-2.0. See third_party/tt-auto for license and attribution. -/

public import Btt.BorelTranslatedList

/-!
# Eliminating the labels

Pick an unrestricted row of a rectangle on which the two tests hold generically.
Translating that row by X and swapping its label from X to zero keeps the other
list unchanged. Applying the second test removes the other list entirely.
-/

@[expose] public section

open Filter Topology

namespace BttRep
open Btt

section Coordinate

variable {A : Type} [TopologicalSpace A]

def changeAt (j : ℕ) (h : A ≃ₜ A) : (ℕ → A) ≃ₜ (ℕ → A) where
  toFun u := Function.update u j (h (u j))
  invFun u := Function.update u j (h.symm (u j))
  left_inv u := by simp
  right_inv u := by simp
  continuous_toFun := continuous_id.update j (h.continuous.comp (continuous_apply j))
  continuous_invFun := continuous_id.update j (h.symm.continuous.comp (continuous_apply j))

/-- Beyond a finite set every row is unrestricted on a smaller open set. -/
theorem free_region {U : Set (ℕ → A)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ V : Set (ℕ → A), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∃ n, ∀ j ≥ n, ∀ u ∈ V, ∀ a, Function.update u j a ∈ V := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨I, s, hs, hsub⟩ := isOpen_pi_iff.mp ho u hu
  refine ⟨_, isOpen_set_pi I.finite_toSet (fun i hi => (hs i hi).1),
    ⟨u, fun i hi => (hs i hi).2⟩, hsub, I.sup id + 1, ?_⟩
  intro j hj v hv a i hi
  have hlt : i < j := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) hj
  rw [Function.update_of_ne hlt.ne]
  exact hv i hi

end Coordinate

def translHomeo (c : Oracle) : Oracle ≃ₜ Oracle where
  toFun x := plus x c
  invFun x := plus x c
  left_inv x := cancel_plus x c
  right_inv x := cancel_plus x c
  continuous_toFun := continuous_plus_const_right c
  continuous_invFun := continuous_plus_const_right c

def move (j : ℕ) (X : Oracle) : Rows ≃ₜ Rows :=
  changeAt j ((translHomeo X).prodCongr (translHomeo X))

theorem continuous_move (j : ℕ) : Continuous fun z : Oracle × Rows => move j z.1 z.2 :=
  continuous_snd.update j (cTranslate ((continuous_apply j).comp continuous_snd) continuous_fst)

noncomputable def exchange (X : Oracle) : Label ≃ₜ Label := by
  classical
  exact { Equiv.swap (Label.mk X) (Label.mk zeroBits) with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

theorem exchange_self (X : Oracle) : exchange X ⟨X⟩ = ⟨zeroBits⟩ := by
  classical
  exact Equiv.swap_apply_left _ _

noncomputable def switchRow (j : ℕ) (X : Oracle) : Space ≃ₜ Space :=
  (move j X).prodCongr (changeAt j (exchange X))

theorem switch_spec {j : ℕ} {X : Oracle} {w : Space} (hx : w.2 j = ⟨X⟩) :
    label j (switchRow j X w) = zeroBits ∧ other (switchRow j X w) = other w := by
  have hz : label j (switchRow j X w) = zeroBits := by
    change (Function.update w.2 j (exchange X (w.2 j)) j).val = _
    rw [Function.update_self, hx, exchange_self]
  refine ⟨hz, ?_⟩
  funext i
  by_cases h : i = j
  · subst i
    have hj : (switchRow j X w).1 j = translate (w.1 j) X := Function.update_self _ _ _
    have hl : label j w = X := congrArg Label.val hx
    simp only [other, hz, hj, hl, translate, plus_zero]
  · have ha : (switchRow j X w).1 i = w.1 i := Function.update_of_ne h _ _
    have hb : (switchRow j X w).2 i = w.2 i := Function.update_of_ne h _ _
    simp only [other, label, ha, hb]

/-- Descent along the projection. The labels need no countable basis. -/
theorem descend {V : Set Rows} {Q : Set Labels} (hv : IsOpen V)
    (hq : IsOpen Q) (hne : Q.Nonempty) {s : Set Rows} (hs : MeasurableSet s)
    (h : ∀ᶠ w in residual Space, w ∈ V ×ˢ Q → w.1 ∈ s) :
    ∀ᶠ u in residual Rows, u ∈ V → u ∈ s := by
  by_contra hn
  obtain ⟨U, ho, hu, sub, hg⟩ := localize hs.compl.baireMeasurableSet hv
    (by simpa only [Set.notMem_compl_iff] using hn)
  have hk := (tendsto_residual_of_isOpenMap (continuous_fst (Y := Labels))
    isOpenMap_fst).eventually hg
  obtain ⟨w, ⟨hw, hq'⟩, hw₁, hw₂⟩ := hit (h.and hk) (ho.prod hq) (hu.prod hne)
  exact hw₂ hw (hw₁ ⟨sub hw, hq'⟩)

def compares (F : Rows → Rows) (j : ℕ) (X : Oracle) (u : Rows) (Y : Oracle) : Prop :=
  TestMeet (F u j) (F (move j X u) j) (deg Y)

theorem mCompares {Ω : Type} [MeasurableSpace Ω] {F : Rows → Rows} (hf : Measurable F)
    (j : ℕ) {x y : Ω → Oracle} {u : Ω → Rows}
    (hx : Measurable x) (hu : Measurable u) (hy : Measurable y) :
    MeasurableSet {w | compares F j (x w) (u w) (y w)} := by
  have h : Measurable fun w => move j (x w) (u w) := by
    simpa only [Function.comp_def] using (continuous_move j).measurable.comp (hx.prodMk hu)
  exact mTestMeet (a := fun w => F (u w) j) (b := fun w => F (move j (x w) (u w)) j)
    ((measurable_pi_apply j).comp (hf.comp hu))
    ((measurable_pi_apply j).comp (hf.comp h)) hy

theorem compare_at {p : Oracle → Oracle} {F K : Rows → Rows} {w : Space}
    {X : Oracle} {j : ℕ} (hx : w.2 j = ⟨X⟩)
    (h : Tests p F K w) (h' : Tests p F K (switchRow j X w)) :
    compares F j X w.1 (p X) := by
  obtain ⟨hz, he⟩ := switch_spec hx
  have h₁ := (h j).1
  have h₂ := (h' j).2 hz
  rw [he] at h₂
  have hl : label j w = X := congrArg Label.val hx
  rw [hl] at h₁
  unfold compares TestMeet
  have eq : (switchRow j X w).1 = move j X w.1 := rfl
  rw [eq] at h₂
  have j₁ := map_join (π := OrderIso.refl Degree)
    (A := (F w.1 j).1) (A' := (F w.1 j).1) rfl h₂.1
  have j₂ := map_join (π := OrderIso.refl Degree)
    (A := (F w.1 j).2) (A' := (F w.1 j).2) rfl h₂.2
  rw [j₁, j₂]
  exact h₁

/-- A fixed Borel map, row and open set work for **every** X. The exceptional
meager set of lists may depend on X. -/
theorem compare_all {π : Degree ≃o Degree} {g : Family} (h : Covers π g)
    {p : Oracle → Oracle} (hp : InducedBy π p) :
    ∃ F : Rows → Rows, Measurable F ∧ ∃ j, ∃ V : Set Rows, IsOpen V ∧ V.Nonempty ∧
      ∀ X, ∀ᶠ u in residual Rows, u ∈ V → compares F j X u (p X) := by
  obtain ⟨F, K, hf, O, P, ho, ho', hp₁, hp₂, ht⟩ := fixed_tests h hp
  obtain ⟨V, hv, hv', vo, m, hm⟩ := free_region ho ho'
  obtain ⟨Q, hq, ⟨s, hs⟩, qp, n, hn⟩ := free_region hp₁ hp₂
  let j := max m n
  refine ⟨F, hf, j, V, hv, hv', fun X => ?_⟩
  let R : Set Labels := Q ∩ {t | t j = ⟨X⟩}
  have hr : IsOpen R := hq.inter
    ((isOpen_discrete ({Label.mk X} : Set Label)).preimage (continuous_apply (A := fun _ : ℕ => Label) j))
  have hr' : R.Nonempty := ⟨_, hn j (le_max_right _ _) s hs ⟨X⟩, Function.update_self _ _ _⟩
  refine descend hv hr hr' (s := {u | compares F j X u (p X)})
    (mCompares hf j measurable_const measurable_id measurable_const) ?_
  have hs' := (tendsto_residual_of_isOpenMap (switchRow j X).continuous
    (switchRow j X).isOpenMap).eventually ht
  filter_upwards [ht, hs'] with w hw hw' hmem
  have hvw := hmem.1
  obtain ⟨hqw, hx⟩ := hmem.2
  exact compare_at hx (hw ⟨vo hvw, qp hqw⟩) (hw'
    ⟨vo (hm j (le_max_left _ _) w.1 hvw _), qp (hn j (le_max_right _ _) w.2 hqw _)⟩)

end BttRep
