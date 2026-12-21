module
/- Adapted for bounded truth tables from tt-auto, RequestProject/TT/CategoryQuantifier.lean.
   Apache-2.0. See third_party/tt-auto for license and attribution. -/

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas

/-!
# Quantification over a Baire space

The set of parameters whose Borel section is meager in a fixed open set is
Borel. Only the space we quantify over needs a countable basis in the proof.
-/

public section

open Filter Topology TopologicalSpace

namespace BttRep

variable {Y : Type} [TopologicalSpace Y]

theorem hit [BaireSpace Y] {P : Y → Prop} (h : ∀ᶠ y in residual Y, P y)
    {V : Set Y} (ho : IsOpen V) (hne : V.Nonempty) : ∃ y ∈ V, P y :=
  (dense_of_mem_residual h).inter_open_nonempty V ho hne

/-- A set with the Baire property that is nonmeager on V is comeager
on a nonempty open subset of V. -/
theorem localize {s V : Set Y} (hs : BaireMeasurableSet s) (ho : IsOpen V)
    (hn : ¬ ∀ᶠ y in residual Y, y ∈ V → y ∉ s) :
    ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ ∀ᶠ y in residual Y, y ∈ W → y ∈ s := by
  obtain ⟨U, hu, he⟩ := hs.residualEq_isOpen
  rw [Filter.eventuallyEqSet_iff] at he
  refine ⟨V ∩ U, ho.inter hu, ?_, Set.inter_subset_left, ?_⟩
  · by_contra hempty
    apply hn
    filter_upwards [he] with y hy hv hs'
    exact hempty ⟨y, hv, hy.mp hs'⟩
  · filter_upwards [he] with y hy hw
    exact hy.mpr hw.2

variable {X : Type} [BaireSpace Y] [MeasurableSpace X]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

@[expose] def small (s : Set (X × Y)) (V : Set Y) : Set X :=
  {x | ∀ᶠ y in residual Y, y ∈ V → (x, y) ∉ s}

theorem small_compl {s : Set (X × Y)} (hs : MeasurableSet s) {V : Set Y} (ho : IsOpen V) :
    small sᶜ V = (⋃ W : {W : countableBasis Y // W.val ⊆ V}, small s W.val.val)ᶜ := by
  ext x
  rw [Set.mem_compl_iff, Set.mem_iUnion]
  constructor
  · rintro h ⟨W, hw⟩
    obtain ⟨y, hy, h₁, h₂⟩ := hit (Filter.Eventually.and h hw)
      (isOpen_of_mem_countableBasis W.val.property) (nonempty_of_mem_countableBasis W.val.property)
    exact h₁ (W.property hy) (h₂ hy)
  · intro hn
    by_contra h
    have hm : MeasurableSet {y | (x, y) ∈ sᶜ} := hs.compl.preimage measurable_prodMk_left
    obtain ⟨U, hu, ⟨y, hy⟩, hv, hg⟩ := localize hm.baireMeasurableSet ho h
    obtain ⟨W, hw, _, hsub⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy hu
    apply hn
    exact ⟨⟨⟨W, hw⟩, hsub.trans hv⟩, hg.mono fun _ ha hb => ha (hsub hb)⟩

variable [TopologicalSpace X] [BorelSpace X] [BorelSpace (X × Y)]

theorem measurable_small {s : Set (X × Y)} (hs : MeasurableSet s) :
    ∀ V : Set Y, IsOpen V → MeasurableSet (small s V) := by
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hu =>
    intro V hv
    have eq : small U V = (Prod.fst '' (U ∩ Prod.snd ⁻¹' V))ᶜ := by
      ext x
      constructor
      · rintro h ⟨⟨z, y⟩, ⟨hy, hvy⟩, rfl⟩
        obtain ⟨t, ⟨ht, hvt⟩, hk⟩ := hit h
          ((hu.preimage (continuous_const.prodMk continuous_id)).inter hv) ⟨y, hy, hvy⟩
        exact hk hvt ht
      · intro h
        change ∀ᶠ y in residual Y, y ∈ V → (x, y) ∉ U
        refine Eventually.of_forall ?_
        exact fun y hy hU => h ⟨(x, y), ⟨hU, hy⟩, rfl⟩
    rw [eq]
    exact (isOpenMap_fst _ (hu.inter (hv.preimage continuous_snd))).measurableSet.compl
  | compl s hs ih =>
    intro V hv
    rw [small_compl hs hv]
    exact (MeasurableSet.iUnion fun W => ih _ (isOpen_of_mem_countableBasis W.val.property)).compl
  | iUnion f _ _ ih =>
    intro V hv
    have eq : small (⋃ i, f i) V = ⋂ i, small (f i) V := by
      ext x
      simp only [small, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, not_exists]
      rw [← eventually_countable_forall]
      exact eventually_congr (Eventually.of_forall fun _ => forall_comm)
    rw [eq]
    exact MeasurableSet.iInter fun i => ih i _ hv

end BttRep
