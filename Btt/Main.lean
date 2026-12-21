module
public import Btt.BorelRigidity
public import Btt.Represented

/-! From Borel representatives to rigidity of the bounded truth-table degrees. -/
public section

namespace Btt
open Filter Topology

theorem generic_of_residual {D : Set Real} (h : D ∈ residual Real) :
    Generic (fun x => x ∈ D) := by
  obtain ⟨S, sub, g, d⟩ := mem_residual.mp h
  obtain ⟨U, ho, rfl⟩ := isGδ_iff_eq_iInter_nat.mp g
  refine ⟨fun i x => x ∈ U i, ?_, fun x hx => sub (Set.mem_iInter.mpr hx)⟩
  intro i n x
  have op : IsOpen {y : Real | Agree n x y} := by
    have eq : {y : Real | Agree n x y} =
        ⋂ j ∈ Finset.range n, {y : Real | y j = x j} := by
      ext y
      simp [Agree, eq_comm]
    rw [eq]
    exact isOpen_biInter_finset fun j _ =>
      (isOpen_discrete ({x j} : Set Bool)).preimage (show Continuous (fun y : Real => y j) from continuous_apply j)
  obtain ⟨y, hy, sy⟩ := d.inter_open_nonempty _ op ⟨x, fun _ _ => rfl⟩
  obtain ⟨k, hk⟩ := BttRep.exists_cyl_subset (ho i) (Set.mem_iInter.mp sy i)
  exact ⟨max n k, y, le_max_left _ _, hy, fun z hz =>
    hk (fun j hj => (hz j (lt_of_lt_of_le hj (le_max_right _ _))).symm)⟩

/-- Make every bit fiber relatively open simultaneously by restricting
to a common residual set. -/
theorem representative_exists (π : Degree ≃o Degree) : Nonempty (Representative π) := by
  obtain ⟨f, hf, correct⟩ := BttRep.inducedByBorel π
  have meas (j : ℕ) (b : Bool) : MeasurableSet {x | f x j = b} :=
    (measurable_pi_apply j |>.comp hf) (measurableSet_singleton b)
  choose U ho he using fun j b => (meas j b).residualEq_isOpen
  let D := {x : Real | ∀ j b, f x j = b ↔ x ∈ U j b}
  have hd : D ∈ residual Real :=
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun b =>
      Filter.eventuallyEqSet_iff.mp (he j b)
  refine ⟨⟨f, (· ∈ D), generic_of_residual hd, ?_, fun x _ => correct x⟩⟩
  intro j x hx
  obtain ⟨k, hk⟩ := BttRep.exists_cyl_subset (ho j (f x j)) ((hx j _).mp rfl)
  exact ⟨k, fun y hy h => ((hy j _).mpr (hk fun i hi => (h i hi).symm)).symm⟩

/-- Every order automorphism of the bounded truth-table degrees is the identity. -/
theorem rigidity (π : Degree ≃o Degree) : π = OrderIso.refl Degree := by
  obtain ⟨r⟩ := representative_exists π
  obtain ⟨s⟩ := representative_exists π.symm
  exact OrderIso.ext (funext (rigidity_of_representatives π r s))

end Btt
