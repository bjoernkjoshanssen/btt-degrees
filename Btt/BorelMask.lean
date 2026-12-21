module
/- Adapted for bounded truth tables from tt-auto, RequestProject/TT/Mask.lean.
   Apache-2.0. See third_party/tt-auto for license and attribution. -/

public import Btt.BorelGenericMeet
public import Btt.BorelCategoryQuantifier

/-!
# Coding arbitrary reals by selecting columns

For a generic array G, every subjoin computes exactly the columns it includes,
even when the set of included columns depends on G. Compactness is essential
for the simultaneous quantifier over selectors. Pulling the coding relation
back by an order automorphism then gives countably many Borel candidates.
-/

@[expose] public section

open Filter Topology

namespace BttRep
open Btt

def col (i : ℕ) (X : Oracle) : Oracle := fun n => X (Nat.pair i n)

/-- Keep precisely the columns selected by Y, filling the others with zeros. -/
def mask (G Y : Oracle) : Oracle := fun n => G n && Y n.unpair.1

theorem mask_functional : Circuit fun Z => mask ((side false) Z) ((side true) Z) := by
  have h := Circuit.mux (.query (bit_comp false))
    (.query ((bit_comp true).comp (Computable.fst.comp Computable.unpair)))
    (.const (Computable.const false))
  unfold mask side
  simpa using h

theorem mask_red (G Y : Oracle) : Reduces (mask G Y) (Btt.join G Y) := by
  refine ⟨_, mask_functional, ?_⟩
  simp only [side_left, side_right]

theorem continuous_mask : Continuous fun p : Oracle × Oracle => mask p.1 p.2 := by
  simpa only [Function.comp_def, side_left, side_right] using
    mask_functional.continuous.comp continuous_join

theorem col_functional (i : ℕ) : Circuit (col i) := by
  exact .query ((Primrec₂.natPair.comp (Primrec.const i) Primrec.id).to_comp)

def bad (i : ℕ) (e : Code) : Set Oracle :=
  {G | ∃ Y, Y i = false ∧ e.val (mask G Y) = col i G}

/-- The selector ranges over a compact space. Thus even the existential
failure of a single requirement is closed. -/
theorem closed_bad (i : ℕ) (e : Code) : IsClosed (bad i e) := by
  let S := {p : Oracle × Oracle | p.2 i = false ∧ e.val (mask p.1 p.2) = col i p.1}
  have hs : IsClosed S :=
    (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).inter
      (isClosed_eq (e.property.continuous.comp continuous_mask)
        ((col_functional i).continuous.comp continuous_fst))
  have eq : bad i e = Prod.fst '' S := by
    ext G
    exact ⟨fun ⟨Y, h⟩ => ⟨(G, Y), h, rfl⟩, fun ⟨⟨_, Y⟩, h, rfl⟩ => ⟨Y, h⟩⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hs

theorem computable_of_zero_tail {X : Oracle} (k : ℕ) (h : ∀ n ≥ k, X n = false) :
    Computable X := by
  exact (computable_patch X k).of_eq fun n => by
    by_cases hn : n < k
    · simp [patch, hn]
    · simp [patch, hn, h n (Nat.le_of_not_lt hn)]

def dropF (k : ℕ) (x : Oracle) : Oracle := fun n => x (n+k)

/-- In any cylinder, make column i noncomputable and every other column
zero beyond the given prefix. Every mask omitting i is then computable. -/
theorem dense_good (i : ℕ) (e : Code) : Dense (bad i e)ᶜ := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨A, ha⟩
  obtain ⟨k, hk⟩ := exists_cyl_subset ho ha
  have hn : ∃ X : Oracle, ¬ Computable X := by
    obtain ⟨X, hx⟩ := (generic_escape (deg zeroBits)).exists_point
    exact ⟨X, fun h => hx ((computable_iff_le_all X).mp h _)⟩
  obtain ⟨X, hx⟩ := hn
  let G : Oracle := fun n => if n < k then A n else
    if n.unpair.1 = i then X (n.unpair.2 - k) else false
  have hcol : dropF k (col i G) = X := by
    funext n
    have hle : k ≤ Nat.pair i (n+k) := (Nat.le_add_left _ _).trans (Nat.right_le_pair _ _)
    simp [dropF, col, G, Nat.not_lt.mpr hle]
  refine ⟨G, hk (fun n hn => ite_eq_left hn), ?_⟩
  rintro ⟨Y, hy, he⟩
  have hc : Computable (mask G Y) := by
    apply computable_of_zero_tail k
    intro n hn
    by_cases ht : n.unpair.1 = i <;> simp [mask, G, Nat.not_lt.mpr hn, ht, hy]
  apply hx
  rw [← hcol, ← he]
  exact (e.property.computable_output hc).comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const k))

/-- Uniform in the selector, including selectors chosen after seeing G. -/
theorem independent_columns :
    ∃ G : Oracle, ∀ Y i, Reduces (col i G) (mask G Y) ↔ Y i = true := by
  have hg : ∀ᶠ G in residual Oracle, ∀ i e, G ∉ bad i e :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun e =>
      residual_of_dense_open (closed_bad i e).isOpen_compl (dense_good i e)
  obtain ⟨G, _, hG⟩ := hit hg isOpen_univ Set.univ_nonempty
  refine ⟨G, fun Y i => ⟨?_, ?_⟩⟩
  · rintro ⟨Φ, hΦ, he⟩
    cases hy : Y i with
    | false => exact (hG i ⟨Φ, hΦ⟩ ⟨Y, hy, he⟩).elim
    | true => rfl
  · intro hy
    refine ⟨_, col_functional i, ?_⟩
    funext n
    simp [col, mask, hy]

/-- Read the set of degrees on a fixed list which lie below W. -/
noncomputable def readBelow (A : ℕ → Oracle) (W : Oracle) : Oracle := by
  classical
  exact fun i => decide (Reduces (A i) W)

theorem readBelow_iff (A : ℕ → Oracle) (W : Oracle) (i : ℕ) :
    readBelow A W i = true ↔ deg (A i) ≤ deg W := by
  classical
  simp [readBelow, deg_le]

theorem measurable_readBelow (A : ℕ → Oracle) : Measurable (readBelow A) := by
  refine Measurable.of_eval fun i => measurable_to_bool ?_
  have hs : MeasurableSet {W | Reduces (A i) W} := mRed measurable_const measurable_id
  convert hs using 1
  ext W
  exact readBelow_iff A W i

abbrev Family := Code → Oracle → Oracle

/-- For each input at least one Borel candidate gives the correct degree.
No assertion is made here about the complexity of choosing that candidate. -/
structure Covers (π : Degree ≃o Degree) (g : Family) : Prop where
  measurable : ∀ e, Measurable (g e)
  guess_image : ∀ X, ∃ e, deg (g e X) = π (deg X)

/-- Pull back the array and the individual column degrees. For every Y of
degree π[X], the pullback of the masked array has a representative W below
B ⊕ X. Reading the pulled-back columns below W recovers Y bit for bit. -/
theorem exists_cover (π : Degree ≃o Degree) : ∃ g, Covers π g := by
  obtain ⟨G, hG⟩ := independent_columns
  obtain ⟨B, hB⟩ := deg_surjective (π.symm (deg G))
  choose A hA using fun i => deg_surjective (π.symm (deg (col i G)))
  refine ⟨fun e X => readBelow A (e.val (Btt.join B X)), ?_, ?_⟩
  · intro e
    exact (measurable_readBelow A).comp (e.property.continuous.measurable.comp
      (mJoin measurable_const measurable_id))
  · intro X
    obtain ⟨Y, hY⟩ := deg_surjective (π (deg X))
    obtain ⟨W, hW⟩ := deg_surjective (π.symm (deg (mask G Y)))
    have hx : deg X = π.symm (deg Y) := by rw [hY, OrderIso.symm_apply_apply]
    have hw : deg W ≤ deg (Btt.join B X) := by
      rw [hW, map_join hB hx, π.symm.le_iff_le]
      exact mask_red G Y
    have eq : readBelow A W = Y := by
      funext i
      rw [Bool.eq_iff_iff, readBelow_iff, hA, hW, π.symm.le_iff_le, deg_le, hG]
    obtain ⟨Φ, hΦ, he⟩ := deg_le.mp hw
    refine ⟨⟨Φ, hΦ⟩, ?_⟩
    change deg (readBelow A (Φ (Btt.join B X))) = _
    rw [he, eq, hY]

end BttRep
