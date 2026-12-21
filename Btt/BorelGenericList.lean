module
/- Adapted for bounded truth tables from tt-auto, RequestProject/TT/GenericList.lean.
   Apache-2.0. See third_party/tt-auto for license and attribution. -/

public import Btt.BorelMask

/-!
# Recovering a generic list from five degrees

Group the list into pairs, then use the same construction on the list shifted
by one entry. Each step uses a countable join of sums and a countable join
of second entries. We only require the recurrence on a comeager set.
-/

@[expose] public section

open Filter Topology

namespace BttRep
open Btt

abbrev Row := Oracle × Oracle
abbrev Rows := ℕ → Row

scoped instance : BorelSpace Rows := Pi.borelSpace (X := fun _ : ℕ => Row)

def pack (f : ℕ → Oracle) : Oracle := fun n => f n.unpair.1 n.unpair.2

theorem col_pack (i : ℕ) (f : ℕ → Oracle) : col i (pack f) = f i := by
  funext n
  simp [col, pack]

theorem col_red (i : ℕ) (f : ℕ → Oracle) : Reduces (f i) (pack f) := by
  exact ⟨_, col_functional i, col_pack _ _⟩

theorem plus_zero (G : Oracle) : plus G zeroBits = G := by funext n; simp [plus, zeroBits]

def sums (u : Rows) : Oracle := pack fun i => plus (u i).1 (u i).2
def seconds (u : Rows) : Oracle := pack fun i => (u i).2

theorem continuous_sums : Continuous sums := by
  unfold sums pack
  exact continuous_pi fun n => (continuous_apply _).comp (continuous_plus.comp (continuous_apply _))

theorem continuous_seconds : Continuous seconds := by
  unfold seconds pack
  exact continuous_pi fun n => (continuous_apply _).comp (continuous_apply _).snd

/-- Vary all the sums, fixing every second entry. -/
def replaceSums (u : Rows) (X : Oracle) : Rows :=
  fun i => (plus (col i X) ((u i).2), (u i).2)

theorem continuous_replaceSums (u : Rows) : Continuous (replaceSums u) := by
  refine continuous_pi fun i => Continuous.prodMk ?_ continuous_const
  exact (continuous_plus_const_right _).comp (continuous_pi fun _ => continuous_apply _)

theorem replaceSums_self (u : Rows) : replaceSums u (sums u) = u := by
  funext i
  simp only [replaceSums, sums, col_pack, cancel_plus]

theorem sums_replaceSums (u : Rows) (X : Oracle) : sums (replaceSums u X) = X := by
  funext n
  simp only [sums, pack, replaceSums, cancel_plus, col, Nat.pair_unpair]

/-- The even steps in the alternating join/meet recurrence. -/
def Steps (u : Rows) : Prop :=
  ∀ i, Meet (deg (Btt.join (u i).1 (sums u))) (deg (seconds u)) (deg (u i).2)

theorem generic_steps : ∀ᶠ u in residual Rows, Steps u := by
  unfold Steps
  refine eventually_countable_forall.mpr fun i => ?_
  refine generic_meet (continuous_join.comp ((continuous_apply i).fst.prodMk continuous_sums))
    continuous_seconds ?_ ?_
  · intro u
    exact ⟨(recover_summand _ _).trans (join_mono (Reduces.refl _)
      (col_red i (fun k => plus (u k).1 (u k).2))), col_red i (fun k => (u k).2)⟩
  · intro u V ho hu
    obtain ⟨X, hV, hX⟩ := perturb (continuous_replaceSums u) ho
      (x := sums u) (by rwa [replaceSums_self])
    refine ⟨replaceSums u X, hV, rfl, ?_⟩
    have hcol : Reduces (col i X) X := by
      simpa only [sums_replaceSums, replaceSums, cancel_plus] using
        (show Reduces (plus (replaceSums u X i).1 (replaceSums u X i).2)
          (sums (replaceSums u X)) from col_red i _)
    rw [sums_replaceSums]
    refine join_reduces ?_ (comp_red hX _)
    exact (plus_reduces_join _ _).trans (join_reduces
      (Reduces.refl _) (hcol.trans (comp_red hX _)))

def shift (u : Rows) : Rows := fun i => ((u i).2, (u (i+1)).1)

theorem continuous_shift : Continuous shift :=
  continuous_pi fun i => (continuous_apply i).snd.prodMk (continuous_apply (i+1)).fst

theorem open_shift : IsOpenMap shift := by
  apply IsOpenMap.of_sections
  intro u
  let s : Rows → Rows := fun v i =>
    (Nat.casesOn i (u 0).1 (fun k => (v k).2), (v i).1)
  refine ⟨s, Continuous.continuousAt ?_, ?_, ?_⟩
  · refine continuous_pi fun i => Continuous.prodMk ?_ (continuous_apply i).fst
    cases i
    · exact continuous_const
    · exact (continuous_apply _).snd
  · funext i
    cases i <;> rfl
  · intro v
    funext i
    rfl

abbrev PairCode := Code × Code
abbrev ListCode := Code × PairCode × PairCode

/-- Run one join/meet step with guesses for the two parameters. -/
def step (m : Row → Oracle) (g : Family) (e : PairCode) (u : Rows) (X : Oracle) : Oracle :=
  m (Btt.join X (g e.1 (sums u)), g e.2 (seconds u))

theorem mStep {m : Row → Oracle} (hm : Measurable m)
    {g : Family} (hg : ∀ e, Measurable (g e)) (e : PairCode)
    {u : Rows → Rows} {X : Rows → Oracle} (hu : Measurable u) (hX : Measurable X) :
    Measurable fun v => step m g e (u v) (X v) :=
  hm.comp ((mJoin hX ((hg e.1).comp (continuous_sums.measurable.comp hu))).prodMk
    ((hg e.2).comp (continuous_seconds.measurable.comp hu)))

theorem step_correct {π : Degree ≃o Degree} {m : Row → Oracle}
    (hs : ∀ A B c, Meet (deg A) (deg B) c → deg (m (A, B)) = c)
    {u : Rows} (hu : Steps u) {g : Family} {e : PairCode}
    (hd : deg (g e.1 (sums u)) = π (deg (sums u)))
    (he : deg (g e.2 (seconds u)) = π (deg (seconds u)))
    (i : ℕ) {X : Oracle} (hx : deg X = π (deg (u i).1)) :
    deg (step m g e u X) = π (deg (u i).2) := by
  apply hs
  rw [map_join hx hd, he]
  exact (hu i).map π

def firsts (m : Row → Oracle) (g : Family) (e : ListCode) (u : Rows) : ℕ → Oracle
  | 0 => g e.1 (u 0).1
  | i+1 => step m g e.2.2 (shift u) (step m g e.2.1 u (firsts m g e u i))

def candidate (m : Row → Oracle) (g : Family) (e : ListCode) (u : Rows) : Rows :=
  fun i => (firsts m g e u i, step m g e.2.1 u (firsts m g e u i))

theorem measurable_candidate {m : Row → Oracle} (hm : Measurable m)
    {g : Family} (hg : ∀ e, Measurable (g e)) (e : ListCode) :
    Measurable (candidate m g e) := by
  have h : ∀ i, Measurable fun u => firsts m g e u i := by
    intro i
    induction i with
    | zero => exact (hg e.1).comp (continuous_apply 0).fst.measurable
    | succ i ih =>
      exact mStep hm hg e.2.2 continuous_shift.measurable (mStep hm hg e.2.1 measurable_id ih)
  exact Measurable.of_eval fun i => (h i).prodMk (mStep hm hg e.2.1 measurable_id (h i))

def Images (π : Degree ≃o Degree) (a b : Row) : Prop :=
  deg b.1 = π (deg a.1) ∧ deg b.2 = π (deg a.2)

/-- A countable family of Borel maps suffices on a generic sequence. We never
assert that the set where a particular guess is correct is measurable. -/
theorem generic_list {π : Degree ≃o Degree} {g : Family} (h : Covers π g) :
    ∃ F : ListCode → Rows → Rows, (∀ e, Measurable (F e)) ∧
      ∀ᶠ u in residual Rows, ∃ e, ∀ i, Images π (u i) (F e u i) := by
  obtain ⟨m, hm, hs⟩ := selector
  refine ⟨candidate m g, measurable_candidate hm h.measurable, ?_⟩
  filter_upwards [generic_steps, (tendsto_residual_of_isOpenMap continuous_shift
    open_shift).eventually generic_steps] with u hu hv
  obtain ⟨a, ha⟩ := h.guess_image (u 0).1
  obtain ⟨d, hd⟩ := h.guess_image (sums u)
  obtain ⟨e, he⟩ := h.guess_image (seconds u)
  obtain ⟨d', hd'⟩ := h.guess_image (sums (shift u))
  obtain ⟨e', he'⟩ := h.guess_image (seconds (shift u))
  let c : ListCode := (a, (d, e), (d', e'))
  have even := step_correct hs hu (g := g) (e := (d, e)) hd he
  have odd := step_correct hs hv (g := g) (e := (d', e')) hd' he'
  have first : ∀ i, deg (firsts m g c u i) = π (deg (u i).1) := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => exact odd i (even i ih)
  exact ⟨c, fun i => ⟨first i, even i (first i)⟩⟩

end BttRep
