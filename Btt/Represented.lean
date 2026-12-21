module
public import Btt.EffectiveLift

/-! Second simultaneous uniformization and rigidity with representatives. -/
@[expose] public section
namespace Btt

variable {π : Degree ≃o Degree}

/-- Take V and Y as the independent variables. Then U = V xor G(Y).
Only V needs to remain free for the subsequent mask refinement. -/
theorem recovery_rectangle (f : LocalLift π) (g : LocalLift π.symm) :
    ∃ (l : ℕ) (a b : Real) (A : Real → Real), Circuit A ∧
      ∀ v y, Agree l a v → Agree l b y →
        y = A (join (f.F (plus v (g.F y))) (f.F v)) := by
  have op := shear_open g.finitary
  have gen := ((op.pull f.correct).and (((side_open false).pull f.correct).and
    ((side_open true).pull g.correct)))
  have red : Generic fun w => deg (side true w) ≤
      deg (join (f.F (plus (side false w) (g.F (side true w)))) (f.F (side false w))) := by
    apply gen.mono
    intro w h
    let v := side false w
    let y := side true w
    have he : plus (plus v (g.F y)) v = g.F y := by
      rw [plus_comm v, cancel_plus]
    have le := deg_plus (left_le_join (plus v (g.F y)) v) (right_le_join _ _)
    rw [he] at le
    have e : π (deg (g.F y)) = deg y := by
      rw [show deg (g.F y) = π.symm (deg y) from h.2.2]
      simp
    apply (le_of_eq e.symm).trans
    apply (π.monotone le).trans
    apply image_join_le
    · rw [← h.1]; exact left_le_join _ _
    · rw [← h.2.1]; exact right_le_join _ _
  obtain ⟨l,a,b,A,ca,_,_,_,ha⟩ :=
    refine_pair (F := fun _ y => y) (G := fun v y => join (f.F (plus v (g.F y))) (f.F v))
      (side_open true).fin ((f.finitary.comp op.fin).pair (f.finitary.comp (side_open false).fin))
      red 0 (fun _ => false) (fun _ => false)
  exact ⟨l,a,b,A,ca,ha⟩

/-- The first input to the recovery circuit becomes computable after
freezing a prefix. A further restriction on Y is allowed, since the newly
fixed input bits can be restored by the last wire of the mask test. -/
theorem recover_lifts (f : Lift π) (g : Lift π.symm) : Nonempty (Recovery π) := by
  obtain ⟨l,a,b,A,ca,h⟩ := recovery_rectangle f.toLocalLift g.toLocalLift
  obtain ⟨n,m,p,q,ln,nm,ep,eq,⟨test⟩⟩ :=
    dense_refinement f.toLocalLift g.toLocalLift l a b
  obtain ⟨k,hk⟩ := g.finitary.prefixBound n
  let s := max m k
  let Q := patch s q
  have cq := patch_circuit s q
  have fixed (y) : patch m q (Q y) = Q y :=
    ((agree_patch s q y).weaken (le_max_left _ _)).fixed
  let u := patch n (plus p (g.F q)) (fun _ => false)
  have cu : Computable (f.F u) :=
    preserves_computable f.upper (computable_patch _ _)
  have same (y) : plus (patch n p (g.F (Q y))) (g.F (Q y)) = u := by
    funext i
    by_cases hi : i < n
    · have e := hk i hi q (Q y) ((agree_patch s q y).weaken (le_max_right _ _))
      simp [u,plus,patch,hi,← e]
    · simp [u,plus,patch,hi]
  let C := fun w => test.C (join (side false w) (Q (side true w)))
  have cc : Circuit C := test.circuit.comp ((Circuit.query (bit_comp false)).interleave
    (cq.comp (Circuit.query (bit_comp true))))
  have masks : DenseTest (fun v => f.F (patch n p v)) (fun y => g.F (Q y)) :=
    { valid := test.valid
      dense := test.dense
      P := test.P
      fin := test.fin
      g := test.g
      C := C
      circuit := cc
      eqn := by
        intro z hz w y
        simpa only [C,side_left,side_right,fixed] using test.eqn z hz w (Q y) }
  refine ⟨⟨f,g,patch n p,Q,id,patch_circuit n p,cq,Circuit.query Computable.id,
    f.F u,cu,A,ca,s,?_,masks⟩⟩
  intro y _ j hj
  have ev := ep.trans (agree_patch n p (g.F (Q y))) ln
  have ey := eq.trans (agree_patch s q y) (le_trans ln (le_trans nm (le_max_left _ _)))
  have r := h _ _ ev ey
  rw [same] at r
  exact (congrFun r.symm j).trans (show Q y j = y j from by simp [Q,patch,not_lt.mpr hj])

/-- Rigidity under the sole hypothesis that both directions are represented
on generic domains by relatively continuous maps. -/
theorem rigidity_of_representatives (π : Degree ≃o Degree)
    (r : Representative π) (s : Representative π.symm) (x : Degree) : π x = x := by
  obtain ⟨f⟩ := r.localLift
  obtain ⟨g⟩ := s.localLift
  obtain ⟨F⟩ := effective_lift f g
  obtain ⟨G⟩ := effective_lift g f
  obtain ⟨a⟩ := recover_lifts F G
  obtain ⟨b⟩ := recover_lifts G F
  exact rigidity_of_recovery π a b x

end Btt
