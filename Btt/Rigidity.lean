module

public import Btt.Basic
public import Btt.Interference

@[expose] public section

namespace Btt

/-- The remaining existence problem. H and K are normalized to total maps by
fixing prefixes. Only H needs an order bound, and K needs to be computable
only on the two templates used below. -/
structure Decoder (π : Degree ≃o Degree) where
  H : Real → Real
  K : Real → Real
  plan : Schedule H K
  code : Schedule.Encoding plan.n
  positions : Computable plan.n
  blocks : Computable plan.block
  templates : ∀ b : Bool, Computable (K (code.put (fun _ => b)))
  recovers : ∀ X s, H (K (code.put X)) (plan.n s) = code.put X (plan.n s)
  upper : ∀ B, deg (H B) ≤ π (deg B)

namespace Decoder

variable {π : Degree ≃o Degree} (d : Decoder π)

/-- One oracle wire suffices for block copying. -/
theorem copy_le (X : Real) : deg (d.plan.copy d.code X) ≤ deg X := by
  apply deg_le.mpr
  refine ⟨_, .mux (.query d.blocks) (.const (d.templates true)) (.const (d.templates false)), ?_⟩
  funext i
  change cond (X (d.plan.block i)) _ _ = d.K (d.code.put (fun _ => X (d.plan.block i))) i
  cases X (d.plan.block i) <;> rfl

theorem inflationary (w : Decoder π) (x : Degree) : x ≤ π x := by
  induction x using Quotient.inductionOn with
  | _ X =>
    have h : deg X ≤ deg (w.H (w.plan.copy w.code X)) :=
      deg_le.mpr ⟨_, .query w.positions, funext (w.plan.decode w.code w.recovers X)⟩
    exact h.trans ((w.upper _).trans (π.monotone (w.copy_le X)))

end Decoder

/-- Conditional reduction of rigidity to constructing the decoders.
The decoder construction remains to be proved. -/
theorem rigidity_of_decoders (π : Degree ≃o Degree)
    (forward : Decoder π) (backward : Decoder π.symm) (x : Degree) : π x = x := by
  apply le_antisymm _ (forward.inflationary x)
  simpa using backward.inflationary (π x)

end Btt
