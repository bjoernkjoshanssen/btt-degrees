module
public import Btt.DenseTest

/-! Compose the effective bounds and dense tests with the recovery circuit.
All cylinder changes before the local maps are ordinary btt circuits. -/

@[expose] public section
namespace Btt

def EffectiveUse (F : Real → Real) : Prop := ∃ u, Computable u ∧ Use F u

theorem EffectiveUse.comp {F G : Real → Real} (h : EffectiveUse F) (k : EffectiveUse G) :
    EffectiveUse (fun x => F (G x)) := by
  obtain ⟨u,cu,hu⟩ := h
  obtain ⟨v,cv,hv⟩ := k
  refine ⟨_,(envelope_comp cv).comp cu,?_⟩
  intro i x y e
  apply hu i
  intro j hj
  apply hv j
  exact fun a ha => e a (lt_of_lt_of_le ha (envelope_bound hj))

def DenseTest.post {R F J : Real → Real} (h : DenseTest R F) (cj : Circuit J) :
    DenseTest (fun x => J (R x)) F where
  valid := h.valid
  dense := h.dense
  P := h.P
  fin := h.fin
  g := h.g
  C := fun x => J (h.C x)
  circuit := cj.comp h.circuit
  eqn z hz w y := congrArg J (h.eqn z hz w y)

/-- The forward and inverse lifts on fixed cylinders after the use stage.
A separate use witness is allowed for each lift. -/
structure Lift (π : Degree ≃o Degree) extends LocalLift π where
  witness : UseWitness F

theorem Lift.upperWire {π : Degree ≃o Degree} (f : Lift π)
    {p q : Real → Real} (cp : Circuit p) (cq : Circuit q) (x : Real) :
    deg (q (f.F (p x))) ≤ π (deg x) :=
  (cq.le _).trans ((f.upper _).trans (π.monotone (cp.le _)))

theorem Lift.useWire {π : Degree ≃o Degree} (f : Lift π)
    {p q : Real → Real} (cp : Circuit p) (cq : Circuit q) :
    EffectiveUse (fun x => q (f.F (p x))) :=
  EffectiveUse.comp cq.use (EffectiveUse.comp f.witness.computableUse cp.use)

/-- Normalized form of the simultaneous equations on the last rectangle.
The first wire can fold in XOR with a computable base point. The second
and third can fix the inverse lift's input and zero an output prefix.
The recovery circuit takes one fixed computable input and one varying input.
Only the varying input needs a mask equation. -/
structure Recovery (π : Degree ≃o Degree) where
  f : Lift π
  g : Lift π.symm
  p : Real → Real
  q : Real → Real
  r : Real → Real
  cp : Circuit p
  cq : Circuit q
  cr : Circuit r
  a : Real
  ca : Computable a
  D : Real → Real
  cD : Circuit D
  start : ℕ
  left : ∀ Y : Real, (∀ i, i < start → Y i = false) →
    ∀ j, start ≤ j → D (join a (f.F (p (r (g.F (q Y)))))) j = Y j
  masks : DenseTest (fun x => f.F (p x)) (fun y => r (g.F (q y)))

theorem Recovery.localData {π : Degree ≃o Degree} (w : Recovery π) :
    Nonempty (LocalData π) := by
  let J := fun x => w.D (join w.a x)
  have cj : Circuit J := w.cD.comp ((Circuit.const w.ca).interleave
    (Circuit.query Computable.id))
  obtain ⟨u,cu,hu⟩ := w.f.useWire w.cp cj
  obtain ⟨v,cv,hv⟩ := w.g.useWire w.cq w.cr
  obtain ⟨d,T,ct,bound,tests⟩ := (w.masks.post cj).lists
  exact ⟨⟨fun x => J (w.f.F (w.p x)),fun y => w.r (w.g.F (w.q y)),w.start,w.left,w.f.upperWire w.cp cj,w.g.upperWire w.cq w.cr,
    u,v,cu,cv,hu,hv,T,ct,d,bound,tests⟩⟩

theorem rigidity_of_recovery (π : Degree ≃o Degree)
    (f : Recovery π) (g : Recovery π.symm) (x : Degree) : π x = x := by
  obtain ⟨a⟩ := f.localData
  obtain ⟨b⟩ := g.localData
  exact rigidity_of_localData π a b x

end Btt
