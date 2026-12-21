module

public import Btt.Spacing

/-! Construct a decoder from normalized local maps, computable use bounds
and a bounded family of mask tests. -/

@[expose] public section
namespace Btt

/-- Copy X to a strictly increasing computable sequence with zero background.
The left inverse is obtained by least search. -/
theorem encoding_exists {n : ℕ → ℕ} (cn : Computable n) (sn : StrictMono n) :
    ∃ e : Schedule.Encoding n, (∀ X, Computable X → Computable (e.put X)) ∧
      ∀ X i, i < n 0 → e.put X i = false := by
  obtain ⟨b,cb,above,below⟩ := locate (Computable.succ.comp cn)
    (fun i => Nat.lt_succ_of_le (sn.id_le i))
  let put (X : Real) (i : ℕ) := cond (decide (n (b i) = i)) (X (b i)) false
  have sel (X : Real) (s) : put X (n s) = X s := by
    have h : b (n s) = s := le_antisymm (below _ s (Nat.lt_succ_self _))
      (sn.le_iff_le.mp (Nat.le_of_lt_succ (above _)))
    simp [put,h]
  refine ⟨⟨put,sel,?_⟩,?_,?_⟩
  · intro i h X Y
    simp [put,h]
  · intro X hX
    exact Computable.cond (Primrec.eq.decide.to_comp.comp (cn.comp cb) Computable.id)
      (hX.comp cb) (Computable.const false)
  · intro X i hi
    have h := ne_of_gt (lt_of_lt_of_le hi (sn.monotone (Nat.zero_le (b i))))
    simp [put,h]

theorem Circuit.computable_output {f : Real → Real} (hf : Circuit f)
    {x : Real} (hx : Computable x) : Computable (f x) := by
  induction hf with
  | const h => exact h
  | query h => exact hx.comp h
  | mux _ _ _ a b c => exact Computable.cond a b c

theorem computable_iff_le_all (x : Real) : Computable x ↔ ∀ a : Degree, deg x ≤ a := by
  constructor
  · intro hx a
    induction a using Quotient.inductionOn with
    | _ y => exact deg_le.mpr ⟨_,.const hx,rfl⟩
  · intro h
    obtain ⟨f,hf,rfl⟩ := deg_le.mp (h (deg (fun _ => false)))
    exact hf.computable_output (Computable.const false)

theorem preserves_computable {π : Degree ≃o Degree} {F : Real → Real}
    (upper : ∀ x, deg (F x) ≤ π (deg x)) {x : Real} (hx : Computable x) :
    Computable (F x) := by
  apply (computable_iff_le_all _).mpr
  intro a
  apply (upper x).trans
  simpa using π.monotone ((computable_iff_le_all x).mp hx (π.symm a))

/-- A strict use bound may grow with the output index. -/
def Use (F : Real → Real) (u : ℕ → ℕ) : Prop :=
  ∀ j, Reads F j (fun i => i < u j)

/-- The normalized input to the effective part of the proof.
Only the tail of the composite must be correct on the zero-prefix cylinder. -/
structure LocalData (π : Degree ≃o Degree) where
  H : Real → Real
  K : Real → Real
  start : ℕ
  left : ∀ Y : Real, (∀ i, i < start → Y i = false) →
    ∀ j, start ≤ j → H (K Y) j = Y j
  upper : ∀ B, deg (H B) ≤ π (deg B)
  inverseUpper : ∀ Y, deg (K Y) ≤ π.symm (deg Y)
  u : ℕ → ℕ
  v : ℕ → ℕ
  cu : Computable u
  cv : Computable v
  useH : Use H u
  useK : Use K v
  T : ℕ → List ℕ
  ct : Computable T
  d : ℕ
  bound : ∀ i, (T i).length ≤ d
  test : MaskTest H K (fun j a => a ∈ T j)

theorem LocalData.decoder {π : Degree ≃o Degree} (w : LocalData π) :
    Nonempty (Decoder π) := by
  obtain ⟨n,b,cn,cb,sn,large,avoid,outer,inner⟩ :=
    spaced w.ct w.d w.bound w.cu w.cv w.start
  obtain ⟨e,ce,zero⟩ := encoding_exists cn sn
  let plan := Schedule.ofMaskTest w.test n b (fun i => List.range (w.u i))
    (fun i => List.range (w.v i))
    (fun j x y h => w.useH j x y fun i hi => h i (List.mem_range.mpr hi))
    (fun j x y h => w.useK j x y fun i hi => h i (List.mem_range.mpr hi))
    avoid (fun s i h => outer s i (List.mem_range.mp h))
    (fun i t h => inner i t (List.mem_range.mp h))
  exact ⟨⟨w.H,w.K,plan,e,cn,cb,
    fun bit => preserves_computable w.inverseUpper (ce _ (Computable.const bit)),
    fun X s => w.left _ (fun i hi => zero X i (lt_of_lt_of_le hi (large 0))) _ (large s),
    w.upper⟩⟩

theorem rigidity_of_localData (π : Degree ≃o Degree)
    (f : LocalData π) (g : LocalData π.symm) (x : Degree) : π x = x := by
  obtain ⟨a⟩ := f.decoder
  obtain ⟨b⟩ := g.decoder
  exact rigidity_of_decoders π a b x

end Btt
