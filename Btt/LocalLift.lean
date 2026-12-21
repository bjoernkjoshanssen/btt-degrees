module
public import Btt.Triple
public import Btt.GenericBound

/-! Construct a bounded-dependence local lift from a representative
continuous on a generic domain. -/
@[expose] public section
namespace Btt

theorem patch_degree (l : ℕ) (p x : Real) : deg (patch l p x) = deg x := by
  apply le_antisymm ((patch_circuit l p).le x)
  have back := (patch_circuit l x).le (patch l p x)
  have e : patch l x (patch l p x) = x := by funext i; by_cases h : i < l <;> simp [patch,h]
  rwa [e] at back

theorem image_join_le (π : Degree ≃o Degree) {x y : Real} {a : Degree}
    (hx : π (deg x) ≤ a) (hy : π (deg y) ≤ a) : π (deg (join x y)) ≤ a := by
  have x' : deg x ≤ π.symm a := by simpa using π.symm.monotone hx
  have y' : deg y ≤ π.symm a := by simpa using π.symm.monotone hy
  simpa using π.monotone (join_le x' y')

structure Representative (π : Degree ≃o Degree) where
  f : Real → Real
  D : Real → Prop
  gen : Generic D
  cont : Relative D f
  correct : ∀ x, D x → deg (f x) = π (deg x)

namespace Representative
variable {π : Degree ≃o Degree} (r : Representative π)

theorem rectangle :
    ∃ (n : ℕ) (a b c : Real) (A : Real → Real), Circuit A ∧
    ∀ x y z, r.D (patch n a x) → r.D (patch n b y) → r.D (patch n c z) →
      r.D (patch n (masked a b c) (masked x y z)) →
      r.f (patch n (masked a b c) (masked x y z)) =
        A (join (join (r.f (patch n a x)) (r.f (patch n b y))) (r.f (patch n c z))) := by
  let E := fun t => r.D (one t) ∧ r.D (two t) ∧ r.D (three t) ∧ r.D (mix t)
  have ge : Generic E := (one_open.pull r.gen).and ((two_open.pull r.gen).and
    ((three_open.pull r.gen).and (mix_open.pull r.gen)))
  have red (t) (ht : E t) : deg (r.f (mix t)) ≤
      deg (join (join (r.f (one t)) (r.f (two t))) (r.f (three t))) := by
    rw [r.correct _ ht.2.2.2]
    apply (π.monotone (masked_le _ _ _)).trans
    apply image_join_le
    · apply image_join_le
      · rw [← r.correct _ ht.1]
        exact (left_le_join _ _).trans (left_le_join _ _)
      · rw [← r.correct _ ht.2.1]
        exact (right_le_join _ _).trans (left_le_join _ _)
    · rw [← r.correct _ ht.2.2.1]
      exact right_le_join _ _
  obtain ⟨n,t,A,ca,eq⟩ := uniform ge
    (r.cont.pre mix_open.fin (fun _ h => h.2.2.2))
    (((r.cont.pre one_open.fin (fun _ (h : E _) => h.1)).pair
      (r.cont.pre two_open.fin (fun _ h => h.2.1))).pair
      (r.cont.pre three_open.fin (fun _ h => h.2.2.1))) red
  refine ⟨n,one t,two t,three t,A,ca,?_⟩
  intro x y z hx hy hz hm
  let w := join (join (patch n (one t) x) (patch n (two t) y)) (patch n (three t) z)
  have h1 : one w = patch n (one t) x := by simp [one,w]
  have h2 : two w = patch n (two t) y := by simp [two,w]
  have h3 : three w = patch n (three t) z := by simp [three,w]
  have h4 : mix w = patch n (mix t) (masked x y z) := by
    unfold mix
    rw [h1,h2,h3]
    funext i
    by_cases h : i < n <;> simp [patch,masked,h]
  have e (u v) : Agree n u (patch n u v) := fun i hi => by simp [patch,hi]
  have ht : Agree n t w := by
    have h := AgreementJoin (AgreementJoin (e (one t) x) (e (two t) y)) (e (three t) z)
    simpa [one,two,three,w] using h
  have hw : E w := by
    unfold E
    rw [h1,h2,h3,h4]
    exact ⟨hx,hy,hz,hm⟩
  have result := eq w hw ht
  rw [h1,h2,h3,h4] at result
  exact result


include r in
theorem localLift : Nonempty (LocalLift π) := by
  obtain ⟨n,a,b,c,A,ca,eq⟩ := r.rectangle
  let p := masked a b c
  let F := fun x => r.f (patch n p x)
  let E := fun x => r.D (patch n p x)
  let D := Core E
  have gd : Generic D := (r.gen.patch n p).core
  have cont : Relative D F := by
    intro j x hx
    obtain ⟨m,h⟩ := r.cont j _ (Core.subset (D := E) hx)
    exact ⟨m,fun y hy e => h _ (Core.subset (D := E) hy) (e.patch n p)⟩
  obtain ⟨d,q,_,hq⟩ := ca.lastQueries
  have info (j) : Nonempty (MaskInfo D (fun x => F x j) (2^d)) := by
    refine ⟨MaskInfo.of_dense_tests (r.gen.patch n c).dense (cont j)
      (fun x => r.f (patch n c x))
      (fun u v w => A (join (join (r.f (patch n a u)) (r.f (patch n b v))) w) j)
      (q j) (hq j).1 (fun _ _ _ _ h => (hq j).2 _ _ _ h) ?_⟩
    intro x y hx hy u v m
    obtain ⟨v',hv,ev⟩ := (r.gen.patch n b).dense v m
    have g (z : Real) : Generic fun w => D (masked w v' z) :=
      gd.translate (fun i => v' i && z i)
    obtain ⟨u',⟨hu,dx,dy⟩,eu⟩ := ((r.gen.patch n a).and ((g x).and (g y))).dense u m
    exact ⟨u',v',fun i hi => ⟨(eu i hi).symm,(ev i hi).symm⟩,dx,dy,
      congrFun (eq _ _ _ hu hv hx (Core.subset (D := E) dx)) j,
      congrFun (eq _ _ _ hu hv hy (Core.subset (D := E) dy)) j⟩
  obtain ⟨G,ext,loc⟩ := extend_local (F := F) gd.dense
    (fun _ y hx => Core.stable hx y) cont (fun j => Classical.choice (info j))
  refine ⟨⟨G,2^d,loc,gd.mono ?_⟩⟩
  intro x hx
  rw [ext x hx]
  exact (r.correct _ (Core.subset (D := E) hx)).trans (congrArg π (patch_degree n p x))

end Representative
end Btt
