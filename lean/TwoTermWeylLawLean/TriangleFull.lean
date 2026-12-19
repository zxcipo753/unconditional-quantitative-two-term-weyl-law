module

public import TwoTermWeylLawLean.TriangleChart

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Triangle

open Variation

variable {d : ℕ} {Ω : Set (V d)} {a : Phase d} {F : Phase d → Frame d} {s : Frame d}
  {X : Type} [TopologicalSpace X] {π : X → Phase d} {S : Set X} {x : X}

theorem Vary.jacobi (t : Vary F (π x) a s) (hΩ : Domain Ω) (hx : x ∈ S)
    (h : Full π S x) (he : ∀ᶠ y in 𝓝[S] x, Fits Ω F (π y)) : Jacobi Ω (F (π x)) s := by
  have hr := (he.self_of_nhdsWithin hx).1
  have hA := test_wall hΩ hx h t.A (he.mono fun _ hy => hy.1.wallA)
  have hB := test_wall hΩ hx h t.B (he.mono fun _ hy => hy.1.wallB)
  have hC := test_wall hΩ hx h t.C (he.mono fun _ hy => hy.1.wallC)
  have hu := t.u.same (test_reflect (P := fun z => (F z).A) hΩ hr.wallA t.A t.v) h (he.mono fun _ hy => hy.1.turnA)
  have hw := t.w.same (test_reflect (P := fun z => (F z).B) hΩ hr.wallB t.B t.u) h (he.mono fun _ hy => hy.1.turnB)
  refine ⟨hA,hB,hC,hu,hw,t.B.same (t.A.add (t.f.smul t.u)) h (he.mono fun _ hy => hy.1.ab),
    t.C.same (t.B.add (t.g.smul t.w)) h (he.mono fun _ hy => hy.1.bc),
    t.A.same (t.C.add (t.h.smul t.v)) h (he.mono fun _ hy => hy.1.ca),
    test_speed h t.u t.v (he.mono fun _ hy => (hy.1.velocities hΩ).1),
    test_speed h t.w t.v (he.mono fun _ hy => (hy.1.velocities hΩ).2)⟩

/-- All variations of the first contact along the wall and of the
incoming velocity are realised simultaneously. The initial position
compensates the shift of the incoming line. -/
theorem realize (hΩ : Domain Ω) (hx : x ∈ S) (h : Full π S x)
    (he : ∀ᶠ y in 𝓝[S] x, Fits Ω F (π y)) (hc : Chart F (π x))
    (b c : V d) (hb : ⟪normal Ω (F (π x)).A,b⟫ = 0) :
    ∃ a s, Vary F (π x) a s ∧ Jacobi Ω (F (π x)) s ∧ s.A = b ∧ s.v = c := by
  let r := F (π x)
  let a : Phase d := (b - r.l • c,c)
  obtain ⟨s,t⟩ := hc a
  have j := t.jacobi hΩ hx h he
  have hv : s.v = c := t.v.same (TestD.snd _ a) h (he.mono fun _ hy => hy.2.1)
  refine ⟨a,s,t,j,?_,hv⟩
  have ha := t.A.same ((TestD.fst _ a).add (t.l.smul t.v)) h (he.mono fun _ hy => hy.2.2)
  change s.A = b - r.l • c + (r.l • s.v + s.l • r.v) at ha
  rw [hv,← add_assoc,sub_add_cancel] at ha
  apply sub_eq_zero.mp
  exact inner_zero_of_collinear (he.self_of_nhdsWithin hx).1.posA.ne'
    (by rw [inner_sub_right,j.wallA,hb,sub_zero]) (a := s.l)
    (by rw [ha,add_sub_cancel_left])

theorem full_curvature (hΩ : Domain Ω) (hx : x ∈ S) (h : Full π S x)
    (he : ∀ᶠ y in 𝓝[S] x, Fits Ω F (π y)) (hc : Chart F (π x)) :
    identityAt Ω (F (π x)) := by
  apply curvature hΩ (he.self_of_nhdsWithin hx).1
  intro b c hb
  obtain ⟨_,s,_,hs⟩ := realize hΩ hx h he hc b c hb
  exact ⟨s,hs⟩

theorem Vary.curvature_derivative (t : Vary F (π x) a s) (hΩ : Domain Ω)
    (hr : Ray Ω (F (π x))) (h : Full π S x)
    (he : ∀ᶠ y in 𝓝[S] x, identityAt Ω (F (π y)))
    (ha : s.A = 0) (hv : s.v = normal Ω (F (π x)).A) :
    let r := F (π x)
    (s.total * r.sq ^ 2 + r.total * (2 * r.sq * (2 * r.cosine Ω))) *
        shape Ω r.A (r.side Ω) = 2 * (3 * r.cosine Ω ^ 2) * ⟪r.side Ω,r.side Ω⟫ := by
  have hA := t.A
  have hV := t.v
  rw [ha] at hA
  rw [hv] at hV
  have hn := hA.comp ((normal_C1 hΩ hr.wallA).differentiableAt one_ne_zero)
  rw [map_zero] at hn
  have hc := hV.dot hn
  rw [inner_zero_right,normal_self hΩ hr.wallA,zero_add] at hc
  have hd := hV.sub (hc.smul hn)
  rw [smul_zero,zero_add,one_smul,sub_self] at hd
  have hS : ContDiffAt ℝ 1 (fderiv ℝ (normal Ω)) (F (π x)).A :=
    (smooth_normal hΩ hr.wallA).fderiv_right (by simp)
  have hK := ((hA.comp (hS.differentiableAt one_ne_zero)).apply_map hd).dot hd
  simp only [map_zero,zero_apply,add_zero,inner_zero_left,
    inner_zero_right] at hK
  have hR := hV.dot hV
  rw [real_inner_comm (F (π x)).v (normal Ω (F (π x)).A),← two_mul] at hR
  have hP := (t.f.add t.g).add t.h
  have H := ((hP.mul (hR.pow 2)).mul hK).same
    (((TestD.const _ _ (2 : ℝ)).mul (hc.pow 3)).mul (hd.dot hd)) h he
  simp only [inner_zero_left,inner_zero_right,zero_add,mul_zero,zero_mul,add_zero,mul_one,
    Nat.cast_ofNat,show (2:ℕ)-1 = 1 from rfl,show (3:ℕ)-1 = 2 from rfl,pow_one] at H
  exact H

end Triangle
end Weyl
