module

public import TwoTermWeylLawLean.TriangleFrame

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Triangle

variable {d : ℕ} {Ω : Set (V d)} {r s : Frame d} {e J : V d}

/-- Move A by f times its tangential velocity and hold B fixed. This
chooses the incoming variation by inverting just the reflection at A. -/
theorem Rich.fix_B (hr : Rich Ω r) (h : Ray Ω r) (hΩ : Domain Ω)
    (he : ⟪normal Ω r.A,e⟫ = 0) :
    ∃ s, Jacobi Ω r s ∧ s.A = r.f • e ∧ s.u = -e ∧ s.B = 0 ∧
      s.w = -(mirror (normal Ω r.B) e) := by
  let a := r.f • e
  let b := mirror (normal Ω r.A) (-e + impulse Ω r.A r.v a)
  obtain ⟨s,j,ha,hv⟩ := hr a b (by rw [show a = r.f • e from rfl,real_inner_smul_right,he,mul_zero])
  have hu : s.u = -e := by
    rw [j.turnA,hv,ha]
    unfold b
    rw [mirror_twice (normal_self hΩ h.wallA),add_sub_cancel_right]
  have hb : s.B = 0 := by
    apply inner_zero_of_collinear h.posB.ne' j.wallB (a := s.f)
    rw [j.ab,ha,hu,smul_neg,← add_assoc]
    simp [a]
  refine ⟨s,j,ha,hu,hb,?_⟩
  rw [j.turnB,hb,hu,map_neg]
  simp [impulse]

/-- The transverse component at C is determined by the fixed-B
variation and the triangle alone. No curvature at B or C occurs. -/
theorem Jacobi.at_C (j : Jacobi Ω r s) (h : Ray Ω r) (hΩ : Domain Ω)
    (hb : s.B = 0) (hw : s.w = -(mirror (normal Ω r.B) e))
    (he : e + e = r.u + r.v) (hJ : ⟪J,r.v⟫ = 0) :
    ⟪J,s.C⟫ = r.g * ⟪J,e⟫ := by
  have hp := twice_transverse (normal_self hΩ h.wallB) (normal_self hΩ h.wallC)
    h.turnB.symm h.turnC.symm h.posf h.posh h.closes he hJ
  have hc := congrArg (mirror (normal Ω r.C)) j.bc
  rw [mirror_fix j.wallC,hb,zero_add,hw,map_add,map_smul,map_smul,map_neg,← h.turnC] at hc
  rw [hc,inner_add_right,real_inner_smul_right,real_inner_smul_right,hJ,
    inner_neg_right,hp]
  ring

theorem Jacobi.at_A (j : Jacobi Ω r s) (h : Ray Ω r) (hΩ : Domain Ω)
    (ha : s.A = r.f • e) (hu : s.u = -e)
    (he : ⟪normal Ω r.A,e⟫ = 0) :
    ⟪s.v,e⟫ = -⟪e,e⟫ + 2 * r.cosine Ω * r.f * shape Ω r.A e := by
  have heq := congrArg (fun y => ⟪y,e⟫) j.turnA
  rw [hu,ha,inner_neg_left,inner_sub_left,mirror_self (normal_self hΩ h.wallA),
    mirror_fix he,impulse,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    he,map_smul,real_inner_smul_left] at heq
  unfold Frame.cosine shape
  linarith

theorem Jacobi.fixed_projection (j : Jacobi Ω r s) (h : Ray Ω r) (hΩ : Domain Ω)
    (ha : s.A = r.f • e) (hu : s.u = -e)
    (hb : s.B = 0) (hw : s.w = -(mirror (normal Ω r.B) e))
    (he : e = r.side Ω) :
    r.h * (2 * r.cosine Ω * r.f * r.sq * shape Ω r.A e - r.cosine Ω ^ 2 * ⟪e,e⟫) =
      (r.f - r.g) * (r.cosine Ω ^ 2 * ⟪e,e⟫) := by
  obtain ⟨hor,hs,hev,heu,hsq⟩ := tang_identities (normal_self hΩ h.wallA) h.turnA he
  change r.sq = ⟪e,e⟫ + r.cosine Ω ^ 2 at hsq
  let J := r.sq • e - ⟪e,e⟫ • r.v
  have hJ : ⟪J,r.v⟫ = 0 := by
    rw [show J = _ from rfl,inner_sub_left,real_inner_smul_left,real_inner_smul_left,hev]
    unfold Frame.sq
    ring
  have hJe : ⟪J,e⟫ = r.cosine Ω ^ 2 * ⟪e,e⟫ := by
    unfold J
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm e r.v,hev,hsq]
    ring
  have hvc : ⟪s.v,r.v⟫ = -⟪e,e⟫ := by rw [← j.speedU,hu,inner_neg_left,heu]
  have hJv : ⟪J,s.v⟫ =
      2 * r.cosine Ω * r.f * r.sq * shape Ω r.A e - r.cosine Ω ^ 2 * ⟪e,e⟫ := by
    unfold J
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm s.v e,real_inner_comm s.v r.v,hvc,j.at_A h hΩ ha hu hor,hsq]
    ring
  have ht := congrArg (fun y => ⟪J,y⟫) j.ca
  rw [ha,real_inner_smul_right,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,hJ,hJv,j.at_C h hΩ hb hw hs hJ,hJe] at ht
  linarith

end Triangle
end Weyl
