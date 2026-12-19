module

public import TwoTermWeylLawLean.TriangleOptics

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Triangle

variable {d : ℕ} {v u w N M K e J : V d} {f g h : ℝ}

/-- Squared-speed form of the triangle identity for the angle at A. -/
theorem chord_sum (hu : u = mirror N v) (hw : ⟪w,w⟫ = ⟪v,v⟫)
    (hn : ⟪N,N⟫ = 1) (hc : f • u + g • w + h • v = 0) :
    (f+h-g) * (f+g+h) * ⟪v,v⟫ = 4 * f * h * ⟪v,N⟫ ^ 2 := by
  have he : f • u + h • v = -(g • w) := by
    rw [eq_neg_iff_add_eq_zero,add_right_comm,hc]
  have hi := congrArg (fun x => ⟪x,x⟫) he
  have huv : ⟪u,v⟫ = ⟪v,v⟫ - 2 * ⟪v,N⟫ ^ 2 := by
    rw [hu]
    change ⟪reflect N v,v⟫ = _
    rw [reflect,inner_sub_left,real_inner_smul_left,real_inner_comm v N]
    ring
  have huu : ⟪u,u⟫ = ⟪v,v⟫ := by rw [hu,mirror_pair hn]
  simp only [inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,neg_neg,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm u v,huu,huv,hw] at hi
  linear_combination hi

/-- Normal incidence is impossible for a triangle with three nontrivial turns. -/
theorem not_normal (hu : u = mirror N v) (hw : ⟪w,w⟫ = ⟪v,v⟫)
    (hv : v ≠ 0) (hg : 0 < g)
    (hc : f • u + g • w + h • v = 0) (hb : u ≠ w) (hk : w ≠ v) :
    tang N v ≠ 0 := by
  intro hz
  have he : u = -v := by
    have ht := sub_eq_zero.mp hz
    rw [hu]
    change reflect N v = _
    rw [reflect,mul_smul,two_smul,← ht]
    abel
  rw [he] at hc
  have hgw : g • w = (f-h) • v := by
    calc
      _ = (f • -v + g • w + h • v) + (f-h) • v := by module
      _ = _ := by rw [hc,zero_add]
  have hp : ∀ x, ⟪x,v⟫ = 0 → ⟪x,w⟫ = 0 := by
    intro x hx
    have heq := congrArg (fun y => ⟪x,y⟫) hgw
    rw [real_inner_smul_right,real_inner_smul_right,hx,mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left hg.ne'
  have hnorm : ‖w‖ = ‖v‖ := by
    simp only [real_inner_self_eq_norm_sq] at hw
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hw
  exact (Variation.line_sign hv hnorm hp).elim hk (fun hh => hb (he.trans hh.symm))

theorem tang_identities (hn : ⟪N,N⟫ = 1) (hu : u = mirror N v) (he : e = tang N v) :
    ⟪N,e⟫ = 0 ∧ e + e = u + v ∧ ⟪e,v⟫ = ⟪e,e⟫ ∧ ⟪e,u⟫ = ⟪e,e⟫ ∧
      ⟪v,v⟫ = ⟪e,e⟫ + ⟪v,N⟫ ^ 2 := by
  have hor : ⟪e,N⟫ = 0 := by rw [he,tang_orthogonal hn]
  have hev : ⟪e,v⟫ = ⟪e,e⟫ := by
    nth_rw 2 [show e = v - ⟪v,N⟫ • N from he]
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm e N,hor,mul_zero,sub_zero,
      real_inner_comm v e]
  refine ⟨by rw [real_inner_comm,hor],?_,hev,?_,?_⟩
  · rw [he,hu]
    change tang N v + tang N v = reflect N v + v
    unfold tang reflect
    module
  · rw [hu,← mirror_self hn,mirror_fix (show ⟪N,e⟫ = 0 by rw [real_inner_comm,hor]),hev]
  · rw [← hev,he,tang,inner_sub_left,real_inner_smul_left,real_inner_comm v N]
    ring

end Triangle
end Weyl
