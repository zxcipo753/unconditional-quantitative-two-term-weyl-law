module

public import TwoTermWeylLawLean.ReturnOrder

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Triangle

/-! Three reflections in arbitrary dimension. Work with arbitrary speed.
Only a single variation in the plane of the chords is needed. -/

variable {d : ℕ} {v u w N M K e J : V d} {f g h : ℝ}

def mirror (N : V d) : V d →ₗ[ℝ] V d where
  toFun := reflect N
  map_add' x y := by simp only [reflect,inner_add_left]; module
  map_smul' r x := by simp only [reflect,real_inner_smul_left,RingHom.id_apply]; module

theorem mirror_fix (he : ⟪N,e⟫ = 0) : mirror N e = e := by
  change reflect N e = e
  rw [reflect,real_inner_comm,he,mul_zero,zero_smul,sub_zero]

theorem mirror_twice (hn : ⟪N,N⟫ = 1) (v : V d) :
    mirror N (mirror N v) = v := reflect_involutive hn v

theorem mirror_pair (hn : ⟪N,N⟫ = 1) (v w : V d) :
    ⟪mirror N v,mirror N w⟫ = ⟪v,w⟫ := by
  change ⟪reflect N v,reflect N w⟫ = _
  simp only [reflect,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm N w,hn]
  ring

theorem mirror_self (hn : ⟪N,N⟫ = 1) (v w : V d) :
    ⟪mirror N v,w⟫ = ⟪v,mirror N w⟫ := by
  simpa only [mirror_twice hn] using mirror_pair hn v (mirror N w)

theorem inner_zero_of_collinear (hm : ⟪u,M⟫ ≠ 0) (ha : ⟪M,e⟫ = 0)
    {a : ℝ} (he : e = a • u) : e = 0 := by
  rw [he,real_inner_smul_right,real_inner_comm] at ha
  rw [he,(mul_eq_zero.mp ha).resolve_right hm,zero_smul]

/-- A variation transverse to the incident ray and in the triangle plane
is reversed after the three reflections. The statement only tests the
two later mirrors against J, orthogonal to v. -/
theorem twice_transverse (hm : ⟪M,M⟫ = 1) (hk : ⟪K,K⟫ = 1)
    (hb : mirror M u = w) (hc : mirror K w = v)
    (hf : 0 < f) (hh : 0 < h)
    (hclose : f • u + g • w + h • v = 0)
    (he : e + e = u + v) (hJ : ⟪J,v⟫ = 0) :
    ⟪J,mirror K (mirror M e)⟫ = -⟪J,e⟫ := by
  have hmw : mirror M w = u := by rw [← hb,mirror_twice hm]
  have hkv : mirror K v = w := by rw [← hc,mirror_twice hk]
  have aux (T : V d →ₗ[ℝ] V d) :
      f * ⟪J,T u⟫ + g * ⟪J,T w⟫ + h * ⟪J,T v⟫ = 0 := by
    have ht := congrArg (fun y => ⟪J,T y⟫) hclose
    simpa only [map_add,map_smul,map_zero,inner_add_right,real_inner_smul_right,
      inner_zero_right] using ht
  have h₁ := aux (LinearMap.id : V d →ₗ[ℝ] V d)
  simp only [LinearMap.id_apply,hJ] at h₁
  have h₂ := aux (mirror K)
  rw [hc,hkv,hJ] at h₂
  have h₃ := aux ((mirror K).comp (mirror M))
  simp only [LinearMap.comp_apply,hb,hmw,hc,hJ] at h₃
  have hw : ⟪J,mirror K u⟫ = -(h / f) * ⟪J,w⟫ := by
    field_simp
    linarith
  have hx : ⟪J,mirror K (mirror M v)⟫ = -⟪J,u⟫ := by
    rw [hw] at h₃
    field_simp at h₃
    apply mul_left_cancel₀ (show h * f ≠ 0 by positivity)
    linear_combination h₃ + h * h₁
  have hp := congrArg (fun y => ⟪J,mirror K (mirror M y)⟫) he
  have hq := congrArg (fun y => ⟪J,y⟫) he
  simp only [map_add,inner_add_right,hb,hc,hJ,hx] at hp hq
  linarith

end Triangle
end Weyl
