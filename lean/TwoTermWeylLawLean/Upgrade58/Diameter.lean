module

public import TwoTermWeylLawLean.BallDomain
public import TwoTermWeylLawLean.Lift

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace

namespace Weyl.Ball

theorem unit_normal {x : V 3} (hx : ‖x‖ = 1) : normal U x = x := by
  have hn : x ≠ 0 := by intro he; simp [he] at hx
  have hb : x ∈ frontier U := by simp [U,frontier_ball,hx]
  have he : sd U =ᶠ[𝓝 x] fun y => 1 - ‖y‖ := by
    filter_upwards [eventually_ne_nhds hn] with y hy using signed_distance hy
  ext i
  have h : HasLineDerivAt ℝ (fun y : V 3 => 1 - ‖y‖) (-(x i)) x (axis i) := by
    unfold HasLineDerivAt
    simpa [hx] using (norm_along i hn).const_sub 1
  have hd := ((unit_domain.2.2.2.2 x hb).differentiableAt (by simp)).hasFDerivAt
  have hh := (hd.hasLineDerivAt (axis i)).unique (h.congr_of_eventuallyEq he)
  rw [← inner_gradient_left,axis,EuclideanSpace.inner_single_right] at hh
  simpa [normal] using congrArg Neg.neg hh

def diameter (v : Dir 3) : Orbit 3 where
  t i := 2 * i - 1
  u i := if Even i then v.val else -v.val
  y i := -(if Even i then v.val else -v.val)

theorem diameter_regular (v : Dir 3) : Regular U (0,v) (diameter v) := by
  have hv : ‖v.val‖ = 1 := by simp
  refine ⟨mem_ball_self one_pos, by norm_num [diameter], by norm_num [diameter],
    by simp [Orbit.atFlight,diameter], by simp [diameter], ?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [diameter]
    gcongr
  · apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_intCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((b+1)/2))] with i hi
    change b ≤ 2 * (i : ℝ) - 1
    linarith
  · apply Filter.tendsto_atBot.2
    intro b
    have ht : Tendsto (fun i : ℤ => (i : ℝ)) atBot atBot := tendsto_intCast_atBot_iff.2 tendsto_id
    filter_upwards [ht.eventually (eventually_le_atBot ((b+1)/2))] with i hi
    change 2 * (i : ℝ) - 1 ≤ b
    linarith
  intro i
  let o := diameter v
  have hu : ‖o.u i‖ = 1 := by simp [o,diameter]; split <;> simp [hv]
  have hy : o.y i = -o.u i := rfl
  have hn : ‖o.y i‖ = 1 := by rw [hy,norm_neg,hu]
  have hm : o.u (i-1) = o.y i := by
    simp only [o,diameter,Int.even_sub_one]
    by_cases h : Even i <;> simp [h]
  have hp : o.y (i+1) = o.u i := by
    simp only [o,diameter,Int.even_add_one]
    by_cases h : Even i <;> simp [h]
  have hi : ⟪o.u (i-1),normal U (o.y i)⟫ = 1 := by
    rw [hm,unit_normal hn,real_inner_self_eq_norm_sq,hn,one_pow]
  have ht : o.t (i+1) = o.t i + 2 := by simp [o,diameter]; ring
  refine ⟨?_,hu,one_pos.trans_eq hi.symm,?_,?_,?_⟩
  · simpa [U,frontier_ball,mem_sphere] using hn
  · change o.u i = reflect (normal U (o.y i)) (o.u (i-1))
    rw [reflect,hi,hm,unit_normal hn,hy]
    module
  · change o.atFlight i (o.t (i+1)) = o.y (i+1)
    rw [Orbit.atFlight,hy,ht,hp]
    module
  · intro s hs
    change s ∈ Ioo (o.t i) (o.t (i+1)) at hs
    rw [ht] at hs
    change o.atFlight i s ∈ ball 0 1
    have he : o.atFlight i s = (s - o.t i - 1) • o.u i := by
      rw [Orbit.atFlight,hy]; module
    rw [he,mem_ball,dist_zero_right,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [hs.1,hs.2]

theorem diameter_return (v : Dir 3) :
    Generalized U (0,v) univ ((diameter v).curve U) ∧
    (diameter v).curve U 2 = (0,-v.val) ∧ (diameter v).curve U 4 = (0,v.val) := by
  have h := diameter_regular v
  refine ⟨h.generalized unit_domain, ?_, ?_⟩
  · rw [h.curve_open (i := 1) (by norm_num [diameter])]
    norm_num [Orbit.atFlight,diameter]
  · rw [h.curve_open (i := 2) (by norm_num [diameter])]
    norm_num [Orbit.atFlight,diameter]

end Weyl.Ball
