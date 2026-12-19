module

public import TwoTermWeylLawLean.CollarLoss

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Charge

open Impact Collar

variable {d : ℕ} {Ω : Set (V d)} {o : Orbit d} {z : State d} {r C : ℝ} {M : ℝ≥0∞}

/-- Positive cosine of the angle with the outer normal on arrival. -/
def alpha (Ω : Set (V d)) (o : Orbit d) (i : ℤ) := ⟪o.u (i-1),normal Ω (o.y i)⟫

theorem alpha_range (hΩ : Domain Ω) (h : Regular Ω z o) (i : ℤ) :
    alpha Ω o i ∈ Ioc 0 1 := by
  refine ⟨h.incidence i,?_⟩
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by
    rw [h.speed,normal_norm hΩ (h.hit _),mul_one]))

theorem reflected_cosine (h : Regular Ω z o) (i : ℤ) :
    ⟪normal Ω (o.y i),o.u i⟫ = -alpha Ω o i := by
  rw [h.turn,reflect,inner_sub_right,real_inner_smul_right,h.unitNormal,real_inner_comm,alpha]
  ring

theorem hit_values (ho : IsOpen Ω) (h : Regular Ω z o) (i : ℤ) :
    sd Ω (flow Ω (o.t i) z).1 = 0 ∧ incidence Ω (flow Ω (o.t i) z) = alpha Ω o i := by
  have hi : o.t i ∈ Icc (o.t i) (o.t (i+1)) := ⟨le_rfl,(h.mono (by omega)).le⟩
  rw [flight_position ho h hi,flight_incidence ho h hi,Orbit.atFlight,sub_self,zero_smul,
    add_zero,sd_boundary (h.hit i),reflected_cosine h,abs_neg,abs_of_pos (show 0 < alpha Ω o i from
      h.incidence i)]
  exact ⟨rfl,rfl⟩

theorem short_chord (hΩ : Domain Ω) (h : Regular Ω z o) (hb : Bounds Ω r C M)
    (i : ℤ) (hs : o.t (i+1) - o.t i ≤ r) :
    alpha Ω o i + alpha Ω o (i+1) ≤ C * (o.t (i+1) - o.t i) := by
  have ho := hΩ.2.2.1
  have hl := h.mono (show i < i+1 by omega)
  have hn : ‖normal Ω (o.y (i+1)) - normal Ω (o.y i)‖ ≤ C * (o.t (i+1) - o.t i) := by
    have hh : o.atFlight i (o.t i) = o.y i := by simp [Orbit.atFlight]
    rw [← h.endpt i,← hh]
    apply on_flight (normal Ω) o i hl.le
    intro t ht
    have hd : sd Ω (flow Ω t z).1 ≤ r := by
      linarith [distance_growth ho h ht.1,(hit_values ho h i).1,ht.2]
    rw [← flight_position ho h ht]
    have hb' := (hb.smooth _ (flow_closure ho h _) hd).2
    refine ⟨hb'.1,((fderiv ℝ (normal Ω) _).le_opNorm _).trans ?_⟩
    rw [h.speed,mul_one]
    exact hb'.2
  have hi := (le_abs_self _).trans
    (abs_real_inner_le_norm (normal Ω (o.y (i+1)) - normal Ω (o.y i)) (o.u i))
  rw [inner_sub_left,reflected_cosine h i,h.speed,mul_one,
    show ⟪normal Ω (o.y (i+1)),o.u i⟫ = alpha Ω o (i+1) by
      rw [alpha,add_sub_cancel_right,real_inner_comm]] at hi
  linarith

theorem spacing (hΩ : Domain Ω) (hb : Bounds Ω r C M) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ z o, Regular Ω z o → ∀ i : ℤ,
      o.t i + c * alpha Ω o i ≤ o.t (i+1) := by
  let c := min 1 (min r C⁻¹)
  have hc := hb.positive
  have hc' : 0 < c := lt_min one_pos (lt_min hb.radius (by positivity))
  refine ⟨c,hc',min_le_left _ _,?_⟩
  intro z o h i
  have hh := alpha_range hΩ h i
  by_cases hs : o.t (i+1) - o.t i ≤ r
  · have h₁ : c ≤ C⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hh.1.le
    have h₃ : C⁻¹ * alpha Ω o i ≤ o.t (i+1) - o.t i :=
      (inv_mul_le_iff₀ hc).mpr (by linarith [short_chord hΩ h hb i hs,(alpha_range hΩ h (i+1)).1])
    linarith
  have h₁ : c ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  linarith [mul_le_of_le_one_right hc'.le hh.2]

end Charge
end Weyl
