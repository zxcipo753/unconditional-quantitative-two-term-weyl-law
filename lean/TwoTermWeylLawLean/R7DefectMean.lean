module
public import TwoTermWeylLawLean.R7MeanControl
public import TwoTermWeylLawLean.R6Defect

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

theorem moderate_control (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) {g : ℝ → V d → ℝ} (hg : Moderate g) :
    Controlled (fun c t ξ => g t ξ * defect h φ c t ξ) := by
  obtain ⟨C,hC,hc⟩ := squared_tail hΩ h hp hs
  obtain ⟨hcont,B,hB,hb⟩ := hg
  refine ⟨B*C*|shellConstant d|,by positivity,fun c t ht => ?_⟩
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨hi,he⟩ := radial hd (radius_le ht) ht
  have hm (ξ : V d) : |g t ξ * defect h φ c t ξ| ≤ B*C*t * kernel d (radius t) ‖ξ‖ := by
    rw [abs_mul]
    refine (mul_le_mul (hb t ht ξ) (hc c t ht ξ) (abs_nonneg _) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (kernel_cancel (radius t) ‖ξ‖ d) (by positivity : 0 ≤ B*C*t))
    ring
  have hj := hi.const_mul (B*C*t)
  have hf : Integrable (fun ξ => g t ξ * defect h φ c t ξ) :=
    hj.mono' ((hcont t).aestronglyMeasurable.mul (defect_energy hΩ h hp c ht).1.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hm ξ)
  refine ⟨hf,abs_integral_le_integral_abs.trans ((integral_mono hf.abs hj hm).trans ?_)⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B*C*t)).trans ?_
  have hz : t^d = t^(d-1)*t := by rw [← pow_succ,Nat.sub_add_cancel hd]
  rw [hz,show B*C*t*(shellConstant d*t^(d-1)) = B*C*shellConstant d*(t^(d-1)*t) by ring]
  gcongr
  exact le_abs_self _

theorem raw_control (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    Controlled (density h φ) := by
  have hm : Moderate (d:=d) (fun _ _ => 1) := by
    refine ⟨fun _ => continuous_const,1,zero_le_one,fun t ht ξ => ?_⟩
    simp only [abs_one,one_mul]
    exact one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ (by simp))
  obtain ⟨C,hC,hc⟩ := moderate_control hΩ h hp hs hm
  simp only [one_mul] at hc
  refine ⟨C+|a d * mass Ω φ|,by positivity,fun c t ht => ?_⟩
  obtain ⟨hi,he⟩ := hc c t ht
  obtain ⟨hj,hf⟩ := flat_integral (lt_of_lt_of_le (by decide) hΩ.1) (mass Ω φ) ht
  have hk := (density_energy hΩ h hp c t).1
  unfold defect at he
  rw [integral_sub hk hj,hf] at he
  refine ⟨hk,?_⟩
  have ht' := zero_lt_one.trans_le ht
  rw [add_mul]
  have hx := (abs_add_le _ _).trans (add_le_add he (le_refl |a d * mass Ω φ * t^d|))
  rwa [sub_add_cancel,abs_mul (a d * mass Ω φ),abs_of_pos (pow_pos ht' d)] at hx

end Weyl.Packets
