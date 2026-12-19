module
public import TwoTermWeylLawLean.R9Column
public import TwoTermWeylLawLean.R9Screen
public import TwoTermWeylLawLean.R6Natural

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

variable {L : ℝ}
open Upgrade58.NonlocalRobinTraceNorm in
theorem charge (hΩ : Domain Ω) (hk : Continuous k) (hw : Screen Ω k w r L)
    {f : Func d} (hf : MemLp f 2 (dx Ω)) :
    let M := fun b : V d → ℝ => mass Ω (fun x => (b x:ℂ)*f x)
    M w ≤ mass Ω f ∧ mass Ω f - M w ≤ 4*M k ∧
      ∑ i, M (Upgrade58.NonlocalRobinTraceNorm.slope w i) ≤ d*(L*r)^2*M k := by
  intro M
  have hd : ∀ᵐ x ∂dx Ω, x ∈ closure Ω :=
    (ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun _ hx => subset_closure hx
  have hi {b : V d → ℝ} (hb : Continuous b) := (scale_mem hf hb hΩ hd).norm.integrable_sq
  have hiw := hi hw.smooth.continuous
  have hik := hi hk
  refine ⟨integral_mono hiw hf.norm.integrable_sq (fun x => ?_),?_,?_⟩
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hw.bounded x)) 2
  · unfold M mass
    rw [← integral_sub hf.norm.integrable_sq hiw,← integral_const_mul]
    refine integral_mono (hf.norm.integrable_sq.sub hiw) (hik.const_mul _) fun x => ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_right (hw.loss x) (sq_nonneg ‖f x‖)]
  · have he (i : Fin d) : M (Upgrade58.NonlocalRobinTraceNorm.slope w i) ≤ (L*r)^2*M k := by
      unfold M mass
      rw [← integral_const_mul]
      refine integral_mono (hi (slope_cont hw.smooth i)) (hik.const_mul _) fun x => ?_
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hw.cost i x) 2
      rw [sq_abs,mul_pow,mul_pow] at h
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => he i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

theorem normalized (h : BasisFor Ω D 0 S) (i : ℕ) :
    mass Ω (S.φ i).f = 1 ∧ 0 ≤ S.μ i := by
  have hp := h.2.1 i i
  rw [ite_eq_left rfl] at hp
  have he := (h.1 i).2.2 _ (h.1 i).1
  rw [hp,mul_one] at he
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero,
    Windows.pair_self_real,← Complex.ofReal_sum,Complex.ofReal_inj] at he
  rw [Windows.pair_self_real,Complex.ofReal_eq_one] at hp
  exact ⟨hp,he ▸ Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _⟩

theorem charge_one (hΩ : Domain Ω) (hk : Continuous k) (hw : Screen Ω k w r L) :
    (∫ x, w x^2 ∂dx Ω) ≤ vol Ω ∧
    vol Ω - (∫ x, w x^2 ∂dx Ω) ≤ 4*(∫ x, k x^2 ∂dx Ω) ∧
    ∑ i, (∫ x, (Upgrade58.NonlocalRobinTraceNorm.slope w i x)^2 ∂dx Ω) ≤
      d*(L*r)^2*(∫ x, k x^2 ∂dx Ω) := by
  have := finite_dx hΩ.2.2.2.1
  simpa [mass,dx,vol,sq_abs,Measure.real] using
    charge hΩ hk hw (memLp_const (μ:=dx Ω) (1:ℂ))

end Weyl.Riesz
