module
public import TwoTermWeylLawLean.R8CountIntegral
public import TwoTermWeylLawLean.R6SquareSum

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def sampled (S R : Spectrum d) (c : Cut) (t x : ℝ) :=
  discrepancy S R c (t^2*x) / t^(d-1)

theorem sampled_int (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (c : Cut) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (sampled S R c t) (Ioc 0 1) := by
  have h : IntegrableOn (discrepancy S R c) (Ioc 0 (t^2)) := by
    simpa only [sq,zero_mul] using discrepancy_int hS hR c
      (s:=0) (t:=t) (by nlinarith)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg _)).mpr h
  have he := hi.comp_mul_left (c:=t^2)
  rw [zero_div,div_self (by positivity : t^2 ≠ 0)] at he
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp he).div_const _

theorem sample_bound (hd : 2 ≤ d) {C t : ℝ} (ht : 0 < t) (c : Cut)
    (h : (∫ x in Ioc 0 (t^2), discrepancy S R c x) ≤ C*t^d) :
    (∫ x in Ioc (0:ℝ) 1, sampled S R c t x) ≤ C/t := by
  unfold sampled
  rw [integral_div,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left _ (by positivity : t^2 ≠ 0),
    mul_zero,mul_one,intervalIntegral.integral_of_le (sq_nonneg _),smul_eq_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (t^2)⁻¹)) (by positivity : 0 ≤ t^(d-1))).trans_eq ?_
  rw [show t^d = t^(d-1)*t by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp

theorem sample_sum (hΩ : Domain Ω) (hD : MeasurableSet D)
    (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (c : Cut) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hl : Tendsto r atTop atTop)
    (hs : Summable fun i => (r i)⁻¹) :
    Summable fun i => ∫ x in Ioc (0:ℝ) 1, sampled S R c (r i) x := by
  obtain ⟨C,_,h⟩ := count_integral hΩ hD ht hu hS hR
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left (C*‖T-U‖)) ?_
  filter_upwards [hl.eventually h] with i hi
  have hn : ∀ x, 0 ≤ sampled S R c (r i) x :=
    fun _ => div_nonneg (abs_nonneg _) (pow_nonneg (hr i).le _)
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg hn),← div_eq_mul_inv]
  apply sample_bound hΩ.1 (hr i)
  simpa only [zero_pow (by decide : 2 ≠ 0)] using hi c 0 (by nlinarith [sq_nonneg (r i)])

end Weyl.Riesz
