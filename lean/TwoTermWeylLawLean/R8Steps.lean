module
public import TwoTermWeylLawLean.R8Stability
public import TwoTermWeylLawLean.Upgrade58.RobinInputs

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def ray : Cut → ℝ → Set ℝ
  | .strict => Ioi
  | .closed => Ici

theorem step_int (c : Cut) (a b μ : ℝ) :
    IntegrableOn ((ray c μ).indicator (fun _ => (1:ℝ))) (Ioc a b) := by
  apply (integrableOn_const (measure_Ioc_lt_top (μ:=volume) (a:=a) (b:=b)).ne).indicator
  cases c
  · exact measurableSet_Ici
  · exact measurableSet_Ioi

theorem step_area (c : Cut) {a b μ : ℝ} (hab : a ≤ b) (hm : μ ≤ b) :
    (∫ x in Ioc a b, (ray c μ).indicator (fun _ => (1:ℝ)) x) =
      (b-μ) - max (a-μ) 0 := by
  have hs : MeasurableSet (ray c μ) := by
    cases c
    · exact measurableSet_Ici
    · exact measurableSet_Ioi
  have he : ray c μ =ᵐ[(volume : Measure ℝ)] Ioi μ := by
    cases c
    · exact Ioi_ae_eq_Ici.symm
    · exact Eventually.of_forall fun _ => Iff.rfl
  have hi : Ioc a b ∩ ray c μ =ᵐ[(volume : Measure ℝ)] Ioc a b ∩ Ioi μ := by
    filter_upwards [he] with x hx
    exact and_congr Iff.rfl hx
  rw [setIntegral_indicator hs,
    setIntegral_congr_set hi,Ioc_inter_Ioi,setIntegral_const,
    Real.volume_real_Ioc_of_le (max_le hab hm),smul_eq_mul,mul_one]
  rcases le_total a μ with h|h
  · rw [sup_eq_right.mpr h,max_eq_right (sub_nonpos.mpr h),sub_zero]
  rw [sup_eq_left.mpr h,max_eq_left (sub_nonneg.mpr h)]
  ring

theorem step_sum (hS : Realization Ω D T S) (c : Cut) (t : ℝ) {x : ℝ}
    (hx : 0 ≤ x) (hxt : x ≤ t^2) :
    count S.μ c 1 (√x) = ∑ i ∈ lowSet hS .closed t,
      (ray c (S.μ i)).indicator (fun _ => (1:ℝ)) x := by
  classical
  have he (i) : i ∈ lowSet hS c (√x) ↔ x ∈ ray c (S.μ i) := by
    rw [lowSet,Set.Finite.mem_toFinset]
    change c.test (S.μ i) ((√x)^2) ↔ _
    rw [Real.sq_sqrt hx]
    cases c <;> rfl
  rw [← low_count hS,← mul_one ((lowSet hS c (√x)).card : ℝ),
    ← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_of_injOn (fun i => i) (fun _ _ _ _ h => h) ?_ ?_ ?_
  · intro i hi
    apply (hS.finite .closed t).mem_toFinset.mpr
    have hh := (he i).mp hi
    change S.μ i ≤ t^2
    cases c
    · exact le_trans (show S.μ i ≤ x from hh) hxt
    · exact le_trans (show S.μ i < x from hh).le hxt
  · intro i _ hi
    exact indicator_of_notMem (fun h => hi ⟨i,(he i).mpr h,rfl⟩) _
  intro i hi
  exact (indicator_of_mem ((he i).mp hi) (fun _ => (1:ℝ))).symm

end Weyl.Riesz
