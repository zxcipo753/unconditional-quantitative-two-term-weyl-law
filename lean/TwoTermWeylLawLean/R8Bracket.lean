module
public import TwoTermWeylLawLean.R8SampleSeries

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem count_mono (hS : Realization Ω D T S) (c : Cut) {s t : ℝ} (h : s^2 ≤ t^2) :
    count S.μ c 1 s ≤ count S.μ c 1 t := by
  rw [← low_count hS,← low_count hS]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  have hi' := (hS.finite c s).mem_toFinset.mp hi
  apply (hS.finite c t).mem_toFinset.mpr
  cases c
  · exact le_trans hi' h
  · exact lt_of_lt_of_le hi' h

theorem brackets (hS : Realization Ω D T S) (c : Cut) {s t : ℝ} (h : s^2 ≤ t^2) :
    (t^2-s^2)*count S.μ c 1 s ≤ total hS t - total hS s ∧
    total hS t - total hS s ≤ (t^2-s^2)*count S.μ c 1 t := by
  obtain ⟨hi,he⟩ := primitive hS c h
  have hf (r) : (∫ _ in Ioc (s^2) (t^2), count S.μ c 1 r) =
      (t^2-s^2)*count S.μ c 1 r := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le h,smul_eq_mul]
  rw [← he,← hf,← hf]
  constructor
  · refine integral_mono_ae (integrableOn_const measure_Ioc_lt_top.ne) hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact count_mono hS c (t:=√x) (by rw [Real.sq_sqrt ((sq_nonneg s).trans hx.1.le)]; exact hx.1.le)
  refine integral_mono_ae hi (integrableOn_const measure_Ioc_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact count_mono hS c (s:=√x) (by rw [Real.sq_sqrt ((sq_nonneg s).trans hx.1.le)]; exact hx.2)

def shiftError (hS : Realization Ω D T S) (hR : Realization Ω D U R) (s t : ℝ) :=
  total hR t - total hS t - (total hR s - total hS s)

theorem bracket_gap (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (c : Cut) {s t : ℝ} (h : s^2 ≤ t^2) :
    (t^2-s^2)*(count R.μ c 1 s - count S.μ c 1 t) ≤ shiftError hS hR s t ∧
    shiftError hS hR s t ≤ (t^2-s^2)*(count R.μ c 1 t - count S.μ c 1 s) := by
  obtain ⟨ha,hb⟩ := brackets hS c h
  obtain ⟨hc,hd⟩ := brackets hR c h
  unfold shiftError
  constructor <;> linarith

end Weyl.Riesz
