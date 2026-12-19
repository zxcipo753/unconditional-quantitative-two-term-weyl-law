module
public import TwoTermWeylLawLean.R6Scales
public import TwoTermWeylLawLean.R6Exhaust
public import TwoTermWeylLawLean.R6SquareSum

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


open Windows
variable {T r : ℕ → ℝ}

theorem rises_test (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    {w : V d → ℝ} (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Ω) (c : Cut)
    (ht : ∀ n, 1 ≤ T n) (hr : Summable fun n => (r n)^2) :
    Rises (dx Ω) (tested S w c T r) 0 := by
  obtain ⟨hi,hh⟩ := summable_test hΩ h hw hs c ht hr
  exact square_rises hi hh

theorem ae_samples (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (c : Cut)
    (ht : ∀ n, 1 ≤ T n) (hr : Summable fun n => (r n)^2) :
    ∀ᵐ x ∂dx Ω, Summable (fun n => (residual S c (T n) x / (T n)^(d-1) * r n)^2) := by
  obtain ⟨w,hw,he⟩ := exhaust hΩ
  have hf (i) : ∀ᵐ x ∂dx Ω, Summable (fun n => (tested S (w i) c T r n x)^2) := by
    obtain ⟨hi,hh⟩ := summable_test hΩ h (hw i).1 (hw i).2 c ht hr
    exact square_ae hi hh
  filter_upwards [ae_all_iff.mpr hf,ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx hx'
  obtain ⟨i,hi⟩ := he x hx'
  simpa only [tested,hi,one_mul] using hx i

theorem ae_integer (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (c : Cut) :
    ∀ᵐ x ∂dx Ω, Tendsto (fun n : ℕ => diagonal S c (n+1) x / ((n:ℝ)+1)^d)
      atTop (𝓝 (a d)) := by
  have hr : Summable fun n : ℕ => (1/((n:ℝ)+1))^2 := by
    have hh := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2))
    simpa only [div_pow,one_pow,Nat.cast_add,Nat.cast_one] using hh
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  filter_upwards [ae_samples hΩ h c (T:=fun n => (n:ℝ)+1) (by intro n; simp) hr] with x hx
  have hl := hx.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hl
  simp only [← Real.norm_eq_abs] at hl
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mpr hl).add_const (a d)
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  dsimp only [residual]
  rw [div_mul_div_comm,← pow_succ,Nat.sub_add_cancel hd]
  field_simp
  ring

end Weyl.Packets
