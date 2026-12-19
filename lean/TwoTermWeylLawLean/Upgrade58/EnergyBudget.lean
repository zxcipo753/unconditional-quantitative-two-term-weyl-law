module
public import TwoTermWeylLawLean.Upgrade58.CutEnergy
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem energy_budget (hΩ : Domain Ω) {μ r L : ℝ} {u : Field d}
    (hu : ScalarMode Ω D 0 μ u) (hr : 1 ≤ r) (hμ : μ ≤ r^2)
    {k w : V d → ℝ} (hk : Continuous k) (hw : ContDiff ℝ ∞ w)
    (hle : ∀ x, |w x| ≤ k x) (hs : ∀ i x, |slope w i x| ≤ L*r*k x) :
    ‖liftData (scaled hΩ hw hu.1).1‖^2 ≤ (2+d*L^2)*r^2*mass Ω (scaleField k u).f := by
  have hd : ∀ᵐ x ∂dx Ω, x ∈ closure Ω :=
    (ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun _ hx => subset_closure hx
  have aux {f : V d → ℝ} {B : ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ B*k x) :
      mass Ω (scaleField f u).f ≤ B^2*mass Ω (scaleField k u).f := by
    rw [mass,mass,← integral_const_mul]
    refine integral_mono (scale_mem hu.1.1.1 hf hΩ hd).norm.integrable_sq
      ((scale_mem hu.1.1.1 hk hΩ hd).norm.integrable_sq.const_mul _) fun x => ?_
    dsimp only [scaleField]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    have h := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
    rw [sq_abs,mul_pow] at h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  let m := mass Ω (scaleField k u).f
  have hm : 0 ≤ mass Ω (scaleField w u).f := integral_nonneg fun _ => sq_nonneg _
  have h₁ : mass Ω (scaleField w u).f ≤ m := by
    simpa using aux (B:=1) hw.continuous (by simpa using hle)
  rw [localized_energy hΩ hw hu]
  refine (add_le_add (mul_le_mul (show μ+1 ≤ 2*r^2 by nlinarith) h₁ hm (by positivity))
    (Finset.sum_le_sum fun i _ => aux (slope_cont hw i) (hs i))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp [m]
  ring

end Weyl.Upgrade58.NonlocalRobinTraceNorm

