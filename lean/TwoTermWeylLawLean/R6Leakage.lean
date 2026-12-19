module
public import TwoTermWeylLawLean.R6Global

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}


def leakage (h : BasisFor Ω D σ S) (c : Cut) (t : ℝ) :=
  ∫ ξ, |defect h 1 c t ξ|

theorem signed (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (c : Cut) {t : ℝ} (ht : 1 ≤ t) :
    (∫ ξ, defect h 1 c t ξ) = count S.μ c 1 t - a d * vol Ω * t^d := by
  obtain ⟨hi,he⟩ := density_energy hΩ h (φ:=1) contDiff_const c t
  obtain ⟨hj,hf⟩ := flat_integral (lt_of_lt_of_le (by decide) hΩ.1) (mass Ω 1) ht
  unfold defect
  rw [integral_sub hi hj,he,hf]
  simp only [Pi.one_apply,norm_one,one_pow,one_mul,trace_count h,mass]
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def,dx,Measure.restrict_apply_univ,vol]

theorem leakage_bound (hΩ : Domain Ω) (h : BasisFor Ω D σ S) {ψ : Func d}
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (hq : ContDiff ℝ ∞ ψ)
    (he : φ+ψ = 1) :
    ∃ B : ℝ, ∀ (c : Cut) (t : ℝ), 1 ≤ t →
      leakage h c t ≤ (count S.μ c 1 t - a d * vol Ω * t^d) +
        2 * (B*t^(d-1) + a d * mass Ω (φ-ψ)*t^d) := by
  obtain ⟨C,hC,hc⟩ := defect_cross hΩ h hp hs
  let K := 4 * (C * √(mass Ω ψ))
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K*shellConstant d,fun c t ht => ?_⟩
  have hd : 0 < d := lt_of_lt_of_le (by decide) hΩ.1
  obtain ⟨hi,_⟩ := defect_energy hΩ h (φ:=1) contDiff_const c ht
  obtain ⟨hj,hf⟩ := flat_integral hd (mass Ω (φ-ψ)) ht
  obtain ⟨hu,ha⟩ := radial hd (radius_le ht) ht
  have hr : Integrable (fun x => K * kernel d (radius t) ‖x‖ + flat d (mass Ω (φ-ψ)) t x) :=
    (hu.const_mul K).add hj
  rw [← signed hΩ h c ht,← hf,mul_assoc K]
  refine le_trans (integral_mono hi.abs (hi.add (hr.const_mul 2)) ?_) ?_
  · intro ξ
    specialize hc ψ hq c t ht ξ
    rw [he] at hc
    have hn : 0 ≤ density h (φ-ψ) c t ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change |defect h 1 c t ξ| ≤ defect h 1 c t ξ + 2 * (K * kernel d (radius t) ‖ξ‖ +
      flat d (mass Ω (φ-ψ)) t ξ)
    have hflat : 0 ≤ flat d (mass Ω (φ-ψ)) t ξ := by
      unfold flat
      apply indicator_nonneg
      intro _ _
      exact integral_nonneg fun _ => sq_nonneg _
    have hker : 0 ≤ K * kernel d (radius t) ‖ξ‖ := by unfold kernel; positivity
    change |defect h 1 c t ξ - defect h (φ-ψ) c t ξ| ≤ K * kernel d (radius t) ‖ξ‖ at hc
    unfold defect at hc ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hc).1],by linarith⟩
  simp only [Pi.add_apply]
  rw [integral_add hi (hr.const_mul 2),integral_const_mul,integral_add (hu.const_mul K) hj,
    integral_const_mul]
  gcongr

end Weyl.Packets
