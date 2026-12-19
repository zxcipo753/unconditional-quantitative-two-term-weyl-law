module
public import TwoTermWeylLawLean.R7DualBound
public import TwoTermWeylLawLean.R7OddBall

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

def reference (Ω : Set (V d)) (φ ψ : Func d) (t : ℝ) (ξ : V d) :=
  flat d (mass Ω (ψ+φ)) t ξ - flat d (mass Ω (ψ-φ)) t ξ

theorem cross_mass (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ ψ) :
    |mass Ω (ψ+φ) - mass Ω (ψ-φ)| ≤ 4 * (√(mass Ω φ) * √(mass Ω ψ)) := by
  have hx : mass Ω (ψ-φ) = mass Ω (φ-ψ) := by
    simp [mass,norm_sub_rev (ψ _) (φ _)]
  rw [hx,add_comm ψ]
  have ha : Tendsto (power h (φ+ψ) 0) atTop (𝓝 (mass Ω (φ+ψ))) := packet_sum hΩ h (hp.add hq) _
  have hb : Tendsto (power h (φ-ψ) 0) atTop (𝓝 (mass Ω (φ-ψ))) := packet_sum hΩ h (hp.sub hq) _
  refine le_of_tendsto (ha.sub hb).abs (Eventually.of_forall fun I => ?_)
  exact (power_cross hΩ h hp hq _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (power_le hΩ h hp 0 I))
      (Real.sqrt_nonneg _)) (by norm_num))

theorem reference_bound (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (hp : ContDiff ℝ ∞ φ) :
    DualBound Ω (fun ψ _ t => reference Ω φ ψ t) := by
  refine ⟨|a d| * 4 * √(mass Ω φ),by positivity,fun ψ hq _ t ht => ?_⟩
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  obtain ⟨hi,he⟩ := flat_integral hd (mass Ω (ψ+φ)) ht
  obtain ⟨hj,hf⟩ := flat_integral hd (mass Ω (ψ-φ)) ht
  refine ⟨hi.sub hj,?_⟩
  unfold reference
  have ht' := zero_lt_one.trans_le ht
  rw [integral_sub hi hj,he,hf,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (pow_pos ht' d)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cross_mass hΩ h hp hq)
    (abs_nonneg _)) (by positivity : 0 ≤ t^d)).trans_eq ?_
  ring

theorem odd_reference (Ω : Set (V d)) (φ : Func d) (i : Fin d) :
    DualBound Ω (fun ψ _ t ξ => slope i ξ * reference Ω φ ψ t ξ) := by
  refine ⟨0,le_rfl,fun ψ _ _ t _ => ?_⟩
  obtain ⟨hi,he⟩ := slope_int i t (mass Ω (ψ+φ))
  obtain ⟨hj,hf⟩ := slope_int i t (mass Ω (ψ-φ))
  simp only [reference,mul_sub]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,hf,sub_zero,abs_zero,zero_mul,zero_mul]

end Weyl.Packets
