module
public import TwoTermWeylLawLean.WindowSystems

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

theorem ball_unit {n : ℕ} (hn : 0 < n) :
    volume.real (Metric.ball (0 : V n) 1) = omega n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [measureReal_def,EuclideanSpace.volume_ball (Fin n),Fintype.card_fin,ENNReal.ofReal_one,
    one_pow,one_mul,ENNReal.toReal_ofReal (div_nonneg (by positivity)
      (Real.Gamma_pos_of_pos (by positivity)).le)]
  unfold omega
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast Real.pi_pos.le,
    show 1 / 2 * (n:ℝ) = n/2 by ring,add_comm _ (1:ℝ)]

theorem clamp_one (hd : 2 ≤ d) : clampCoeff 1 d = -b d := by
  simp only [clampCoeff,Finset.Ico_self,Finset.sum_empty,zero_div,sub_zero,setIntegral_const,
    smul_eq_mul,ball_unit (show 0 < d-1 by omega),b,a]
  ring


end Weyl.Windows
