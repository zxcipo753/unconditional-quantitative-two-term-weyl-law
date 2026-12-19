module
public import TwoTermWeylLawLean.R8MassTransfer

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

/-- A countable scalar trace test suffices to propagate a sharp
counting law to every bounded symmetric nonlocal boundary operator. -/
theorem nonlocal_count (hΩ : Domain Ω) (ht : T.IsSymmetric)
    (hS : Realization Ω D (constantOp Ω 0) S) (hR : Realization Ω D T R)
    {L A B : ℝ} (hs : Tendsto (massRatio hS) atTop (𝓝 L))
    (h : ∀ n : ℤ, ∃ P : Spectrum d, ∃ hp : Realization Ω D (constantOp Ω n) P,
      Tendsto (massRatio hp) atTop (𝓝 L)) {c : Cut}
    (hc : Law Ω (count S.μ c 1) A B) : Law Ω (count R.μ c 1) A B := by
  have he (n : ℤ) : ∃ P, Realization Ω D (constantOp Ω n) P ∧
      Law Ω (count P.μ c 1) A B := by
    obtain ⟨P,hp,hm⟩ := h n
    refine ⟨P,hp,trace_transfer hΩ (constantOp_symm _ _) (constantOp_symm _ _)
      hS hp (a:=n) ?_ hs hm hc⟩
    have hz : constantOp Ω 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      change (Complex.ofReal 0) • x = 0
      rw [Complex.ofReal_zero,zero_smul]
    rw [hz,sub_zero]
  obtain ⟨n,hn⟩ := exists_int_gt ‖T‖
  obtain ⟨P,hp,hl⟩ := he n
  obtain ⟨M,hm,hu⟩ := he (-n)
  refine law_sandwich hl hu (Eventually.of_forall fun t => ?_)
  have hb (x : SpaceY Ω) : |⟪x,T x⟫.re| ≤ (n:ℝ) * ‖x‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))) (norm_nonneg _)
  refine ⟨count_antitone hΩ ht hR hp (fun x => ?_) c t,
    count_antitone hΩ (constantOp_symm _ _) hm hR (fun x => ?_) c t⟩
  · rw [constantOp_diag]
    exact (abs_le.mp (hb x)).2
  rw [constantOp_diag,Int.cast_neg,neg_mul]
  exact (abs_le.mp (hb x)).1

end Weyl.Riesz
