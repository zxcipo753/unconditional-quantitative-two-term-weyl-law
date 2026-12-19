module

public import TwoTermWeylLawLean.DirichletInterior

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric FourierTransform
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl.Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

variable {μ : ℝ} {u : Space Ω}

theorem symbol_le (ξ : V d) (i : Fin d) :
    ‖2 * symbol ξ i‖ ≤ 4 * Real.pi * ‖ξ‖ := by
  simp only [symbol,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_I,mul_one]
  calc
    _ ≤ 2 * (2 * Real.pi * ‖ξ‖) := by gcongr; exact PiLp.norm_apply_le ξ i
    _ = _ := by ring

theorem local_step (hΩ : Domain Ω) (hu : InteriorEquation Ω μ u) {φ : Func d}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (ξ : V d) :
    let L := fun g => ‖locF u g ξ‖
    (1 + ‖ξ‖) * L φ ≤
      (2 + ‖μ‖) * L φ + ∑ i : Fin d, (L (partialAt i (partialAt i φ)) +
        4 * Real.pi * L (partialAt i φ)) := by
  intro L
  by_cases h : ‖ξ‖ ≤ 1
  · refine (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg μ] :
        1 + ‖ξ‖ ≤ 2 + ‖μ‖) (norm_nonneg _)).trans (le_add_of_nonneg_right ?_)
    unfold L
    positivity
  have hr := lt_of_not_ge h
  let B := ∑ i : Fin d, (L (partialAt i (partialAt i φ)) + 4 * Real.pi * L (partialAt i φ))
  let F := fun g => locF u g ξ
  have hh : ‖ξ‖ ^ 2 * L φ ≤ ‖ξ‖ * (‖μ‖ * L φ + B) := by
    calc
      _ ≤ ‖(2 * Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 * F φ‖ := by
        rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,norm_norm]
        refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) ?_) (norm_nonneg _)
        rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
        nlinarith [Real.pi_gt_three]
      _ = ‖(μ : ℂ) * F φ + ∑ i : Fin d, (F (partialAt i (partialAt i φ)) +
          2 * symbol ξ i * F (partialAt i φ))‖ :=
        congrArg norm (localized_equation hΩ hu hφ hs ξ)
      _ ≤ _ := by
        unfold B
        rw [mul_add,Finset.mul_sum]
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
        · rw [norm_mul,Complex.norm_real]
          exact le_mul_of_one_le_left (by positivity) hr.le
        refine Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans ?_
        rw [mul_add,norm_mul,← mul_assoc ‖ξ‖,mul_comm ‖ξ‖ (4 * Real.pi)]
        exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) hr.le)
          (mul_le_mul_of_nonneg_right (symbol_le _ _) (norm_nonneg _))
  rw [sq,mul_assoc] at hh
  have h' := le_of_mul_le_mul_left hh (by linarith : 0 < ‖ξ‖)
  change _ ≤ _ + B
  linarith [show 0 ≤ L φ from norm_nonneg _]

/-- Interior testing gains one power of frequency at each iteration. -/
theorem loc_decay (hΩ : Domain Ω) (hu : InteriorEquation Ω μ u) (n : ℕ) {φ : Func d}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, (1 + ‖ξ‖) ^ n * ‖locF u φ ξ‖ ≤ C := by
  induction n generalizing φ with
  | zero =>
    rw [locF_eq hΩ.2.2.1]
    exact ⟨_, integral_nonneg (fun _ => norm_nonneg _), fun ξ => by
      rw [pow_zero,one_mul]; exact Real.norm_fourier_le_integral_norm _ ξ⟩
  | succ n ih =>
    have hp (i : Fin d) := smooth_partial hφ i
    have hps (i : Fin d) : tsupport (partialAt i φ) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ (axis i)).trans hs
    obtain ⟨A,ha,ha'⟩ := ih hφ hs
    choose B hb hb' using fun i => ih (hp i) (hps i)
    choose C hc hc' using fun i => ih (smooth_partial (hp i) i)
      ((tsupport_fderiv_apply_subset ℝ (axis i)).trans (hps i))
    refine ⟨(2 + ‖μ‖) * A + ∑ i, (C i + 4 * Real.pi * B i),?_,fun ξ => ?_⟩
    · exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        add_nonneg (hc i) (mul_nonneg (by positivity) (hb i)))
    rw [pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (local_step hΩ hu hφ hs ξ)
      (by positivity : 0 ≤ (1 + ‖ξ‖)^n)).trans ?_
    rw [mul_add,Finset.mul_sum,mul_left_comm _ (2 + ‖μ‖)]
    refine add_le_add (mul_le_mul_of_nonneg_left (ha' ξ) (by positivity)) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_add,mul_left_comm _ (4 * Real.pi)]
    exact add_le_add (hc' i ξ) (mul_le_mul_of_nonneg_left (hb' i ξ) (by positivity))

theorem all_moments (hΩ : Domain Ω) (hu : InteriorEquation Ω μ u) {φ : Func d}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) (n : ℕ) :
    Integrable (fun ξ => ‖ξ‖ ^ n * ‖locF u φ ξ‖) := by
  let m := Module.finrank ℝ (V d) + 1
  obtain ⟨C,hC,h⟩ := loc_decay hΩ hu (n+m) hφ hs
  have hi : Integrable (fun ξ : V d => (1 + ‖ξ‖) ^ (-(m : ℝ))) :=
    integrable_one_add_norm (by unfold m; norm_num)
  have hf : Continuous (locF u φ) := by
    rw [locF_eq hΩ.2.2.1]
    exact continuous_F (loc_integrable hΩ.2.2.1 hΩ.2.2.2.1 _ hφ)
  refine (hi.const_mul C).mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg (by positivity),Real.rpow_natCast,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_right_comm]
  specialize h ξ
  rw [pow_add] at h
  refine le_trans ?_ h
  gcongr
  exact le_add_of_nonneg_left one_pos.le

end Weyl.Dirichlet
