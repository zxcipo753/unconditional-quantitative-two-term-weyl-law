module

public import TwoTermWeylLawLean.Upgrade58.Schatten

@[expose] public section

noncomputable section

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm

open Set Filter MeasureTheory Asymptotics Metric BigOperators
open scoped Topology ComplexConjugate

/-! ## Part 2: Orthogonal Projection Difference Reduction (§13.4, lines 2245–2252) -/

section ProjectionDifference

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- An orthogonal projection on a finite-dimensional complex inner product space. -/
def IsOrthProj (P : H →ₗ[ℂ] H) : Prop :=
  P.IsSymmetric ∧ P ∘ₗ P = P

lemma isOrthProj_adjoint {P : H →ₗ[ℂ] H} (hP : IsOrthProj P) :
    LinearMap.adjoint P = P := by
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [LinearMap.adjoint_inner_right]
  exact hP.1 y x

omit [FiniteDimensional ℂ H] in
lemma isOrthProj_sub_id {P : H →ₗ[ℂ] H} (hP : IsOrthProj P) :
    IsOrthProj (LinearMap.id - P) := by
  refine ⟨fun x y => ?_, ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right]
    rw [hP.1 x y]
  · ext x
    have hPP : P (P x) = P x := LinearMap.congr_fun hP.2 x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hPP]
    abel

private def wt (x : ℝ) := (Real.sqrt x - x) / (1 - x)

private theorem defect_formula {P Q : H →ₗ[ℂ] H} (hp : IsOrthProj P) (hq : IsOrthProj Q)
    (x : H) :
    let X := (LinearMap.id - Q) ∘ₗ P
    (LinearMap.adjoint X ∘ₗ X) x = P x - P (Q (P x)) := by
  have hpp (y : H) : P (P y) = P y := LinearMap.congr_fun hp.2 y
  have hqq (y : H) : Q (Q y) = Q y := LinearMap.congr_fun hq.2 y
  dsimp only
  rw [LinearMap.adjoint_comp, isOrthProj_adjoint hp, isOrthProj_adjoint (isOrthProj_sub_id hq)]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hpp, hqq,
    sub_self, map_zero, sub_zero]

private theorem overlap_sum {P Q : H →ₗ[ℂ] H} (hp : IsOrthProj P) (hq : IsOrthProj Q)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) :
    let X := (LinearMap.id - Q) ∘ₗ P
    let h := adjoint_comp_self_isSymmetric X
    traceNorm X - (Module.finrank ℂ (LinearMap.range P) : ℝ) +
        (LinearMap.trace ℂ H (Q ∘ₗ P)).re =
      ∑ i, ∑ j, wt (h.eigenvalues rfl i) *
        ‖inner ℂ (b j) (Q (P (h.eigenvectorBasis rfl i)))‖ ^ 2 := by
  intro X h
  let e := h.eigenvectorBasis rfl
  have hpp (y : H) : P (P y) = P y := LinearMap.congr_fun hp.2 y
  have hqq (y : H) : Q (Q y) = Q y := LinearMap.congr_fun hq.2 y
  have ht : LinearMap.trace ℂ H (P ∘ₗ (Q ∘ₗ P)) = LinearMap.trace ℂ H (Q ∘ₗ P) := by
    rw [trace_comp_comm, LinearMap.comp_assoc, hp.2]
  have hi : IsIdempotentElem (P : Module.End ℂ H) := hp.2
  have hr : (LinearMap.trace ℂ H P).re = (Module.finrank ℂ (LinearMap.range P) : ℝ) := by
    rw [(LinearMap.isProj_range_iff_isIdempotentElem P |>.mpr hi).trace, Complex.natCast_re]
  rw [← hr, ← ht, sub_add, ← Complex.sub_re, ← map_sub, trace_eq_sum_inner_orthonormal e,
    Complex.re_sum, traceNorm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, b.sum_sq_norm_inner_right]
  let a := h.eigenvalues rfl i
  have he : P (e i) - P (Q (P (e i))) = (a : ℂ) • e i := by
    rw [← defect_formula hp hq]
    exact h.apply_eigenvectorBasis rfl i
  have hn : inner ℂ (e i) (e i) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
    simp
  change Real.sqrt a - (inner ℂ (e i) (P (e i) - P (Q (P (e i))))).re = wt a * ‖Q (P (e i))‖ ^ 2
  rw [he, inner_smul_right, hn, mul_one, Complex.ofReal_re]
  by_cases ha : a = 0
  · simp [ha, wt]
  have hfix : P (e i) = e i := by
    apply smul_right_injective H (Complex.ofReal_ne_zero.mpr ha)
    dsimp only
    rw [← map_smul, ← he, map_sub, hpp, hpp]
  rw [hfix] at he ⊢
  have hs : ‖Q (e i)‖ ^ 2 = 1 - a := by
    have hinner : inner ℂ (Q (e i)) (Q (e i)) = 1 - (a : ℂ) := by
      rw [hq.1, hqq]
      calc
        _ = inner ℂ (P (e i)) (Q (e i)) := by rw [hfix]
        _ = _ := by
          rw [hp.1, show P (Q (e i)) = e i - (a : ℂ) • e i by rw [← he, sub_sub_cancel], inner_sub_right, inner_smul_right, hn, mul_one]
    rw [inner_self_eq_norm_sq_to_K] at hinner
    simpa only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.sub_re, Complex.one_re] using congrArg Complex.re hinner
  rw [hs]
  by_cases ha1 : a = 1
  · simp [ha1]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm ha1))).symm

/-- Exact singular-value cancellation between `(I - P₀) P₁` and `P₀ (I - P₁)` (lines 2245–2252):
`‖P₀ (I - P₁)‖_{S_1} - ‖(I - P₀) P₁‖_{S_1} = rank(P₀) - rank(P₁)`! -/
theorem proj_cross_traceNorm_diff_eq_rank_diff {P₀ P₁ : H →ₗ[ℂ] H}
    (hP₀ : IsOrthProj P₀) (hP₁ : IsOrthProj P₁) :
    traceNorm (P₀ ∘ₗ (LinearMap.id - P₁)) - traceNorm ((LinearMap.id - P₀) ∘ₗ P₁) =
      (Module.finrank ℂ (LinearMap.range P₀) : ℝ) - (Module.finrank ℂ (LinearMap.range P₁) : ℝ) := by
  let X := (LinearMap.id - P₀) ∘ₗ P₁
  let Y := (LinearMap.id - P₁) ∘ₗ P₀
  let h := adjoint_comp_self_isSymmetric X
  let g := adjoint_comp_self_isSymmetric Y
  let e := h.eigenvectorBasis rfl
  let f := g.eigenvectorBasis rfl
  have hpp (x : H) : P₀ (P₀ x) = P₀ x := LinearMap.congr_fun hP₀.2 x
  have hqq (x : H) : P₁ (P₁ x) = P₁ x := LinearMap.congr_fun hP₁.2 x
  have heq : traceNorm X - (Module.finrank ℂ (LinearMap.range P₁) : ℝ) +
        (LinearMap.trace ℂ H (P₀ ∘ₗ P₁)).re =
      traceNorm Y - (Module.finrank ℂ (LinearMap.range P₀) : ℝ) +
        (LinearMap.trace ℂ H (P₁ ∘ₗ P₀)).re := by
    rw [overlap_sum hP₁ hP₀ f, overlap_sum hP₀ hP₁ e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have he : P₁ (e i) - P₁ (P₀ (P₁ (e i))) = (h.eigenvalues rfl i : ℂ) • e i := by
      rw [← defect_formula hP₁ hP₀]
      exact h.apply_eigenvectorBasis rfl i
    have hf : P₀ (f j) - P₀ (P₁ (P₀ (f j))) = (g.eigenvalues rfl j : ℂ) • f j := by
      rw [← defect_formula hP₀ hP₁]
      exact g.apply_eigenvectorBasis rfl j
    have he' : (h.eigenvalues rfl i : ℂ) • P₀ (P₁ (e i)) =
        P₀ (P₁ (e i)) - P₀ (P₁ (P₀ (P₁ (e i)))) := by
      rw [← map_smul, ← map_smul, ← he, map_sub, hqq, hqq, map_sub]
    have heig : (h.eigenvalues rfl i : ℂ) * inner ℂ (f j) (P₀ (P₁ (e i))) =
        (g.eigenvalues rfl j : ℂ) * inner ℂ (f j) (P₀ (P₁ (e i))) := by
      rw [← inner_smul_right, he', ← Complex.conj_ofReal (g.eigenvalues rfl j),
        ← inner_smul_left, ← hf, inner_sub_left, inner_sub_right,
        hP₀.1 (f j), hpp, hP₀.1 (P₁ (P₀ (f j))), hpp, hP₁.1, hP₀.1]
    have hn : ‖inner ℂ (e i) (P₁ (P₀ (f j)))‖ = ‖inner ℂ (f j) (P₀ (P₁ (e i)))‖ := by
      rw [← hP₁.1, ← hP₀.1, norm_inner_symm]
    change wt (h.eigenvalues rfl i) * ‖inner ℂ (f j) (P₀ (P₁ (e i)))‖ ^ 2 =
      wt (g.eigenvalues rfl j) * ‖inner ℂ (e i) (P₁ (P₀ (f j)))‖ ^ 2
    rw [hn]
    by_cases hz : inner ℂ (f j) (P₀ (P₁ (e i))) = 0
    · simp [hz]
    rw [Complex.ofReal_injective (mul_right_cancel₀ hz heig)]
  rw [trace_comp_comm] at heq
  have hy : traceNorm (P₀ ∘ₗ (LinearMap.id - P₁)) = traceNorm Y := by
    rw [← traceNorm_adjoint, LinearMap.adjoint_comp, isOrthProj_adjoint hP₀,
      isOrthProj_adjoint (isOrthProj_sub_id hP₁)]
  rw [hy]
  change traceNorm Y - traceNorm X = _
  linarith

/-- **Section 13.4 Projection-Difference Trace-Norm Reduction (lines 2245–2252)**:
For ANY two orthogonal projections `P₀, P₁` on a finite-dimensional complex inner product space:
`‖P₁ - P₀‖_{S_1} ≤ 2 ‖(I - P₀) P₁‖_{S_1} + |rank(P₁) - rank(P₀)|`! -/
theorem proj_diff_traceNorm_le {P₀ P₁ : H →ₗ[ℂ] H}
    (hP₀ : IsOrthProj P₀) (hP₁ : IsOrthProj P₁) :
    traceNorm (P₁ - P₀) ≤
      2 * traceNorm ((LinearMap.id - P₀) ∘ₗ P₁) +
        |(Module.finrank ℂ (LinearMap.range P₁) : ℝ) - (Module.finrank ℂ (LinearMap.range P₀) : ℝ)| := by
  have hsplit : P₁ - P₀ = (LinearMap.id - P₀) ∘ₗ P₁ + (-(P₀ ∘ₗ (LinearMap.id - P₁))) := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, LinearMap.id_apply, map_sub]
    abel
  rw [hsplit]
  have h1 := traceNorm_add_le ((LinearMap.id - P₀) ∘ₗ P₁) (-(P₀ ∘ₗ (LinearMap.id - P₁)))
  rw [traceNorm_neg] at h1
  have h2 := proj_cross_traceNorm_diff_eq_rank_diff hP₀ hP₁
  have h3 : (Module.finrank ℂ (LinearMap.range P₀) : ℝ) - (Module.finrank ℂ (LinearMap.range P₁) : ℝ) ≤
      |(Module.finrank ℂ (LinearMap.range P₁) : ℝ) - (Module.finrank ℂ (LinearMap.range P₀) : ℝ)| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- Trace norm of an orthogonal projection equals its rank! -/
theorem traceNorm_orthProj_eq_rank {P : H →ₗ[ℂ] H} (hP : IsOrthProj P) :
    traceNorm P = (Module.finrank ℂ (LinearMap.range P) : ℝ) := by
  have hzero : IsOrthProj (0 : H →ₗ[ℂ] H) := ⟨fun _ _ => by simp, by ext; simp⟩
  have h := proj_cross_traceNorm_diff_eq_rank_diff hP hzero
  have h1 : P ∘ₗ (LinearMap.id - 0) = P := by ext x; simp
  have h2 : (LinearMap.id - P) ∘ₗ (0 : H →ₗ[ℂ] H) = 0 := by ext x; simp
  have htn0 : traceNorm (0 : H →ₗ[ℂ] H) = 0 := by
    obtain ⟨U, _, htr⟩ := exists_contraction_re_trace_eq_traceNorm (0 : H →ₗ[ℂ] H)
    rw [← htr, LinearMap.comp_zero, map_zero, Complex.zero_re]
  have hrank0 : Module.finrank ℂ (LinearMap.range (0 : H →ₗ[ℂ] H)) = 0 := by
    rw [LinearMap.range_zero, finrank_bot]
  rw [h1, h2, htn0, hrank0, Nat.cast_zero, sub_zero, sub_zero] at h
  exact h

end ProjectionDifference

end Weyl.Upgrade58.NonlocalRobinTraceNorm
