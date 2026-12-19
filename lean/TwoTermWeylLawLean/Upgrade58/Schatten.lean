module

public import TwoTermWeylLawLean.SpecGate
public import TwoTermWeylLawLean.AuxBridge.BoundaryFormStability

@[expose] public section
/-! # Finite dimensional Schatten estimates for §13.4 -/
noncomputable section

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm

open Set Filter MeasureTheory Asymptotics Metric BigOperators
open scoped Topology ComplexConjugate

/-! ## Part 1: Finite-Dimensional Schatten `S_1` & `S_2` Calculus -/

section SchattenCalculus

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [FiniteDimensional ℂ H₃]

/-- `T^* ∘ T` is symmetric for any linear map `T : H₁ →ₗ[ℂ] H₂`. -/
lemma adjoint_comp_self_isSymmetric (T : H₁ →ₗ[ℂ] H₂) :
    (LinearMap.adjoint T ∘ₗ T).IsSymmetric := by
  intro x y
  simp only [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]

/-- For every `x`, `0 ≤ Re ⟨x, (T^* ∘ T) x⟩ = ‖T x‖²`. -/
lemma re_inner_adjoint_comp_self (T : H₁ →ₗ[ℂ] H₂) (x : H₁) :
    (inner ℂ x ((LinearMap.adjoint T ∘ₗ T) x)).re = ‖T x‖ ^ 2 := by
  simp only [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Every eigenvalue of `T^* ∘ T` is nonnegative and equals `‖T (e i)‖²`. -/
lemma adjoint_comp_self_eigenvalue_eq_norm_sq (T : H₁ →ₗ[ℂ] H₂)
    (i : Fin (Module.finrank ℂ H₁)) :
    (adjoint_comp_self_isSymmetric T).eigenvalues rfl i =
      ‖T (((adjoint_comp_self_isSymmetric T).eigenvectorBasis rfl) i)‖ ^ 2 := by
  set hSym := adjoint_comp_self_isSymmetric T
  set e := hSym.eigenvectorBasis rfl
  have h1 := re_inner_adjoint_comp_self T (e i)
  rw [hSym.apply_eigenvectorBasis rfl i, inner_smul_right] at h1
  have hnorm : inner ℂ (e i) (e i) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
    simp
  rw [hnorm, mul_one] at h1
  simpa using h1

lemma adjoint_comp_self_eigenvalues_nonneg (T : H₁ →ₗ[ℂ] H₂)
    (i : Fin (Module.finrank ℂ H₁)) :
    0 ≤ (adjoint_comp_self_isSymmetric T).eigenvalues rfl i := by
  rw [adjoint_comp_self_eigenvalue_eq_norm_sq T i]
  exact sq_nonneg _

omit [FiniteDimensional ℂ H₁] in
lemma trace_eq_sum_inner_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H₁) (A : H₁ →ₗ[ℂ] H₁) :
    LinearMap.trace ℂ H₁ A = ∑ i : ι, inner ℂ (b i) (A (b i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis A, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  rfl

/-- Trace norm `‖T‖_{S_1} = ∑_i √(λ_i(T^* T))` (sum of singular values). -/
def traceNorm (T : H₁ →ₗ[ℂ] H₂) : ℝ :=
  ∑ i : Fin (Module.finrank ℂ H₁),
    Real.sqrt ((adjoint_comp_self_isSymmetric T).eigenvalues rfl i)

/-- Hilbert–Schmidt norm `‖T‖_{S_2} = √(Re Tr(T^* T))`. -/
def hsNorm (T : H₁ →ₗ[ℂ] H₂) : ℝ :=
  Real.sqrt ((LinearMap.trace ℂ H₁ (LinearMap.adjoint T ∘ₗ T)).re)

lemma traceNorm_nonneg (T : H₁ →ₗ[ℂ] H₂) : 0 ≤ traceNorm T :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma hsNorm_nonneg (T : H₁ →ₗ[ℂ] H₂) : 0 ≤ hsNorm T := Real.sqrt_nonneg _

/-- In ANY orthonormal basis `b` of `H₁`, `‖T‖_{S_2}² = ∑_i ‖T (b i)‖²`. -/
lemma hsNorm_sq_eq_sum_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H₁) (T : H₁ →ₗ[ℂ] H₂) :
    (hsNorm T) ^ 2 = ∑ i : ι, ‖T (b i)‖ ^ 2 := by
  have htr : (LinearMap.trace ℂ H₁ (LinearMap.adjoint T ∘ₗ T)).re = ∑ i : ι, ‖T (b i)‖ ^ 2 := by
    rw [trace_eq_sum_inner_orthonormal b, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => re_inner_adjoint_comp_self T (b i)
  unfold hsNorm
  rw [htr, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

lemma hsNorm_eq_sqrt_sum_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H₁) (T : H₁ →ₗ[ℂ] H₂) :
    hsNorm T = Real.sqrt (∑ i : ι, ‖T (b i)‖ ^ 2) := by
  have hsq := hsNorm_sq_eq_sum_norm_sq b T
  have hnn := hsNorm_nonneg T
  have hrhs := Real.sqrt_nonneg (∑ i : ι, ‖T (b i)‖ ^ 2)
  have hsq2 : (Real.sqrt (∑ i : ι, ‖T (b i)‖ ^ 2)) ^ 2 = (hsNorm T) ^ 2 := by
    rw [hsq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  nlinarith

/-- Variational upper bound for `traceNorm`: for ANY contraction `V : H₁ →ₗ[ℂ] H₂`,
`Re Tr(V^* T) ≤ ‖T‖_{S_1}`. -/
theorem re_trace_adjoint_comp_le_traceNorm (T V : H₁ →ₗ[ℂ] H₂)
    (hV : ∀ x : H₁, ‖V x‖ ≤ ‖x‖) :
    (LinearMap.trace ℂ H₁ (LinearMap.adjoint V ∘ₗ T)).re ≤ traceNorm T := by
  set hSym := adjoint_comp_self_isSymmetric T
  set e := hSym.eigenvectorBasis rfl
  rw [trace_eq_sum_inner_orthonormal e, Complex.re_sum]
  unfold traceNorm
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_right]
  have h1 : (inner ℂ (V (e i)) (T (e i))).re ≤ ‖inner ℂ (V (e i)) (T (e i))‖ :=
    Complex.re_le_norm _
  have h2 : ‖inner ℂ (V (e i)) (T (e i))‖ ≤ ‖V (e i)‖ * ‖T (e i)‖ := norm_inner_le_norm _ _
  have h3 : ‖V (e i)‖ ≤ 1 := by simpa [e.orthonormal.1 i] using hV (e i)
  have h4 : ‖T (e i)‖ = Real.sqrt (hSym.eigenvalues rfl i) := by
    rw [adjoint_comp_self_eigenvalue_eq_norm_sq T i, Real.sqrt_sq (norm_nonneg _)]
  calc (inner ℂ (V (e i)) (T (e i))).re
      ≤ ‖V (e i)‖ * ‖T (e i)‖ := h1.trans h2
    _ ≤ 1 * ‖T (e i)‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = Real.sqrt (hSym.eigenvalues rfl i) := by rw [one_mul, h4]

/-- Variational attainment via polar restricted isometry: there exists a contraction `U : H₁ →ₗ[ℂ] H₂`
such that `Re Tr(U^* T) = ‖T‖_{S_1}` (and `‖U^* y‖ ≤ ‖y‖`). -/
theorem exists_contraction_re_trace_eq_traceNorm (T : H₁ →ₗ[ℂ] H₂) :
    ∃ U : H₁ →ₗ[ℂ] H₂, (∀ x : H₁, ‖U x‖ ≤ ‖x‖) ∧
      (LinearMap.trace ℂ H₁ (LinearMap.adjoint U ∘ₗ T)).re = traceNorm T := by
  set hSym := adjoint_comp_self_isSymmetric T
  set e := hSym.eigenvectorBasis rfl
  let v : Fin (Module.finrank ℂ H₁) → H₂ := fun i =>
    if hSym.eigenvalues rfl i = 0 then 0
    else (((Real.sqrt (hSym.eigenvalues rfl i))⁻¹ : ℝ) : ℂ) • T (e i)
  let U : H₁ →ₗ[ℂ] H₂ := e.toBasis.constr ℂ v
  have hUe : ∀ i, U (e i) = v i := fun i => by
    simp only [U]
    exact e.toBasis.constr_basis ℂ v i
  have hT_orth : ∀ i j, i ≠ j → inner ℂ (T (e i)) (T (e j)) = 0 := by
    intro i j hij
    rw [← LinearMap.adjoint_inner_right]
    change inner ℂ (e i) ((LinearMap.adjoint T ∘ₗ T) (e j)) = 0
    rw [hSym.apply_eigenvectorBasis rfl j, inner_smul_right, e.orthonormal.2 hij, mul_zero]
  have hv_orth : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0 := by
    intro i j hij
    dsimp only [v]
    split_ifs
    · simp
    · simp
    · simp
    · rw [inner_smul_left, inner_smul_right, hT_orth i j hij, mul_zero, mul_zero]
  have hv_norm_sq : ∀ i, ‖v i‖ ^ 2 ≤ 1 := by
    intro i
    dsimp only [v]
    split_ifs with h0
    · simp
    · have hpos : 0 < hSym.eigenvalues rfl i :=
        lt_of_le_of_ne (adjoint_comp_self_eigenvalues_nonneg T i) (Ne.symm h0)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        mul_pow, inv_pow, Real.sq_sqrt hpos.le, ← adjoint_comp_self_eigenvalue_eq_norm_sq T i,
        inv_mul_cancel₀ h0]
  refine ⟨U, fun x => ?_, ?_⟩
  · -- Prove `‖U x‖ ≤ ‖x‖` by expanding `x` in the orthonormal basis `e`!
    have hx : x = ∑ i, (e.repr x i) • e i := (e.sum_repr x).symm
    have hUx : U x = ∑ i, (e.repr x i) • v i := by
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, hUe i]
    have hsq : ‖U x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hLHS : ‖U x‖ ^ 2 = ∑ i, ‖e.repr x i‖ ^ 2 * ‖v i‖ ^ 2 := by
        rw [hUx]
        have hinner : inner ℂ (∑ i, e.repr x i • v i) (∑ j, e.repr x j • v j) =
            ∑ i, ((‖e.repr x i‖ ^ 2 * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
            simp only [Complex.coe_algebraMap, ← mul_assoc, Complex.conj_mul', Complex.ofReal_mul,
              Complex.ofReal_pow]
          · intro j _ hji
            rw [inner_smul_left, inner_smul_right, hv_orth i j (Ne.symm hji), mul_zero, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hre := congrArg Complex.re hinner
        rw [inner_self_eq_norm_sq_to_K, Complex.re_sum] at hre
        simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
        exact hre
      have hRHS : ‖x‖ ^ 2 = ∑ i, ‖e.repr x i‖ ^ 2 := by
        rw [← e.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      rw [hLHS, hRHS]
      refine Finset.sum_le_sum fun i _ => ?_
      calc ‖e.repr x i‖ ^ 2 * ‖v i‖ ^ 2 ≤ ‖e.repr x i‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (hv_norm_sq i) (sq_nonneg _)
        _ = ‖e.repr x i‖ ^ 2 := mul_one _
    nlinarith [norm_nonneg (U x), norm_nonneg x]
  · rw [trace_eq_sum_inner_orthonormal e, Complex.re_sum]
    unfold traceNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.comp_apply]
    rw [LinearMap.adjoint_inner_right, hUe i]
    dsimp only [v]
    split_ifs with h0
    · simp [h0]
    · have hpos : 0 < hSym.eigenvalues rfl i :=
        lt_of_le_of_ne (adjoint_comp_self_eigenvalues_nonneg T i) (Ne.symm h0)
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      change _ * ‖T ((hSym.eigenvectorBasis rfl) i)‖ ^ 2 = _
      rw [← adjoint_comp_self_eigenvalue_eq_norm_sq T i]
      exact inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hpos).ne' |>.mpr (Real.mul_self_sqrt hpos.le).symm

/-- Adjoint preserves contraction property (`‖V‖ ≤ M → ‖V^*‖ ≤ M`). -/
lemma adjoint_norm_le {M : ℝ} (hM : 0 ≤ M) (V : H₁ →ₗ[ℂ] H₂)
    (hV : ∀ x : H₁, ‖V x‖ ≤ M * ‖x‖) :
    ∀ y : H₂, ‖LinearMap.adjoint V y‖ ≤ M * ‖y‖ := by
  intro y
  have hsq : ‖LinearMap.adjoint V y‖ ^ 2 ≤ (M * ‖y‖) * ‖LinearMap.adjoint V y‖ := by
    have h1 : ‖LinearMap.adjoint V y‖ ^ 2 = (inner ℂ y (V (LinearMap.adjoint V y))).re := by
      rw [← LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1]
    calc (inner ℂ y (V (LinearMap.adjoint V y))).re
        ≤ ‖inner ℂ y (V (LinearMap.adjoint V y))‖ := Complex.re_le_norm _
      _ ≤ ‖y‖ * ‖V (LinearMap.adjoint V y)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (M * ‖LinearMap.adjoint V y‖) :=
            mul_le_mul_of_nonneg_left (hV _) (norm_nonneg y)
      _ = (M * ‖y‖) * ‖LinearMap.adjoint V y‖ := by ring
  by_cases h0 : ‖LinearMap.adjoint V y‖ = 0
  · rw [h0]; exact mul_nonneg hM (norm_nonneg y)
  · have hpos : 0 < ‖LinearMap.adjoint V y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Triangle inequality for trace norm: `‖A + B‖_{S_1} ≤ ‖A‖_{S_1} + ‖B‖_{S_1}`. -/
theorem traceNorm_add_le (A B : H₁ →ₗ[ℂ] H₂) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨U, hU, htr⟩ := exists_contraction_re_trace_eq_traceNorm (A + B)
  rw [← htr, LinearMap.comp_add, map_add, Complex.add_re]
  exact add_le_add (re_trace_adjoint_comp_le_traceNorm A U hU)
    (re_trace_adjoint_comp_le_traceNorm B U hU)

/-- Triangle inequality for finite sums in trace norm. -/
theorem traceNorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → H₁ →ₗ[ℂ] H₂) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    obtain ⟨U, hU, htr⟩ := exists_contraction_re_trace_eq_traceNorm (0 : H₁ →ₗ[ℂ] H₂)
    rw [← htr, LinearMap.comp_zero, map_zero, Complex.zero_re]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-- Negation invariance: `‖-A‖_{S_1} = ‖A‖_{S_1}`. -/
theorem traceNorm_neg (A : H₁ →ₗ[ℂ] H₂) : traceNorm (-A) = traceNorm A := by
  have hle : ∀ X : H₁ →ₗ[ℂ] H₂, traceNorm (-X) ≤ traceNorm X := fun X => by
    obtain ⟨U, hU, htr⟩ := exists_contraction_re_trace_eq_traceNorm (-X)
    have hU' : ∀ x, ‖(-U) x‖ ≤ ‖x‖ := fun x => by simpa using hU x
    have heq : LinearMap.adjoint U ∘ₗ (-X) = LinearMap.adjoint (-U) ∘ₗ X := by
      ext x; simp [map_neg]
    rw [← htr, heq]
    exact re_trace_adjoint_comp_le_traceNorm X (-U) hU'
  exact le_antisymm (hle A) (by simpa using hle (-A))

/-- Real trace of `A^*` equals real trace of `A`. -/
lemma re_trace_adjoint (A : H₁ →ₗ[ℂ] H₁) :
    (LinearMap.trace ℂ H₁ (LinearMap.adjoint A)).re = (LinearMap.trace ℂ H₁ A).re := by
  let b := stdOrthonormalBasis ℂ H₁
  rw [trace_eq_sum_inner_orthonormal b, trace_eq_sum_inner_orthonormal b,
    Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.conj_re]

/-- Cyclicity of trace for rectangular maps: `Tr(A ∘ B) = Tr(B ∘ A)`. -/
lemma trace_comp_comm (A : H₂ →ₗ[ℂ] H₁) (B : H₁ →ₗ[ℂ] H₂) :
    LinearMap.trace ℂ H₁ (A ∘ₗ B) = LinearMap.trace ℂ H₂ (B ∘ₗ A) := by
  let b₁ := stdOrthonormalBasis ℂ H₁
  let b₂ := stdOrthonormalBasis ℂ H₂
  rw [trace_eq_sum_inner_orthonormal b₁, trace_eq_sum_inner_orthonormal b₂]
  have h1 : ∀ i, inner ℂ (b₁ i) ((A ∘ₗ B) (b₁ i)) =
      ∑ j, inner ℂ (b₁ i) (A (b₂ j)) * inner ℂ (b₂ j) (B (b₁ i)) := by
    intro i
    simp only [LinearMap.comp_apply]
    conv_lhs => rw [← b₂.sum_repr (B (b₁ i))]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_right, OrthonormalBasis.repr_apply_apply, mul_comm]
  have h2 : ∀ j, inner ℂ (b₂ j) ((B ∘ₗ A) (b₂ j)) =
      ∑ i, inner ℂ (b₂ j) (B (b₁ i)) * inner ℂ (b₁ i) (A (b₂ j)) := by
    intro j
    simp only [LinearMap.comp_apply]
    conv_lhs => rw [← b₁.sum_repr (A (b₂ j))]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_right, OrthonormalBasis.repr_apply_apply, mul_comm]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem adjoint_le (A : H₁ →ₗ[ℂ] H₂) :
    traceNorm (LinearMap.adjoint A) ≤ traceNorm A := by
    obtain ⟨U, hU, htr⟩ := exists_contraction_re_trace_eq_traceNorm (LinearMap.adjoint A)
    have hUadj : ∀ x : H₁, ‖LinearMap.adjoint U x‖ ≤ ‖x‖ := fun x => by
      simpa using adjoint_norm_le zero_le_one U (fun y => by simpa using hU y) x
    have hrew : (LinearMap.trace ℂ H₂ (LinearMap.adjoint U ∘ₗ LinearMap.adjoint A)).re =
        (LinearMap.trace ℂ H₁ (LinearMap.adjoint (LinearMap.adjoint U) ∘ₗ A)).re := by
      have hadj : LinearMap.adjoint (A ∘ₗ U) = LinearMap.adjoint U ∘ₗ LinearMap.adjoint A :=
        LinearMap.adjoint_comp A U
      rw [← hadj, re_trace_adjoint, trace_comp_comm A U, LinearMap.adjoint_adjoint]
    rw [← htr, hrew]
    exact re_trace_adjoint_comp_le_traceNorm A (LinearMap.adjoint U) hUadj
/-- Adjoint invariance of trace norm: `‖T^*‖_{S_1} = ‖T‖_{S_1}`. -/
theorem traceNorm_adjoint (T : H₁ →ₗ[ℂ] H₂) :
    traceNorm (LinearMap.adjoint T) = traceNorm T := by
  exact le_antisymm (adjoint_le T) (by simpa using adjoint_le (LinearMap.adjoint T))

/-- Left ideal bound: `‖A ∘ B‖_{S_1} ≤ ‖A‖_op ‖B‖_{S_1}`. -/
theorem traceNorm_comp_le_op_mul (A : H₂ →ₗ[ℂ] H₃) (B : H₁ →ₗ[ℂ] H₂)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ y : H₂, ‖A y‖ ≤ M * ‖y‖) :
    traceNorm (A ∘ₗ B) ≤ M * traceNorm B := by
  by_cases hM0 : M = 0
  · subst hM0
    have hAB : A ∘ₗ B = 0 := by
      ext x; simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      have := hA (B x); simp only [zero_mul, norm_le_zero_iff] at this; exact this
    rw [hAB, zero_mul]
    obtain ⟨U, _, htr⟩ := exists_contraction_re_trace_eq_traceNorm (0 : H₁ →ₗ[ℂ] H₃)
    rw [← htr, LinearMap.comp_zero, map_zero, Complex.zero_re]
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    obtain ⟨U, hU, htr⟩ := exists_contraction_re_trace_eq_traceNorm (A ∘ₗ B)
    let V : H₁ →ₗ[ℂ] H₂ := ((M⁻¹ : ℝ) : ℂ) • (LinearMap.adjoint A ∘ₗ U)
    have hV : ∀ x : H₁, ‖V x‖ ≤ ‖x‖ := by
      intro x
      simp only [V, LinearMap.smul_apply, LinearMap.comp_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
      have h1 := adjoint_norm_le hM A hA (U x)
      calc M⁻¹ * ‖LinearMap.adjoint A (U x)‖ ≤ M⁻¹ * (M * ‖U x‖) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hMpos.le)
        _ = ‖U x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hM0, one_mul]
        _ ≤ ‖x‖ := hU x
    have hcomp : LinearMap.adjoint V ∘ₗ B =
        ((M⁻¹ : ℝ) : ℂ) • (LinearMap.adjoint U ∘ₗ (A ∘ₗ B)) := by
      ext x
      simp only [V, LinearMap.comp_apply, LinearMap.smul_apply, map_smulₛₗ,
        Complex.conj_ofReal, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
    have hle := re_trace_adjoint_comp_le_traceNorm B V hV
    rw [hcomp, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, htr] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hMpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hM0, one_mul] at hmul

/-- Right ideal bound: `‖A ∘ B‖_{S_1} ≤ ‖A‖_{S_1} ‖B‖_op`. -/
theorem traceNorm_comp_le_mul_op (A : H₂ →ₗ[ℂ] H₃) (B : H₁ →ₗ[ℂ] H₂)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ x : H₁, ‖B x‖ ≤ M * ‖x‖) :
    traceNorm (A ∘ₗ B) ≤ traceNorm A * M := by
  rw [← traceNorm_adjoint (A ∘ₗ B), LinearMap.adjoint_comp, mul_comm, ← traceNorm_adjoint A]
  exact traceNorm_comp_le_op_mul (LinearMap.adjoint B) (LinearMap.adjoint A) hM
    (adjoint_norm_le hM B hB)

/-- Hölder / Hilbert–Schmidt product bound: `‖A ∘ B‖_{S_1} ≤ ‖A‖_{S_2} ‖B‖_{S_2}`. -/
theorem traceNorm_comp_le_hs_mul_hs (A : H₂ →ₗ[ℂ] H₃) (B : H₁ →ₗ[ℂ] H₂) :
    traceNorm (A ∘ₗ B) ≤ hsNorm A * hsNorm B := by
  obtain ⟨U, hU, htr⟩ := exists_contraction_re_trace_eq_traceNorm (A ∘ₗ B)
  let b₁ := stdOrthonormalBasis ℂ H₁
  let b₂ := stdOrthonormalBasis ℂ H₂
  have h1 : traceNorm (A ∘ₗ B) ≤ ∑ i, ‖(LinearMap.adjoint A ∘ₗ U) (b₁ i)‖ * ‖B (b₁ i)‖ := by
    rw [← htr, trace_eq_sum_inner_orthonormal b₁, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [LinearMap.comp_apply]
    rw [LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_left]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hCS : (∑ i, ‖(LinearMap.adjoint A ∘ₗ U) (b₁ i)‖ * ‖B (b₁ i)‖) ≤
      Real.sqrt (∑ i, ‖(LinearMap.adjoint A ∘ₗ U) (b₁ i)‖ ^ 2) *
        Real.sqrt (∑ i, ‖B (b₁ i)‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖(LinearMap.adjoint A ∘ₗ U) (b₁ i)‖) (fun i => ‖B (b₁ i)‖)
    have hnn : 0 ≤ ∑ i, ‖(LinearMap.adjoint A ∘ₗ U) (b₁ i)‖ * ‖B (b₁ i)‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  have hA_bound : ∑ i, ‖(LinearMap.adjoint A ∘ₗ U) (b₁ i)‖ ^ 2 ≤ (hsNorm A) ^ 2 := by
    -- `∑_i ‖A^* (U b₁_i)‖² = ∑_j ‖U^* (A b₂_j)‖² ≤ ∑_j ‖A b₂_j‖² = ‖A‖_{S_2}²`!
    rw [hsNorm_sq_eq_sum_norm_sq b₂ A]
    have hswap : ∑ i, ‖(LinearMap.adjoint A ∘ₗ U) (b₁ i)‖ ^ 2 =
        ∑ j, ‖(LinearMap.adjoint U ∘ₗ A) (b₂ j)‖ ^ 2 := by
      have hLHS : ∑ i, ‖(LinearMap.adjoint A ∘ₗ U) (b₁ i)‖ ^ 2 =
          (LinearMap.trace ℂ H₁ (LinearMap.adjoint (LinearMap.adjoint A ∘ₗ U) ∘ₗ
            (LinearMap.adjoint A ∘ₗ U))).re := by
        rw [trace_eq_sum_inner_orthonormal b₁, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => (re_inner_adjoint_comp_self _ _).symm
      have hRHS : ∑ j, ‖(LinearMap.adjoint U ∘ₗ A) (b₂ j)‖ ^ 2 =
          (LinearMap.trace ℂ H₂ (LinearMap.adjoint (LinearMap.adjoint U ∘ₗ A) ∘ₗ
            (LinearMap.adjoint U ∘ₗ A))).re := by
        rw [trace_eq_sum_inner_orthonormal b₂, Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ => (re_inner_adjoint_comp_self _ _).symm
      rw [hLHS, hRHS]
      have hT1 : LinearMap.adjoint (LinearMap.adjoint A ∘ₗ U) ∘ₗ (LinearMap.adjoint A ∘ₗ U) =
          (LinearMap.adjoint U ∘ₗ A) ∘ₗ (LinearMap.adjoint A ∘ₗ U) := by
        rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
      have hT2 : LinearMap.adjoint (LinearMap.adjoint U ∘ₗ A) ∘ₗ (LinearMap.adjoint U ∘ₗ A) =
          (LinearMap.adjoint A ∘ₗ U) ∘ₗ (LinearMap.adjoint U ∘ₗ A) := by
        rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
      rw [hT1, hT2, trace_comp_comm]
    rw [hswap]
    have hUadj := adjoint_norm_le zero_le_one U (fun x => by simpa using hU x)
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [LinearMap.comp_apply]
    have hnj := hUadj (A (b₂ j))
    rw [one_mul] at hnj
    nlinarith [norm_nonneg (LinearMap.adjoint U (A (b₂ j))), norm_nonneg (A (b₂ j))]
  calc traceNorm (A ∘ₗ B)
      ≤ Real.sqrt (∑ i, ‖(LinearMap.adjoint A ∘ₗ U) (b₁ i)‖ ^ 2) *
          Real.sqrt (∑ i, ‖B (b₁ i)‖ ^ 2) := h1.trans hCS
    _ ≤ Real.sqrt ((hsNorm A) ^ 2) * Real.sqrt ((hsNorm B) ^ 2) := by
          rw [← hsNorm_sq_eq_sum_norm_sq b₁ B]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hA_bound) (Real.sqrt_nonneg _)
    _ = hsNorm A * hsNorm B := by
          rw [Real.sqrt_sq (hsNorm_nonneg A), Real.sqrt_sq (hsNorm_nonneg B)]

/-- Rank / Cauchy–Schwarz trace-norm bound: `‖T‖_{S_1} ≤ √(dim H₁) ‖T‖_{S_2}`. -/
theorem traceNorm_le_sqrt_finrank_mul_hs (T : H₁ →ₗ[ℂ] H₂) :
    traceNorm T ≤ Real.sqrt (Module.finrank ℂ H₁ : ℝ) * hsNorm T := by
  set hSym := adjoint_comp_self_isSymmetric T
  set e := hSym.eigenvectorBasis rfl
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (Module.finrank ℂ H₁)))
    (fun _ => (1 : ℝ)) (fun i => Real.sqrt (hSym.eigenvalues rfl i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hCS
  have hsum_sq : ∑ i : Fin (Module.finrank ℂ H₁), (Real.sqrt (hSym.eigenvalues rfl i)) ^ 2 =
      (hsNorm T) ^ 2 := by
    rw [hsNorm_sq_eq_sum_norm_sq e T]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt (adjoint_comp_self_eigenvalues_nonneg T i),
      adjoint_comp_self_eigenvalue_eq_norm_sq T i]
  rw [hsum_sq] at hCS
  have hsq : (traceNorm T) ^ 2 ≤ (Real.sqrt (Module.finrank ℂ H₁ : ℝ) * hsNorm T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hCS
  nlinarith [traceNorm_nonneg T, mul_nonneg (Real.sqrt_nonneg (Module.finrank ℂ H₁ : ℝ))
    (hsNorm_nonneg T)]

/-- Trace pairing with any bounded operator `Ψ` (`‖Ψ‖_op ≤ M`):
`‖Tr(Ψ ∘ T)‖ ≤ M ‖T‖_{S_1}`. -/
theorem norm_trace_comp_le_op_mul_traceNorm (Ψ T : H₁ →ₗ[ℂ] H₁)
    {M : ℝ} (hM : 0 ≤ M) (hΨ : ∀ x : H₁, ‖Ψ x‖ ≤ M * ‖x‖) :
    ‖LinearMap.trace ℂ H₁ (Ψ ∘ₗ T)‖ ≤ M * traceNorm T := by
  set z := LinearMap.trace ℂ H₁ (Ψ ∘ₗ T)
  by_cases hz : z = 0
  · rw [hz, norm_zero]; exact mul_nonneg hM (traceNorm_nonneg T)
  · by_cases hM0 : M = 0
    · subst hM0
      have hΨ0 : Ψ = 0 := by
        ext x; simp only [LinearMap.zero_apply]
        have := hΨ x; simp only [zero_mul, norm_le_zero_iff] at this; exact this
      simp [z, hΨ0]
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      let θ : ℂ := ((‖z‖ : ℂ)⁻¹) * conj z
      have hθ_norm : ‖θ‖ = 1 := by
        simp only [θ, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          RCLike.norm_conj]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
      have hθz : (θ * z).re = ‖z‖ := by
        simp only [θ, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, Complex.ofReal_re]
        field_simp [norm_ne_zero_iff.mpr hz]
      let V : H₁ →ₗ[ℂ] H₁ := ((M⁻¹ : ℝ) : ℂ) • (conj θ • LinearMap.adjoint Ψ)
      have hV : ∀ x : H₁, ‖V x‖ ≤ ‖x‖ := by
        intro x
        simp only [V, LinearMap.smul_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le), RCLike.norm_conj, hθ_norm, one_mul]
        have h1 := adjoint_norm_le hM Ψ hΨ x
        calc M⁻¹ * ‖LinearMap.adjoint Ψ x‖ ≤ M⁻¹ * (M * ‖x‖) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hMpos.le)
          _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hM0, one_mul]
      have hcomp : LinearMap.adjoint V ∘ₗ T = (((M⁻¹ : ℝ) : ℂ) * θ) • (Ψ ∘ₗ T) := by
        ext x
        simp only [V, LinearMap.comp_apply, LinearMap.smul_apply, map_smulₛₗ,
          map_mul, Complex.conj_ofReal, starRingEnd_self_apply, LinearMap.adjoint_adjoint, smul_smul]
      have hle := re_trace_adjoint_comp_le_traceNorm T V hV
      rw [hcomp, map_smul, smul_eq_mul, mul_assoc] at hle
      change (((M⁻¹ : ℝ) : ℂ) * (θ * z)).re ≤ traceNorm T at hle
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hθz] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hMpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hM0, one_mul] at hmul

end SchattenCalculus

end Weyl.Upgrade58.NonlocalRobinTraceNorm
