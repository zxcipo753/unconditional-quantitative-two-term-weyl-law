module

public import TwoTermWeylLawLean.R10IsoDiam
public import TwoTermWeylLawLean.TraceChart
public import TwoTermWeylLawLean.WallArea

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal NNReal BigOperators

namespace Weyl.MeasureId

variable {n : ℕ}

/-- Projection from `V (n + 1)` to `V n` omitting coordinate `i`. -/
def projV (i : Fin (n + 1)) (x : V (n + 1)) : V n :=
  WithLp.toLp 2 fun j : Fin n => x (i.succAbove j)

/-- Insertion of scalar `t` at coordinate `i` into `u : V n`. -/
def insertV (i : Fin (n + 1)) (u : V n) (t : ℝ) : V (n + 1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i t fun j : Fin n => u j)

theorem insertV_apply_self (i : Fin (n + 1)) (u : V n) (t : ℝ) :
    insertV i u t i = t := by
  change Fin.insertNth (α := fun _ => ℝ) i t (fun j => u j) i = t
  exact Fin.insertNth_apply_same (α := fun _ => ℝ) i t _

theorem insertV_apply_succAbove (i : Fin (n + 1)) (u : V n) (t : ℝ) (j : Fin n) :
    insertV i u t (i.succAbove j) = u j := by
  change Fin.insertNth (α := fun _ => ℝ) i t (fun k => u k) (i.succAbove j) = u j
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i t _ j

theorem projV_insertV (i : Fin (n + 1)) (u : V n) (t : ℝ) :
    projV i (insertV i u t) = u := by
  ext j
  exact insertV_apply_succAbove i u t j

theorem insertV_projV (i : Fin (n + 1)) (x : V (n + 1)) :
    insertV i (projV i x) (x i) = x := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · exact insertV_apply_self k _ _
  · exact insertV_apply_succAbove i _ _ j

theorem insertV_add (i : Fin (n + 1)) (u₁ u₂ : V n) (t₁ t₂ : ℝ) :
    insertV i (u₁ + u₂) (t₁ + t₂) = insertV i u₁ t₁ + insertV i u₂ t₂ := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [insertV_apply_self]
  · simp [insertV_apply_succAbove]

theorem insertV_sub (i : Fin (n + 1)) (u₁ u₂ : V n) (t₁ t₂ : ℝ) :
    insertV i (u₁ - u₂) (t₁ - t₂) = insertV i u₁ t₁ - insertV i u₂ t₂ := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [insertV_apply_self]
  · simp [insertV_apply_succAbove]

theorem insertV_smul (i : Fin (n + 1)) (c : ℝ) (u : V n) (t : ℝ) :
    insertV i (c • u) (c * t) = c • insertV i u t := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [insertV_apply_self]
  · simp [insertV_apply_succAbove]

theorem norm_sq_insertV (i : Fin (n + 1)) (u : V n) (t : ℝ) :
    ‖insertV i u t‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i,
    insertV_apply_self, Real.norm_eq_abs, sq_abs, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [insertV_apply_succAbove]

theorem norm_le_norm_insertV (i : Fin (n + 1)) (u : V n) (t : ℝ) :
    ‖u‖ ≤ ‖insertV i u t‖ := by
  have h : ‖u‖ ^ 2 ≤ ‖insertV i u t‖ ^ 2 := by
    rw [norm_sq_insertV]; linarith [sq_nonneg t]
  exact le_of_sq_le_sq h (norm_nonneg _)

/-- Isometric equivalence `V (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (V n × ℝ)` splitting off coordinate `i`. -/
def splitIsom (i : Fin (n + 1)) : V (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (V n × ℝ) where
  toFun x := WithLp.toLp 2 (projV i x, x i)
  invFun p := insertV i (WithLp.ofLp p).1 (WithLp.ofLp p).2
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [projV]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [projV]
  left_inv x := insertV_projV i x
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext
    · exact congrFun (congrArg WithLp.ofLp (projV_insertV i _ _)) _
    · exact insertV_apply_self i _ _
  norm_map' x := by
    have h1 : ‖WithLp.toLp 2 (projV i x, x i)‖ ^ 2 = ‖projV i x‖ ^ 2 + ‖x i‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    have h2 : ‖x‖ ^ 2 = ‖projV i x‖ ^ 2 + (x i) ^ 2 := by
      conv_lhs => rw [← insertV_projV i x]
      exact norm_sq_insertV i _ _
    rw [Real.norm_eq_abs, sq_abs] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

/-- Measure-preserving coordinate splitting `x ↦ (projV i x, x i)` from `V (n + 1)` to `V n × ℝ`. -/
def splitMeasEquiv (i : Fin (n + 1)) : V (n + 1) ≃ᵐ V n × ℝ :=
  (splitIsom i).toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (V n × ℝ)).symm

theorem splitMeasEquiv_apply (i : Fin (n + 1)) (x : V (n + 1)) :
    splitMeasEquiv i x = (projV i x, x i) := rfl

theorem splitMeasEquiv_symm_apply (i : Fin (n + 1)) (p : V n × ℝ) :
    (splitMeasEquiv i).symm p = insertV i p.1 p.2 := rfl

theorem volume_preserving_split (i : Fin (n + 1)) :
    MeasurePreserving (splitMeasEquiv i) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (splitIsom i) volume volume :=
    (splitIsom i).measurePreserving
  have h2 : MeasurePreserving (@WithLp.ofLp 2 (V n × ℝ)) volume (volume.prod volume) :=
    WithLp.volume_preserving_ofLp (V n) ℝ
  exact h2.comp h1

/-- Fubini integration along coordinate `i : Fin (n + 1)` on Euclidean space `V (n + 1)`. -/
theorem integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin (n + 1)) (f : V (n + 1) → E)
    (hf : Integrable f volume) :
    (∫ x : V (n + 1), f x) = ∫ u : V n, ∫ t : ℝ, f (insertV i u t) := by
  have hmp := (volume_preserving_split i).symm (splitMeasEquiv i)
  have hcomp : (∫ x : V (n + 1), f x) = ∫ p : V n × ℝ, f ((splitMeasEquiv i).symm p) :=
    (hmp.integral_comp' (g := f)).symm
  rw [hcomp]
  have hf' : Integrable (fun p : V n × ℝ => f (insertV i p.1 p.2)) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hf
  exact integral_prod _ hf'

/-- Linear graph map `u ↦ insertV i u ⟪a, u⟫`. -/
def linGraph (i : Fin (n + 1)) (a : V n) (u : V n) : V (n + 1) :=
  insertV i u ⟪a, u⟫

/-- Symmetric positive-definite rank-1 stretch map `T_a(u) = u + (√(1 + ‖a‖²) + 1)⁻¹ ⟪a, u⟫ a`. -/
def stretchCoeff (a : V n) : ℝ :=
  (Real.sqrt (1 + ‖a‖ ^ 2) + 1)⁻¹

theorem stretchCoeff_pos (a : V n) : 0 < stretchCoeff a := by
  unfold stretchCoeff
  have : 0 < Real.sqrt (1 + ‖a‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem stretchCoeff_identity (a : V n) :
    2 * stretchCoeff a + stretchCoeff a ^ 2 * ‖a‖ ^ 2 = 1 := by
  unfold stretchCoeff
  set s := Real.sqrt (1 + ‖a‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + ‖a‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hden : s + 1 ≠ 0 := by linarith
  field_simp [hden]
  nlinarith

def stretchMap (a : V n) : V n →ₗ[ℝ] V n where
  toFun u := u + (stretchCoeff a * ⟪a, u⟫) • a
  map_add' u v := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c u := by
    rw [inner_smul_right, RingHom.id_apply, smul_add, smul_smul]
    congr 1
    ring_nf

def stretchInvCoeff (a : V n) : ℝ :=
  (Real.sqrt (1 + ‖a‖ ^ 2) * (Real.sqrt (1 + ‖a‖ ^ 2) + 1))⁻¹

def stretchInv (a : V n) : V n →ₗ[ℝ] V n where
  toFun v := v - (stretchInvCoeff a * ⟪a, v⟫) • a
  map_add' u v := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c u := by
    rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 1
    ring_nf

theorem stretchMap_inv (a : V n) (v : V n) :
    stretchMap a (stretchInv a v) = v := by
  simp only [stretchMap, stretchInv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hcoeff : stretchCoeff a - stretchCoeff a * (stretchInvCoeff a * ‖a‖ ^ 2) - stretchInvCoeff a = 0 := by
    unfold stretchCoeff stretchInvCoeff
    set s := Real.sqrt (1 + ‖a‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = 1 + ‖a‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hden1 : s + 1 ≠ 0 := by linarith
    have hden2 : s ≠ 0 := hs_pos.ne'
    field_simp [hden1, hden2]
    nlinarith
  calc
    v - (stretchInvCoeff a * ⟪a, v⟫) • a +
        (stretchCoeff a * (⟪a, v⟫ - stretchInvCoeff a * ⟪a, v⟫ * ‖a‖ ^ 2)) • a
        = v + ((stretchCoeff a - stretchCoeff a * (stretchInvCoeff a * ‖a‖ ^ 2) -
            stretchInvCoeff a) * ⟪a, v⟫) • a := by
          rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
          congr 2; ring
    _ = v := by rw [hcoeff, zero_mul, zero_smul, add_zero]

theorem stretchInv_map (a : V n) (u : V n) :
    stretchInv a (stretchMap a u) = u := by
  simp only [stretchMap, stretchInv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hcoeff : stretchCoeff a - stretchInvCoeff a - stretchInvCoeff a * (stretchCoeff a * ‖a‖ ^ 2) = 0 := by
    unfold stretchCoeff stretchInvCoeff
    set s := Real.sqrt (1 + ‖a‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = 1 + ‖a‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hden1 : s + 1 ≠ 0 := by linarith
    have hden2 : s ≠ 0 := hs_pos.ne'
    field_simp [hden1, hden2]
    nlinarith
  calc
    u + (stretchCoeff a * ⟪a, u⟫) • a -
        (stretchInvCoeff a * (⟪a, u⟫ + stretchCoeff a * ⟪a, u⟫ * ‖a‖ ^ 2)) • a
        = u + ((stretchCoeff a - stretchInvCoeff a -
            stretchInvCoeff a * (stretchCoeff a * ‖a‖ ^ 2)) * ⟪a, u⟫) • a := by
          rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
          congr 2; ring
    _ = u := by rw [hcoeff, zero_mul, zero_smul, add_zero]

theorem norm_stretchMap (a : V n) (u : V n) :
    ‖stretchMap a u‖ = ‖linGraph (0 : Fin (n + 1)) a u‖ := by
  have hsq : ‖stretchMap a u‖ ^ 2 = ‖u‖ ^ 2 + ⟪a, u⟫ ^ 2 := by
    simp only [stretchMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, real_inner_comm u a,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have h1 := stretchCoeff_identity a
    nlinarith
  have hsq2 : ‖linGraph (0 : Fin (n + 1)) a u‖ ^ 2 = ‖u‖ ^ 2 + ⟪a, u⟫ ^ 2 :=
    norm_sq_insertV 0 u ⟪a, u⟫
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq.trans hsq2.symm)

theorem norm_linGraph_eq_stretch (i : Fin (n + 1)) (a u : V n) :
    ‖linGraph i a u‖ = ‖stretchMap a u‖ := by
  have h1 : ‖linGraph i a u‖ ^ 2 = ‖u‖ ^ 2 + ⟪a, u⟫ ^ 2 := norm_sq_insertV i u ⟪a, u⟫
  have h2 : ‖linGraph (0 : Fin (n + 1)) a u‖ ^ 2 = ‖u‖ ^ 2 + ⟪a, u⟫ ^ 2 := norm_sq_insertV 0 u ⟪a, u⟫
  rw [norm_stretchMap]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

theorem det_stretchMap (a : V n) :
    (stretchMap a).det = Real.sqrt (1 + ‖a‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ |>.toBasis
  rw [← LinearMap.det_toMatrix b]
  let A : Matrix (Fin n) (Fin 1) ℝ := fun k _ => stretchCoeff a * a k
  let B : Matrix (Fin 1) (Fin n) ℝ := fun _ k => a k
  have hmat : LinearMap.toMatrix b b (stretchMap a) = 1 + A * B := by
    ext k j
    rw [LinearMap.toMatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_one]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, stretchMap,
      LinearMap.coe_mk, AddHom.coe_mk, A, B]
    have hinner : ⟪a, EuclideanSpace.single j (1 : ℝ)⟫ = a j := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hinner]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
    rw [PiLp.single_apply]
    split_ifs with hkj
    · subst hkj; ring
    · ring
  rw [hmat, Matrix.det_one_add_mul_comm]
  have h1x1 : ((1 + B * A : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = Real.sqrt (1 + ‖a‖ ^ 2) := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    simp only [A, B]
    have hsum : ∑ k : Fin n, a k * (stretchCoeff a * a k) = stretchCoeff a * ‖a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.norm_eq_abs, sq_abs]; ring
    rw [hsum]
    unfold stretchCoeff
    set s := Real.sqrt (1 + ‖a‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = 1 + ‖a‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hden : s + 1 ≠ 0 := by linarith
    field_simp [hden]
    nlinarith
  rw [Matrix.det_fin_one, h1x1]

/-- Exact scaled Hausdorff measure of a linear graph `u ↦ insertV i u ⟪a, u⟫`. -/
theorem scaled_hausdorff_linGraph (i : Fin (n + 1)) (a : V n) (A : Set (V n)) :
    ENNReal.ofReal (omega n / 2 ^ n) *
        (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (linGraph i a '' A) =
      ENNReal.ofReal (Real.sqrt (1 + ‖a‖ ^ 2)) * volume A := by
  let I : V n → V (n + 1) := fun v => linGraph i a (stretchInv a v)
  have hI_isom : Isometry I := by
    rw [isometry_iff_dist_eq]
    intro v₁ v₂
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : I v₁ - I v₂ = linGraph i a (stretchInv a (v₁ - v₂)) := by
      dsimp only [I, linGraph]
      rw [map_sub, inner_sub_right, insertV_sub]
    rw [hdiff, norm_linGraph_eq_stretch, stretchMap_inv]
  have himg : linGraph i a '' A = I '' (stretchMap a '' A) := by
    rw [← Set.image_comp]
    refine Set.image_congr fun u _ => ?_
    dsimp only [Function.comp_apply, I]
    rw [stretchInv_map]
  rw [himg, hI_isom.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
  have hsc := scaled_hausdorff_eq_volume n
  have hvol : ENNReal.ofReal (omega n / 2 ^ n) *
      (Measure.hausdorffMeasure (n : ℝ) : Measure (V n)) (stretchMap a '' A) =
      volume (stretchMap a '' A) := by
    have := congrArg (fun μ : Measure (V n) => μ (stretchMap a '' A)) hsc
    simpa [smul_apply, smul_eq_mul] using this
  rw [hvol, Measure.addHaar_image_linearMap, det_stretchMap,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Graph map `u ↦ insertV i u (h u)`. -/
def graphMap (i : Fin (n + 1)) (h : V n → ℝ) (u : V n) : V (n + 1) :=
  insertV i u (h u)

theorem graphMap_injective (i : Fin (n + 1)) (h : V n → ℝ) :
    Function.Injective (graphMap i h) := by
  intro u v huv
  have := congrArg (projV i) huv
  simpa [graphMap, projV_insertV] using this

theorem linGraph_injective (i : Fin (n + 1)) (a : V n) :
    Function.Injective (linGraph i a) := by
  intro u v huv
  have := congrArg (projV i) huv
  simpa [linGraph, projV_insertV] using this

/-- Local bi-Lipschitz comparison between `graphMap i h` and its tangent `linGraph i (gradient h u₀)`
on a ball where `‖gradient h u - gradient h u₀‖ ≤ ε`. -/
theorem graphMap_bilip_measure (i : Fin (n + 1)) {h : V n → ℝ} {u₀ : V n} {r ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hh : ∀ u ∈ ball u₀ r, DifferentiableAt ℝ h u)
    (hgrad : ∀ u ∈ ball u₀ r, ‖gradient h u - gradient h u₀‖ ≤ ε)
    {E : Set (V n)} (hE : E ⊆ ball u₀ r) :
    ENNReal.ofReal ((1 - ε) ^ n * Real.sqrt (1 + ‖gradient h u₀‖ ^ 2)) * volume E ≤
      ENNReal.ofReal (omega n / 2 ^ n) *
        (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' E) ∧
    ENNReal.ofReal (omega n / 2 ^ n) *
        (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' E) ≤
      ENNReal.ofReal ((1 + ε) ^ n * Real.sqrt (1 + ‖gradient h u₀‖ ^ 2)) * volume E := by
  let a := gradient h u₀
  -- MVT for g(u) = h(u) - ⟪a, u⟫ on ball u₀ r
  have hmvt : ∀ u ∈ ball u₀ r, ∀ v ∈ ball u₀ r,
      |(h u - h v) - ⟪a, u - v⟫| ≤ ε * ‖u - v‖ := by
    intro u hu v hv
    let g : V n → ℝ := fun w => h w - ⟪a, w⟫
    have hg_diff : ∀ w ∈ ball u₀ r, HasFDerivAt g (fderiv ℝ h w - (innerSL ℝ a)) w := by
      intro w hw
      exact (hh w hw).hasFDerivAt.sub (innerSL ℝ a).hasFDerivAt
    have hg_norm : ∀ w ∈ ball u₀ r, ‖fderiv ℝ g w‖ ≤ ε := by
      intro w hw
      rw [(hg_diff w hw).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ hε0.le fun z => ?_
      change ‖fderiv ℝ h w z - ⟪a, z⟫‖ ≤ ε * ‖z‖
      rw [← inner_gradient_left, ← inner_sub_left, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgrad w hw) (norm_nonneg _))
    have hbound := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hg_diff w hw).differentiableAt) hg_norm (convex_ball u₀ r) hv hu
    have heq : g u - g v = (h u - h v) - ⟪a, u - v⟫ := by
      dsimp only [g]; rw [inner_sub_right]; ring
    simpa [heq, Real.norm_eq_abs] using hbound
  have hcomp_dist : ∀ u ∈ E, ∀ v ∈ E,
      (1 - ε) * ‖linGraph i a u - linGraph i a v‖ ≤ ‖graphMap i h u - graphMap i h v‖ ∧
      ‖graphMap i h u - graphMap i h v‖ ≤ (1 + ε) * ‖linGraph i a u - linGraph i a v‖ := by
    intro u hu v hv
    have hdiff_lin : linGraph i a u - linGraph i a v = linGraph i a (u - v) := by
      unfold linGraph; rw [← insertV_sub, inner_sub_right]
    have hdiff_err : (graphMap i h u - graphMap i h v) - (linGraph i a u - linGraph i a v) =
        insertV i 0 ((h u - h v) - ⟪a, u - v⟫) := by
      unfold graphMap linGraph
      rw [← insertV_sub, ← insertV_sub, ← insertV_sub, sub_self, inner_sub_right]
    have herr_norm : ‖(graphMap i h u - graphMap i h v) - (linGraph i a u - linGraph i a v)‖ ≤
        ε * ‖linGraph i a u - linGraph i a v‖ := by
      rw [hdiff_err]
      have hsq : ‖insertV i (0 : V n) ((h u - h v) - ⟪a, u - v⟫)‖ = |(h u - h v) - ⟪a, u - v⟫| := by
        have h1 := norm_sq_insertV i (0 : V n) ((h u - h v) - ⟪a, u - v⟫)
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
        conv_rhs at h1 => rw [← sq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp h1
      rw [hsq]
      calc
        |(h u - h v) - ⟪a, u - v⟫| ≤ ε * ‖u - v‖ := hmvt u (hE hu) v (hE hv)
        _ ≤ ε * ‖linGraph i a (u - v)‖ :=
            mul_le_mul_of_nonneg_left (norm_le_norm_insertV i (u - v) _) hε0.le
        _ = ε * ‖linGraph i a u - linGraph i a v‖ := by rw [hdiff_lin]
    have htri1 := norm_add_le (linGraph i a u - linGraph i a v)
      ((graphMap i h u - graphMap i h v) - (linGraph i a u - linGraph i a v))
    have htri2 := norm_sub_le (graphMap i h u - graphMap i h v)
      ((graphMap i h u - graphMap i h v) - (linGraph i a u - linGraph i a v))
    simp only [add_sub_cancel, sub_sub_cancel] at htri1 htri2
    exact ⟨by linarith, by linarith⟩
  -- Upper bound via Φ(x) = graphMap i h (projV i x), (1 + ε)-Lipschitz on linGraph i a '' E
  let Φ : V (n + 1) → V (n + 1) := fun x => graphMap i h (projV i x)
  have hΦ_img : Φ '' (linGraph i a '' E) = graphMap i h '' E := by
    rw [← Set.image_comp]
    refine Set.image_congr fun u _ => ?_
    simp [Φ, linGraph, projV_insertV]
  let cUp : ℝ≥0 := ⟨1 + ε, by linarith⟩
  have hΦ_lip : LipschitzOnWith cUp Φ (linGraph i a '' E) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simp only [Φ, linGraph, projV_insertV, dist_eq_norm]
    exact (hcomp_dist u hu v hv).2
  have hupper : ENNReal.ofReal (omega n / 2 ^ n) *
      (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' E) ≤
      ENNReal.ofReal ((1 + ε) ^ n * Real.sqrt (1 + ‖a‖ ^ 2)) * volume E := by
    have h1 := hΦ_lip.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n)
    rw [hΦ_img, ENNReal.rpow_natCast] at h1
    have h2 : ENNReal.ofReal (omega n / 2 ^ n) *
        (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' E) ≤
        ENNReal.ofReal (omega n / 2 ^ n) *
          ((cUp : ℝ≥0∞) ^ n *
            (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (linGraph i a '' E)) := by
      gcongr
    calc
      ENNReal.ofReal (omega n / 2 ^ n) *
          (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' E)
          ≤ ((cUp : ℝ≥0∞) ^ n) *
              (ENNReal.ofReal (omega n / 2 ^ n) *
                (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (linGraph i a '' E)) := by
            refine h2.trans_eq ?_
            rw [← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]
      _ = ENNReal.ofReal ((1 + ε) ^ n) * (ENNReal.ofReal (Real.sqrt (1 + ‖a‖ ^ 2)) * volume E) := by
            rw [scaled_hausdorff_linGraph i a E]
            congr 1
            rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_eq_coe_nnreal (by linarith)]
            rfl
      _ = ENNReal.ofReal ((1 + ε) ^ n * Real.sqrt (1 + ‖a‖ ^ 2)) * volume E := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) n)]
  -- Lower bound via Ψ(x) = linGraph i a (projV i x), (1 - ε)⁻¹-Lipschitz on graphMap i h '' E
  let Ψ : V (n + 1) → V (n + 1) := fun x => linGraph i a (projV i x)
  have hΨ_img : Ψ '' (graphMap i h '' E) = linGraph i a '' E := by
    rw [← Set.image_comp]
    refine Set.image_congr fun u _ => ?_
    simp [Ψ, graphMap, projV_insertV]
  have h1m : 0 < 1 - ε := by linarith
  let cLo : ℝ≥0 := ⟨(1 - ε)⁻¹, inv_nonneg.mpr h1m.le⟩
  have hΨ_lip : LipschitzOnWith cLo Ψ (graphMap i h '' E) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simp only [Ψ, graphMap, projV_insertV, dist_eq_norm]
    change ‖linGraph i a u - linGraph i a v‖ ≤ (1 - ε)⁻¹ * ‖graphMap i h u - graphMap i h v‖
    rw [inv_mul_eq_div, le_div_iff₀' h1m]
    exact (hcomp_dist u hu v hv).1
  have hlower : ENNReal.ofReal ((1 - ε) ^ n * Real.sqrt (1 + ‖a‖ ^ 2)) * volume E ≤
      ENNReal.ofReal (omega n / 2 ^ n) *
        (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' E) := by
    have h1 := hΨ_lip.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n)
    rw [hΨ_img, ENNReal.rpow_natCast] at h1
    have h2 : ENNReal.ofReal (Real.sqrt (1 + ‖a‖ ^ 2)) * volume E ≤
        ENNReal.ofReal ((1 - ε)⁻¹ ^ n) *
          (ENNReal.ofReal (omega n / 2 ^ n) *
            (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' E)) := by
      rw [← scaled_hausdorff_linGraph i a E]
      have h3 : ENNReal.ofReal (omega n / 2 ^ n) *
          (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (linGraph i a '' E) ≤
          ENNReal.ofReal (omega n / 2 ^ n) *
            ((cLo : ℝ≥0∞) ^ n *
              (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' E)) := by
        gcongr
      refine h3.trans_eq ?_
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (omega n / 2 ^ n)), mul_assoc]
      congr 1
      rw [ENNReal.ofReal_pow (inv_nonneg.mpr h1m.le), ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr h1m.le)]
      rfl
    have hmul : ENNReal.ofReal ((1 - ε) ^ n) * (ENNReal.ofReal (Real.sqrt (1 + ‖a‖ ^ 2)) * volume E) ≤
        ENNReal.ofReal ((1 - ε) ^ n) *
          (ENNReal.ofReal ((1 - ε)⁻¹ ^ n) *
            (ENNReal.ofReal (omega n / 2 ^ n) *
              (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' E))) := by
      gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg h1m.le n)] at hmul
    refine hmul.trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg h1m.le n), ← mul_pow,
      mul_inv_cancel₀ h1m.ne', one_pow, ENNReal.ofReal_one, one_mul]
  exact ⟨hlower, hupper⟩

/-- Exact $C^1$ Euclidean graph area formula on any open set `U ⊆ V n`:
`(omega n / 2^n) * μH[n] (graphMap i h '' A) = ∫⁻ u in A, √(1 + ‖gradient h u‖²) du`
for every measurable `A ⊆ U`. -/
theorem scaled_hausdorff_graphMap (i : Fin (n + 1)) {U : Set (V n)} (hU : IsOpen U)
    {h : V n → ℝ} (hh : ContDiffOn ℝ 1 h U) {A : Set (V n)} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    ENNReal.ofReal (omega n / 2 ^ n) *
        (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' A) =
      ∫⁻ u in A, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2)) := by
  -- Continuity of gradient h on U
  have hgrad_cont : ContinuousOn (gradient h) U := by
    have hf : ContinuousOn (fderiv ℝ h) U := by
      have h1 := hh.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
      refine h1.congr fun u hu => ?_
      rw [fderivWithin_of_isOpen hU hu]
    have hgrad_eq : EqOn (gradient h) (fun u => (InnerProductSpace.toDual ℝ (V n)).symm (fderiv ℝ h u)) U :=
      fun _ _ => rfl
    exact ((InnerProductSpace.toDual ℝ (V n)).symm.continuous.comp_continuousOn hf).congr hgrad_eq
  have hJ_meas : Measurable (fun u : V n => ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) := by
    have h1 : Measurable (fderiv ℝ h) := measurable_fderiv ℝ h
    have h2 : Measurable (gradient h) :=
      (InnerProductSpace.toDual ℝ (V n)).symm.continuous.measurable.comp h1
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2)))).measurable.comp h2
  -- Show both inequalities up to factor (1 ± ε)^(n+1) for every ε ∈ (0, 1/2)
  have happrox : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ENNReal.ofReal ((1 - ε) ^ (n + 1)) *
          (∫⁻ u in A, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) ≤
        ENNReal.ofReal (omega n / 2 ^ n) *
          (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' A) ∧
      ENNReal.ofReal (omega n / 2 ^ n) *
          (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' A) ≤
        ENNReal.ofReal ((1 + ε) ^ (n + 1)) *
          (∫⁻ u in A, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) := by
    intro ε hε0 hε1
    -- For each u ∈ U, pick an open ball B(u, r u) ⊆ U where ‖∇h - ∇h(u)‖ ≤ ε
    -- and √(1 + ‖∇h‖²) is within (1 ± ε) of √(1 + ‖∇h(u)‖²)
    have hloc : ∀ u ∈ U, ∃ r : ℝ, 0 < r ∧ ball u r ⊆ U ∧
        (∀ w ∈ ball u r, ‖gradient h w - gradient h u‖ ≤ ε) ∧
        (∀ w ∈ ball u r, (1 - ε) * Real.sqrt (1 + ‖gradient h w‖ ^ 2) ≤ Real.sqrt (1 + ‖gradient h u‖ ^ 2) ∧
          Real.sqrt (1 + ‖gradient h u‖ ^ 2) ≤ (1 + ε) * Real.sqrt (1 + ‖gradient h w‖ ^ 2)) := by
      intro u hu
      have hc : ContinuousAt (gradient h) u := hgrad_cont.continuousAt (hU.mem_nhds hu)
      have hnbhd : {w | ‖gradient h w - gradient h u‖ < ε} ∈ 𝓝 u := by
        have h1 : ContinuousAt (fun w => ‖gradient h w - gradient h u‖) u :=
          (hc.sub continuousAt_const).norm
        exact h1.preimage_mem_nhds (Iio_mem_nhds (by simpa using hε0))
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hu) hnbhd)
      refine ⟨r, hr, fun w hw => (hsub hw).1, fun w hw => (hsub hw).2.le, fun w hw => ?_⟩
      -- Since f(x) = √(1 + ‖x‖²) is 1-Lipschitz, |√(1 + ‖∇h w‖²) - √(1 + ‖∇h u‖²)| ≤ ‖∇h w - ∇h u‖ ≤ ε
      have h1lip : |Real.sqrt (1 + ‖gradient h w‖ ^ 2) - Real.sqrt (1 + ‖gradient h u‖ ^ 2)| ≤ ε := by
        have hlt : ‖gradient h w - gradient h u‖ < ε := (hsub hw).2
        have ha : ‖gradient h w‖ - ‖gradient h u‖ ≤ ‖gradient h w - gradient h u‖ :=
          norm_sub_norm_le _ _
        have hb : ‖gradient h u‖ - ‖gradient h w‖ ≤ ‖gradient h w - gradient h u‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        have hdiff : |‖gradient h w‖ - ‖gradient h u‖| ≤ ε :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        set x := ‖gradient h w‖
        set y := ‖gradient h u‖
        have hx0 : 0 ≤ x := norm_nonneg _
        have hy0 : 0 ≤ y := norm_nonneg _
        have hsx : x ≤ Real.sqrt (1 + x ^ 2) :=
          calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx0).symm
            _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by linarith)
        have hsy : y ≤ Real.sqrt (1 + y ^ 2) :=
          calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy0).symm
            _ ≤ Real.sqrt (1 + y ^ 2) := Real.sqrt_le_sqrt (by linarith)
        have hpos : 0 < Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) := by
          have := Real.sqrt_pos.mpr (by positivity : 0 < 1 + x ^ 2)
          have := Real.sqrt_pos.mpr (by positivity : 0 < 1 + y ^ 2)
          linarith
        have hmul_eq : (Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)) *
            (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) = (x - y) * (x + y) := by
          have hsq1 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
          have hsq2 : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
          nlinarith
        have h1 : |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| *
            (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) = |x - y| * (x + y) := by
          rw [← abs_of_pos hpos, ← abs_mul, hmul_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x + y)]
        have h2 : |x - y| * (x + y) ≤ ε * (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) :=
          mul_le_mul hdiff (by linarith) (by positivity) hε0.le
        nlinarith
      have hge1_w : 1 ≤ Real.sqrt (1 + ‖gradient h w‖ ^ 2) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + ‖gradient h w‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖gradient h w‖])
      have hge1_u : 1 ≤ Real.sqrt (1 + ‖gradient h u‖ ^ 2) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + ‖gradient h u‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖gradient h u‖])
      have habs := abs_le.mp h1lip
      constructor <;> nlinarith
    -- Extract a countable subcover of U via Lindelöf (TopologicalSpace.SecondCountableTopology)
    choose r hr_pos hr_sub hr_grad hr_J using fun u : U => hloc u.1 u.2
    have hcov_U : U ⊆ ⋃ u : U, ball u.1 (r u) := fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩
    obtain ⟨t, ht_count, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable (fun u : U => ball u.1 (r u))
      (fun _ => isOpen_ball)
    -- Index the countable family by ℕ using `disjointed`
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · have hA_empty : A = ∅ := by
        ext x; simp only [mem_empty_iff_false, iff_false]
        intro hx
        have := hcov_U (hAU hx)
        rw [← ht_cov] at this
        simp at this
      subst hA_empty; simp
    · obtain ⟨f, hf⟩ := ht_count.exists_eq_range ht_ne
      let B : ℕ → Set (V n) := fun k => ball (f k).1 (r (f k))
      let D : ℕ → Set (V n) := disjointed fun k => A ∩ B k
      have hD_meas : ∀ k, MeasurableSet (D k) :=
        MeasurableSet.disjointed fun k => hA.inter measurableSet_ball
      have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
      have hD_sub_A : ∀ k, D k ⊆ A := fun k => (disjointed_subset _ k).trans inter_subset_left
      have hD_sub_B : ∀ k, D k ⊆ B k := fun k => (disjointed_subset _ k).trans inter_subset_right
      have hD_union : (⋃ k, D k) = A := by
        rw [iUnion_disjointed]
        refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun x hx => ?_
        have hxU : x ∈ ⋃ u ∈ t, ball u.1 (r u) := ht_cov ▸ hcov_U (hAU hx)
        rcases mem_iUnion₂.mp hxU with ⟨u, hu, hxu⟩
        rw [hf] at hu
        rcases hu with ⟨k, rfl⟩
        exact mem_iUnion.mpr ⟨k, hx, hxu⟩
      -- Apply graphMap_bilip_measure to each disjoint measurable piece D k
      have hpiece : ∀ k : ℕ,
          ENNReal.ofReal ((1 - ε) ^ (n + 1)) *
              (∫⁻ u in D k, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) ≤
            ENNReal.ofReal (omega n / 2 ^ n) *
              (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' D k) ∧
          ENNReal.ofReal (omega n / 2 ^ n) *
              (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' D k) ≤
            ENNReal.ofReal ((1 + ε) ^ (n + 1)) *
              (∫⁻ u in D k, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) := by
        intro k
        have hdiff_ball : ∀ w ∈ B k, DifferentiableAt ℝ h w := fun w hw =>
          (hh.contDiffAt (hU.mem_nhds (hr_sub (f k) hw))).differentiableAt one_ne_zero
        have hbl := graphMap_bilip_measure i hε0 (by linarith) hdiff_ball
          (hr_grad (f k)) (hD_sub_B k)
        have hJ_low : ENNReal.ofReal (1 - ε) *
            (∫⁻ u in D k, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) ≤
            ENNReal.ofReal (Real.sqrt (1 + ‖gradient h (f k).1‖ ^ 2)) * volume (D k) := by
          rw [← lintegral_const_mul _ hJ_meas, ← setLIntegral_const]
          refine setLIntegral_mono' (hD_meas k) fun w hw => ?_
          rw [← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (hr_J (f k) w (hD_sub_B k hw)).1
        have hJ_high : ENNReal.ofReal (Real.sqrt (1 + ‖gradient h (f k).1‖ ^ 2)) * volume (D k) ≤
            ENNReal.ofReal (1 + ε) *
              (∫⁻ u in D k, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) := by
          rw [← lintegral_const_mul _ hJ_meas, ← setLIntegral_const]
          refine setLIntegral_mono' (hD_meas k) fun w hw => ?_
          rw [← ENNReal.ofReal_mul (by linarith)]
          exact ENNReal.ofReal_le_ofReal (hr_J (f k) w (hD_sub_B k hw)).2
        constructor
        · calc
            ENNReal.ofReal ((1 - ε) ^ (n + 1)) *
                (∫⁻ u in D k, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2)))
                = ENNReal.ofReal ((1 - ε) ^ n) *
                    (ENNReal.ofReal (1 - ε) *
                      (∫⁻ u in D k, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2)))) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) n), pow_succ]
            _ ≤ ENNReal.ofReal ((1 - ε) ^ n) *
                  (ENNReal.ofReal (Real.sqrt (1 + ‖gradient h (f k).1‖ ^ 2)) * volume (D k)) := by
                  gcongr
            _ = ENNReal.ofReal ((1 - ε) ^ n * Real.sqrt (1 + ‖gradient h (f k).1‖ ^ 2)) * volume (D k) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) n)]
            _ ≤ ENNReal.ofReal (omega n / 2 ^ n) *
                  (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' D k) := hbl.1
        · calc
            ENNReal.ofReal (omega n / 2 ^ n) *
                (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' D k)
                ≤ ENNReal.ofReal ((1 + ε) ^ n * Real.sqrt (1 + ‖gradient h (f k).1‖ ^ 2)) * volume (D k) := hbl.2
            _ = ENNReal.ofReal ((1 + ε) ^ n) *
                  (ENNReal.ofReal (Real.sqrt (1 + ‖gradient h (f k).1‖ ^ 2)) * volume (D k)) := by
                  rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) n), mul_assoc]
            _ ≤ ENNReal.ofReal ((1 + ε) ^ n) *
                  (ENNReal.ofReal (1 + ε) *
                    (∫⁻ u in D k, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2)))) := by
                  gcongr
            _ = ENNReal.ofReal ((1 + ε) ^ (n + 1)) *
                  (∫⁻ u in D k, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) n), pow_succ]
      -- Sum over k : ℕ using countable additivity on both sides!
      have hG_img_meas : ∀ k, MeasurableSet (graphMap i h '' D k) := by
        intro k
        -- graphMap i h '' D k = (projV i ⁻¹' D k) ∩ (graphMap i h '' U)
        -- Actually even cleaner: graphMap i h is continuous on U, and projV i is continuous left-inverse!
        have heq : graphMap i h '' D k =
            {x : V (n + 1) | projV i x ∈ D k ∧ x i = h (projV i x)} := by
          ext x
          constructor
          · rintro ⟨u, hu, rfl⟩
            simp [graphMap, projV_insertV, insertV_apply_self, hu]
          · rintro ⟨hmem, hx⟩
            refine ⟨projV i x, hmem, ?_⟩
            unfold graphMap
            rw [← hx, insertV_projV]
        rw [heq]
        have hproj_m : Measurable (projV i) := by
          have : Continuous (projV i) :=
            (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
              (PiLp.continuous_apply 2 _ (i.succAbove j)))
          exact this.measurable
        have h1 : MeasurableSet {x : V (n + 1) | projV i x ∈ D k} := hD_meas k |>.preimage hproj_m
        have h2 : MeasurableSet {x : V (n + 1) | projV i x ∈ U ∧ x i = h (projV i x)} := by
          -- {x | projV i x ∈ U} is open, and on it (x i - h (projV i x)) is continuous
          have hopen : IsOpen (projV i ⁻¹' U) :=
            hU.preimage ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
              (PiLp.continuous_apply 2 _ (i.succAbove j))))
          have hcont_on : ContinuousOn (fun x : V (n + 1) => x i - h (projV i x)) (projV i ⁻¹' U) := by
            refine (PiLp.continuous_apply 2 _ i).continuousOn.sub ?_
            exact hh.continuousOn.comp
              ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
                (PiLp.continuous_apply 2 _ (i.succAbove j)))).continuousOn (Subset.rfl)
          have hopen_ne : IsOpen {x : V (n + 1) | projV i x ∈ U ∧ x i ≠ h (projV i x)} := by
            rw [isOpen_iff_mem_nhds]
            intro x ⟨hxU, hxne⟩
            have hc : ContinuousAt (fun z : V (n + 1) => z i - h (projV i z)) x :=
              hcont_on.continuousAt (hopen.mem_nhds hxU)
            have h1 : {z : V (n + 1) | z i - h (projV i z) ≠ 0} ∈ 𝓝 x :=
              hc.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hxne))
            filter_upwards [hopen.mem_nhds hxU, h1] with z hzU hzne
            exact ⟨hzU, sub_ne_zero.mp hzne⟩
          have hset : {x : V (n + 1) | projV i x ∈ U ∧ x i = h (projV i x)} =
              (projV i ⁻¹' U) \ {x : V (n + 1) | projV i x ∈ U ∧ x i ≠ h (projV i x)} := by
            ext x
            simp only [mem_ofPred_eq, Set.mem_sdiff, mem_preimage, not_and, not_not]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩
          rw [hset]
          exact hopen.measurableSet.diff hopen_ne.measurableSet
        have hinter_eq : {x : V (n + 1) | projV i x ∈ D k ∧ x i = h (projV i x)} =
            {x : V (n + 1) | projV i x ∈ D k} ∩ {x : V (n + 1) | projV i x ∈ U ∧ x i = h (projV i x)} := by
          ext x
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hAU (hD_sub_A k h1), h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        rw [hinter_eq]
        exact h1.inter h2
      have hG_disj : Pairwise (Function.onFun Disjoint fun k => graphMap i h '' D k) := by
        intro k₁ k₂ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
        exact Set.disjoint_left.mp (hD_disj hne) hu ((graphMap_injective i h hEq).symm ▸ hv)
      have hsum_G : (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' A) =
          ∑' k, (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' D k) := by
        rw [← hD_union, Set.image_iUnion, measure_iUnion hG_disj hG_img_meas]
      have hsum_L : (∫⁻ u in A, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) =
          ∑' k, ∫⁻ u in D k, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2)) := by
        rw [← hD_union, lintegral_iUnion hD_meas hD_disj]
      rw [hsum_G, hsum_L, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact ⟨tsum_le_tsum fun k => (hpiece k).1, tsum_le_tsum fun k => (hpiece k).2⟩
  -- Pass ε → 0+ in `happrox`
  have hlow_lim : (∫⁻ u in A, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) ≤
      ENNReal.ofReal (omega n / 2 ^ n) *
        (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' A) := by
    have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 - ε) ^ (n + 1)) *
        (∫⁻ u in A, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))))
        (𝓝[>] 0) (𝓝 (∫⁻ u in A, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2)))) := by
      have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 - ε) ^ (n + 1))) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun ε : ℝ => ENNReal.ofReal ((1 - ε) ^ (n + 1))) :=
          ENNReal.continuous_ofReal.comp (by fun_prop)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inl (by norm_num))
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (happrox ε hε.1 hε.2).1
  have hhigh_lim : ENNReal.ofReal (omega n / 2 ^ n) *
        (Measure.hausdorffMeasure (n : ℝ) : Measure (V (n + 1))) (graphMap i h '' A) ≤
      ∫⁻ u in A, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2)) := by
    have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ (n + 1)) *
        (∫⁻ u in A, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))))
        (𝓝[>] 0) (𝓝 (∫⁻ u in A, ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2)))) := by
      have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ (n + 1))) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun ε : ℝ => ENNReal.ofReal ((1 + ε) ^ (n + 1))) :=
          ENNReal.continuous_ofReal.comp (by fun_prop)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inl (by norm_num))
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (happrox ε hε.1 hε.2).2
  exact le_antisymm hhigh_lim hlow_lim

theorem continuous_insertV (i : Fin (n + 1)) :
    Continuous (fun p : V n × ℝ => insertV i p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · have h : (fun p : V n × ℝ => Fin.insertNth (α := fun _ => ℝ) k p.2 (fun m => p.1 m) k) = Prod.snd := by
      ext p; exact Fin.insertNth_apply_same (α := fun _ => ℝ) k p.2 _
    rw [h]; exact continuous_snd
  · have h : (fun p : V n × ℝ => Fin.insertNth (α := fun _ => ℝ) i p.2 (fun m => p.1 m) (i.succAbove j)) =
        (fun u : V n => u j) ∘ Prod.fst := by
      ext p; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i p.2 _ j
    rw [h]; exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_fst

/-- Pushforward characterization of `area Ω` on a graph chart `graphMap i h '' U ⊆ frontier Ω`. -/
theorem area_map_graphMap {Ω : Set (V (n + 1))} (i : Fin (n + 1)) {U : Set (V n)} (hU : IsOpen U)
    {h : V n → ℝ} (hh : ContDiffOn ℝ 1 h U) (hm : Measurable h)
    (hsub : graphMap i h '' U ⊆ frontier Ω) :
    (area Ω).restrict (graphMap i h '' U) =
      Measure.map (graphMap i h)
        ((volume.restrict U).withDensity fun u =>
          ENNReal.ofReal (Real.sqrt (1 + ‖gradient h u‖ ^ 2))) := by
  have hG_meas : Measurable (graphMap i h) :=
    (continuous_insertV i).measurable.comp (measurable_id.prodMk hm)
  refine Measure.ext fun s hs => ?_
  rw [Measure.restrict_apply hs, Measure.map_apply hG_meas hs,
    withDensity_apply _ (hs.preimage hG_meas), Measure.restrict_restrict (hs.preimage hG_meas)]
  have hset : s ∩ graphMap i h '' U = graphMap i h '' (graphMap i h ⁻¹' s ∩ U) := by
    ext x
    constructor
    · rintro ⟨hxs, u, hu, rfl⟩
      exact ⟨u, ⟨hxs, hu⟩, rfl⟩
    · rintro ⟨u, ⟨hxs, hu⟩, rfl⟩
      exact ⟨hxs, u, hu, rfl⟩
  rw [hset]
  have hA_meas : MeasurableSet (graphMap i h ⁻¹' s ∩ U) := (hs.preimage hG_meas).inter hU.measurableSet
  have hA_sub : graphMap i h ⁻¹' s ∩ U ⊆ U := inter_subset_right
  have hfr_sub : graphMap i h '' (graphMap i h ⁻¹' s ∩ U) ⊆ frontier Ω :=
    (Set.image_mono hA_sub).trans hsub
  unfold area
  simp only [Nat.add_sub_cancel, smul_apply, smul_eq_mul,
    Measure.restrict_apply' isClosed_frontier.measurableSet, Set.inter_eq_left.mpr hfr_sub]
  exact scaled_hausdorff_graphMap i hU hh hA_meas hA_sub

/-- Bochner integral change-of-variables formula on a smooth boundary graph chart. -/
theorem integral_graphMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (V (n + 1))} (i : Fin (n + 1)) {U : Set (V n)} (hU : IsOpen U)
    {h : V n → ℝ} (hh : ContDiffOn ℝ 1 h U) (hm : Measurable h)
    (hsub : graphMap i h '' U ⊆ frontier Ω)
    {F : V (n + 1) → E} (hF : AEStronglyMeasurable F ((area Ω).restrict (graphMap i h '' U))) :
    (∫ y in graphMap i h '' U, F y ∂area Ω) =
      ∫ u in U, Real.sqrt (1 + ‖gradient h u‖ ^ 2) • F (graphMap i h u) := by
  have hG_meas : Measurable (graphMap i h) :=
    (continuous_insertV i).measurable.comp (measurable_id.prodMk hm)
  have hmap := area_map_graphMap i hU hh hm hsub
  rw [hmap] at hF ⊢
  rw [integral_map hG_meas.aemeasurable hF]
  have hJ_meas : Measurable (fun u : V n => Real.sqrt (1 + ‖gradient h u‖ ^ 2)) := by
    have h1 : Measurable (fderiv ℝ h) := measurable_fderiv ℝ h
    have h2 : Measurable (gradient h) :=
      (InnerProductSpace.toDual ℝ (V n)).symm.continuous.measurable.comp h1
    exact (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).measurable.comp h2
  exact integral_withDensity_eq_integral_toReal_smul hJ_meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (F ∘ graphMap i h)
    |>.trans (integral_congr_ae (Eventually.of_forall fun u => by
      simp [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]))

end Weyl.MeasureId
