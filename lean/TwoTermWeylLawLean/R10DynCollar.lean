module

public import TwoTermWeylLawLean.R10DynHeatKernel
public import TwoTermWeylLawLean.R10DynGeom

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate Classical

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

private theorem integrable_finsetSum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ## Section 1: Normal-ray identities, collar volume bound, and exact boundary Gaussian integral -/

/-- Along the open smooth collar `{|sd Ω x| < r_c}`, `fderiv ℝ (sd Ω) x (normal Ω x) = -1`. -/
theorem fderiv_sd_normal {Ω : Set (V d)} {r_c : ℝ}
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1)
    {x : V d} (hx : |sd Ω x| ≤ r_c) :
    fderiv ℝ (sd Ω) x (normal Ω x) = -1 := by
  have hev := Variation.normal_eval Ω x (normal Ω x)
  have h1 : ⟪normal Ω x, normal Ω x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, (hcol x hx).2]; norm_num
  linarith

/-- On the open smooth collar `{|sd Ω x| < r_c}`, `fderiv ℝ (normal Ω) x (normal Ω x) = 0`. -/
theorem fderiv_normal_normal {Ω : Set (V d)} {r_c : ℝ}
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1)
    {x : V d} (hx : |sd Ω x| < r_c) :
    fderiv ℝ (normal Ω) x (normal Ω x) = 0 := by
  have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) x := (hcol x hx.le).1
  have hnorm_eq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
  have hnorm_cd : ContDiffAt ℝ ∞ (normal Ω) x := by
    rw [hnorm_eq]
    exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hsd_cd.fderiv_right (by simp))).neg
  have hopen : IsOpen {z : V d | |sd Ω z| < r_c} :=
    isOpen_lt (Collar.sd_cont Ω).abs continuous_const
  have hunit : (fun z => ‖normal Ω z‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    rw [(hcol z hz.le).2]; norm_num
  have hder0 : fderiv ℝ (fun z => ‖normal Ω z‖ ^ 2) x = 0 := by
    rw [hunit.fderiv_eq]; simp
  have hder_sq : HasFDerivAt (fun z => ‖normal Ω z‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (normal Ω x)).comp (fderiv ℝ (normal Ω) x))) x := by
    have h1 := ((hnorm_cd.differentiableAt (by simp)).hasFDerivAt).norm_sq
    refine h1.congr_fderiv ?_
    ext v
    change (2 : ℕ) • ⟪normal Ω x, fderiv ℝ (normal Ω) x v⟫ =
      (2 : ℝ) * ⟪normal Ω x, fderiv ℝ (normal Ω) x v⟫
    simp [nsmul_eq_mul]
  have hsymm : ∀ v w : V d, ⟪fderiv ℝ (normal Ω) x v, w⟫ = ⟪fderiv ℝ (normal Ω) x w, v⟫ := by
    intro v w
    have hsym_sd := hsd_cd.isSymmSndFDerivAt (by simp)
    have hto : ∀ u : V d, ⟪fderiv ℝ (normal Ω) x u, w⟫ = -(fderiv ℝ (fderiv ℝ (sd Ω)) x u w) := by
      intro u
      have hd_g : HasFDerivAt (normal Ω)
          (-((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (sd Ω)) x))) x := by
        rw [hnorm_eq]
        exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
          x ((hsd_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt).neg
      rw [hd_g.fderiv]
      change ⟪-((InnerProductSpace.toDual ℝ (V d)).symm (fderiv ℝ (fderiv ℝ (sd Ω)) x u)), w⟫ = _
      rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    have h1 := hto v
    have h2 : ⟪fderiv ℝ (normal Ω) x w, v⟫ = -(fderiv ℝ (fderiv ℝ (sd Ω)) x w v) := by
      have hd_g : HasFDerivAt (normal Ω)
          (-((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (sd Ω)) x))) x := by
        rw [hnorm_eq]
        exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
          x ((hsd_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt).neg
      rw [hd_g.fderiv]
      change ⟪-((InnerProductSpace.toDual ℝ (V d)).symm (fderiv ℝ (fderiv ℝ (sd Ω)) x w)), v⟫ = _
      rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    rw [h1, h2, hsym_sd v w]
  apply ext_inner_right ℝ
  intro v
  rw [inner_zero_left, hsymm (normal Ω x) v, real_inner_comm]
  have hval := congrArg (fun L => L v) (hder_sq.fderiv.symm.trans hder0)
  change (2 : ℝ) * ⟪normal Ω x, fderiv ℝ (normal Ω) x v⟫ = 0 at hval
  linarith

/-- On the open smooth collar `{|sd Ω x| < r_c}`, `fderiv ℝ (retract Ω) x (normal Ω x) = 0`. -/
theorem fderiv_retract_normal {Ω : Set (V d)} {r_c : ℝ}
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1)
    {x : V d} (hx : |sd Ω x| < r_c) :
    fderiv ℝ (retract Ω) x (normal Ω x) = 0 := by
  have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) x := (hcol x hx.le).1
  have hnorm_cd : ContDiffAt ℝ ∞ (normal Ω) x := by
    have hnorm_eq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
    rw [hnorm_eq]
    exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hsd_cd.fderiv_right (by simp))).neg
  have hd : HasFDerivAt (retract Ω)
      (ContinuousLinearMap.id ℝ (V d) +
        ((sd Ω x) • fderiv ℝ (normal Ω) x + (fderiv ℝ (sd Ω) x).smulRight (normal Ω x))) x := by
    unfold retract
    exact (hasFDerivAt_id x).add
      ((hsd_cd.differentiableAt (by simp)).hasFDerivAt.smul (hnorm_cd.differentiableAt (by simp)).hasFDerivAt)
  rw [hd.fderiv]
  change normal Ω x + (sd Ω x • fderiv ℝ (normal Ω) x (normal Ω x) +
    fderiv ℝ (sd Ω) x (normal Ω x) • normal Ω x) = 0
  rw [fderiv_normal_normal hcol hx, fderiv_sd_normal hcol hx.le, smul_zero, zero_add,
    neg_one_smul, add_neg_cancel]

/-- Helper: global smooth cutoff normal field `η(sd Ω x) * normal Ω x` on `V d`. -/
private theorem collarBump_normal_contDiff {Ω : Set (V d)} {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x) (j : Fin d) :
    ContDiff ℝ ∞ (fun x : V d =>
      ((collarBump r_c hr_c (sd Ω x) * normal Ω x j : ℝ) : ℂ)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |sd Ω x| < r_c
  · have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) x := hcol x hx.le
    have hnorm_cd : ContDiffAt ℝ ∞ (normal Ω) x := by
      have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
        (hsd_cd.fderiv_right (by simp))).neg
    have hcoord_cd : ContDiffAt ℝ ∞ (fun z => normal Ω z j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hnorm_cd
    have hb_cd : ContDiffAt ℝ ∞ (fun z => collarBump r_c hr_c (sd Ω z)) x :=
      (collarBump r_c hr_c).contDiff.contDiffAt.comp x hsd_cd
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (hb_cd.mul hcoord_cd)
  · have hx_gt : r_c / 2 < |sd Ω x| := by linarith [not_lt.mp hx]
    have hopen : IsOpen {z : V d | r_c / 2 < |sd Ω z|} :=
      isOpen_lt continuous_const (Collar.sd_cont Ω).abs
    have hev : (fun z : V d => ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hx_gt] with z hz
      have hb0 : collarBump r_c hr_c (sd Ω z) = 0 :=
        (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hz.le)
      simp [hb0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Helper: divergence identity for a radial collar vector field `g(sd Ω x) * η(sd Ω x) * normal Ω x`. -/
private theorem collar_radial_divergence {Ω : Set (V d)} (hΩ : Domain Ω) {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1)
    {g g' : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t : ℝ, HasDerivAt g (g' t) t)
    {w : Func d} (hw : ContDiff ℝ ∞ w)
    (hw_nor : ∀ x : V d, |sd Ω x| ≤ r_c / 2 → fderiv ℝ w x (normal Ω x) = 0) :
    let X : Fin d → Func d := fun j x =>
      w x * g (sd Ω x) * ((collarBump r_c hr_c (sd Ω x) * normal Ω x j : ℝ) : ℂ)
    (∀ j : Fin d, ContDiff ℝ ∞ (X j)) ∧
    (∀ x : V d, (∑ j : Fin d, partialAt j (X j) x) =
      if |sd Ω x| < r_c then
        w x * (-(g' (sd Ω x)) * ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) +
          g (sd Ω x) * (∑ j : Fin d, partialAt j (fun z => ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x))
      else 0) ∧
    (∑ j : Fin d, ∫ x, partialAt j (X j) x ∂dx Ω) =
      g 0 * ∫ y, w y ∂area Ω := by
  intro X
  have hX_cd : ∀ j : Fin d, ContDiff ℝ ∞ (X j) := fun j => by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |sd Ω x| < r_c
    · have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) x := (hcol x hx.le).1
      exact (hw.contDiffAt.mul (hg.contDiffAt.comp x hsd_cd)).mul
        (collarBump_normal_contDiff hr_c (fun z hz => (hcol z hz).1) j).contDiffAt
    · have hx_gt : r_c / 2 < |sd Ω x| := by linarith [not_lt.mp hx]
      have hopen : IsOpen {z : V d | r_c / 2 < |sd Ω z|} :=
        isOpen_lt continuous_const (Collar.sd_cont Ω).abs
      have hev : X j =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hx_gt] with z hz
        have hb0 : collarBump r_c hr_c (sd Ω z) = 0 :=
          (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hz.le)
        simp [X, hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hsum_pt : ∀ x : V d, (∑ j : Fin d, partialAt j (X j) x) =
      if |sd Ω x| < r_c then
        w x * (-(g' (sd Ω x)) * ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) +
          g (sd Ω x) * (∑ j : Fin d, partialAt j (fun z => ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x))
      else 0 := by
    intro x
    by_cases hx : |sd Ω x| < r_c
    · simp only [hx, ↓reduceIte]
      have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) x := (hcol x hx.le).1
      have hg_cd : ContDiffAt ℝ ∞ (fun z => g (sd Ω z)) x := hg.contDiffAt.comp x hsd_cd
      have hterm : ∀ j : Fin d, partialAt j (X j) x =
          partialAt j w x * g (sd Ω x) * ((collarBump r_c hr_c (sd Ω x) * normal Ω x j : ℝ) : ℂ) +
          w x * partialAt j (fun z => g (sd Ω z)) x * ((collarBump r_c hr_c (sd Ω x) * normal Ω x j : ℝ) : ℂ) +
          w x * g (sd Ω x) * partialAt j (fun z => ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x := by
        intro j
        let b : Func d := fun z => ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)
        have hb_cd : ContDiff ℝ ∞ b := collarBump_normal_contDiff hr_c (fun z hz => (hcol z hz).1) j
        have hd1 := (hw.differentiable (by simp) x).hasFDerivAt.mul (hg_cd.differentiableAt (by simp)).hasFDerivAt
        have hd2 := hd1.mul (hb_cd.differentiable (by simp) x).hasFDerivAt
        change fderiv ℝ ((w * fun z => g (sd Ω z)) * b) x (axis j) = _
        rw [hd2.fderiv]
        change (w x * g (sd Ω x)) * partialAt j b x +
          b x * (w x * partialAt j (fun z => g (sd Ω z)) x + g (sd Ω x) * partialAt j w x) = _
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hvec_eval : ∀ (L : V d →L[ℝ] ℂ),
          (∑ j : Fin d, L (axis j) * ((normal Ω x j : ℝ) : ℂ)) = L (normal Ω x) := fun L => by
        have hdecomp : normal Ω x = ∑ j : Fin d, normal Ω x j • axis j := by
          ext k; simp [axis, EuclideanSpace.single, Pi.single_apply]
        conv_rhs => rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Complex.real_smul, mul_comm]
      have hsum_w : (∑ j : Fin d, partialAt j w x * g (sd Ω x) * ((collarBump r_c hr_c (sd Ω x) * normal Ω x j : ℝ) : ℂ)) = 0 := by
        have hfac : (∑ j : Fin d, partialAt j w x * g (sd Ω x) * ((collarBump r_c hr_c (sd Ω x) * normal Ω x j : ℝ) : ℂ)) =
            g (sd Ω x) * ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) *
              (∑ j : Fin d, fderiv ℝ w x (axis j) * ((normal Ω x j : ℝ) : ℂ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; push_cast; unfold partialAt; ring
        rw [hfac, hvec_eval (fderiv ℝ w x)]
        by_cases hle : |sd Ω x| ≤ r_c / 2
        · rw [hw_nor x hle, mul_zero]
        · have hb0 : collarBump r_c hr_c (sd Ω x) = 0 :=
            (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact (not_le.mp hle).le)
          simp [hb0]
      have hsum_g : (∑ j : Fin d, w x * partialAt j (fun z => g (sd Ω z)) x *
            ((collarBump r_c hr_c (sd Ω x) * normal Ω x j : ℝ) : ℂ)) =
          w x * (-(g' (sd Ω x)) * ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ)) := by
        have hfac : (∑ j : Fin d, w x * partialAt j (fun z => g (sd Ω z)) x *
              ((collarBump r_c hr_c (sd Ω x) * normal Ω x j : ℝ) : ℂ)) =
            w x * ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) *
              (∑ j : Fin d, fderiv ℝ (fun z => g (sd Ω z)) x (axis j) * ((normal Ω x j : ℝ) : ℂ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; push_cast; unfold partialAt; ring
        rw [hfac, hvec_eval (fderiv ℝ (fun z => g (sd Ω z)) x)]
        have hcomp := (hg' (sd Ω x)).hasFDerivAt.comp x (hsd_cd.differentiableAt (by simp)).hasFDerivAt
        change w x * ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * fderiv ℝ (g ∘ sd Ω) x (normal Ω x) = _
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_sd_normal hcol hx.le]
        change w x * ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * ((-1 : ℝ) • g' (sd Ω x)) = _
        simp; ring
      rw [hsum_w, zero_add, hsum_g, ← Finset.mul_sum]
      ring
    · simp only [hx, ↓reduceIte]
      have hx_gt : r_c / 2 < |sd Ω x| := by linarith [not_lt.mp hx]
      have hopen : IsOpen {z : V d | r_c / 2 < |sd Ω z|} :=
        isOpen_lt continuous_const (Collar.sd_cont Ω).abs
      refine Finset.sum_eq_zero fun j _ => ?_
      have hev : X j =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hx_gt] with z hz
        have hb0 : collarBump r_c hr_c (sd Ω z) = 0 :=
          (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hz.le)
        simp [X, hb0]
      change fderiv ℝ (X j) x (axis j) = 0
      rw [hev.fderiv_eq]; simp
  refine ⟨hX_cd, hsum_pt, ?_⟩
  have hdiv : ∀ j : Fin d, (∫ x, partialAt j (X j) x ∂dx Ω) =
      ∫ y, X j y * ((normal Ω y j : ℝ) : ℂ) ∂area Ω := fun j =>
    divergence_theorem hΩ (hX_cd j) j
  simp_rw [hdiv]
  have := area_finite hΩ
  have hint_j : ∀ j : Fin d, Integrable (fun y => X j y * ((normal Ω y j : ℝ) : ℂ)) (area Ω) := fun j =>
    (Boundary.test_mem hΩ j (hX_cd j).continuous).integrable (by norm_num)
  rw [← integral_finsetSum _ fun j _ => hint_j j, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Boundary.wall_ae Ω] with y hy
  have hsd0 : sd Ω y = 0 := sd_boundary hy
  have hb1 : collarBump r_c hr_c 0 = 1 :=
    (collarBump r_c hr_c).one_of_mem_closedBall (mem_closedBall_self (by dsimp [collarBump]; linarith))
  have hnorm1 : (∑ j : Fin d, ((normal Ω y j : ℝ) : ℂ) ^ 2) = 1 := by
    have h1 : (∑ j : Fin d, (normal Ω y j) ^ 2) = 1 := by
      have hsq := normal_norm hΩ hy
      rw [← sq_eq_one_iff.mpr (Or.inl hsq), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    have h2 : (∑ j : Fin d, ((normal Ω y j : ℝ) : ℂ) ^ 2) = (((∑ j : Fin d, (normal Ω y j) ^ 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h2, h1, Complex.ofReal_one]
  calc (∑ j : Fin d, X j y * ((normal Ω y j : ℝ) : ℂ))
      = w y * g 0 * (∑ j : Fin d, ((normal Ω y j : ℝ) : ℂ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [X, hsd0, hb1, one_mul]; ring
    _ = g 0 * w y := by rw [hnorm1]; ring

/-- **Collar Volume Bound**: for any `Domain Ω ⊆ V (n + 1)`, there exists `C_col > 0` such that
`(dx Ω).real {x ∈ Ω | sd Ω x ≤ r} ≤ C_col * r` for ALL `r > 0`! -/
theorem exists_collar_volume_bound {Ω : Set (V (n + 1))} (hΩ : Domain Ω) :
    ∃ C_col : ℝ, 0 < C_col ∧ ∀ r : ℝ, 0 < r →
      (dx Ω).real {x : V (n + 1) | x ∈ Ω ∧ sd Ω x ≤ r} ≤ C_col * r := by
  obtain ⟨r_c, _, hr_c, _, hcol_all⟩ := exists_smooth_collar hΩ
  have hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1 :=
    fun x hx => ⟨(hcol_all x hx).1, (hcol_all x hx).2.1⟩
  have := finite_dx hΩ.2.2.2.1
  have := area_finite hΩ
  -- Uniform bound on |div(η(sd Ω) * normal Ω)| on closure Ω
  let divField : Func (n + 1) := fun x =>
    ∑ j : Fin (n + 1), partialAt j (fun z => ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x
  have hdiv_cd : ContDiff ℝ ∞ divField :=
    ContDiff.sum fun j _ => smooth_partial (collarBump_normal_contDiff hr_c (fun z hz => (hcol z hz).1) j) j
  obtain ⟨M₀, hM₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hdiv_cd.continuous.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdiv_bd : ∀ x ∈ Ω, ‖divField x‖ ≤ M := fun x hx =>
    (hM₀ x (subset_closure hx)).trans (le_max_left _ _)
  let r₀ : ℝ := min (r_c / 8) (1 / (2 * M))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  let V_Ω : ℝ := (dx Ω).real univ
  let A_Ω : ℝ := surf Ω
  let C_col : ℝ := max (2 * Real.exp 1 * (A_Ω + M * V_Ω * Real.exp (-(r_c / (4 * r₀))) + 1)) (V_Ω / r₀ + 1)
  have hC_pos : 0 < C_col := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_col, hC_pos, fun r hr => ?_⟩
  by_cases hle : r ≤ r₀
  · -- Small r ≤ r₀: apply collar_radial_divergence with g(t) = exp(-t / r)!
    let g : ℝ → ℂ := fun t => Complex.exp (-(t : ℂ) / (r : ℂ))
    let g' : ℝ → ℂ := fun t => -(r : ℂ)⁻¹ * Complex.exp (-(t : ℂ) / (r : ℂ))
    have hg_cd : ContDiff ℝ ∞ g := by
      unfold g
      exact ((Complex.ofRealCLM.contDiff.neg).div_const (r : ℂ)).cexp
    have hg_d : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have hl : HasDerivAt (fun s : ℝ => -(s : ℂ) / (r : ℂ)) (-(r : ℂ)⁻¹) t := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).neg).div_const (r : ℂ)
        exact h1.congr_deriv (by simp [div_eq_mul_inv])
      exact (hl.cexp).congr_deriv (by dsimp only [g']; ring)
    obtain ⟨hX_cd, hsum_pt, hdiv_eq⟩ := collar_radial_divergence hΩ hr_c hcol hg_cd hg_d
      (w := fun _ => (1 : ℂ)) contDiff_const (fun _ _ => by simp)
    have hsurf_eq : g 0 * (∫ _y, (1 : ℂ) ∂area Ω) = (A_Ω : ℂ) := by
      simp [g, A_Ω, surf, Complex.real_smul]
    rw [hsurf_eq] at hdiv_eq
    have hsum_int : (∫ x, (∑ j : Fin (n + 1), partialAt j (fun z =>
        (1 : ℂ) * g (sd Ω z) * ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x) ∂dx Ω) =
        (A_Ω : ℂ) := by
      rw [integral_finsetSum _ fun j _ =>
        (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_partial (hX_cd j) j).continuous).integrable (by norm_num)]
      exact hdiv_eq
    -- Take real parts of hsum_int!
    have hre_eq : (∫ x, (∑ j : Fin (n + 1), partialAt j (fun z =>
        (1 : ℂ) * g (sd Ω z) * ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x).re ∂dx Ω) = A_Ω := by
      have h1 : RCLike.re (∫ x, (∑ j : Fin (n + 1), partialAt j (fun z =>
          (1 : ℂ) * g (sd Ω z) * ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x) ∂dx Ω) = A_Ω := by
        simpa using congrArg Complex.re hsum_int
      have hint : Integrable (fun x => ∑ j : Fin (n + 1), partialAt j (fun z =>
          (1 : ℂ) * g (sd Ω z) * ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x) (dx Ω) :=
        integrable_finsetSum' fun j _ =>
          (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_partial (hX_cd j) j).continuous).integrable (by norm_num)
      rwa [← integral_re hint] at h1
    -- Lower bound the real integrand pointwise on Ω!
    let S_r : Set (V (n + 1)) := {x : V (n + 1) | x ∈ Ω ∧ sd Ω x ≤ r}
    have hSr_meas : MeasurableSet S_r :=
      hΩ.2.2.1.measurableSet.inter (isClosed_le (Collar.sd_cont Ω) continuous_const).measurableSet
    have hr_rc : r ≤ r_c / 8 := hle.trans (min_le_left _ _)
    have hr_M : 2 * M * r ≤ 1 := by
      have h1 : r ≤ 1 / (2 * M) := hle.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M)
      rw [mul_div_cancel₀ _ (by positivity)] at h2; exact h2
    have hpt_low : ∀ x ∈ Ω,
        S_r.indicator (fun _ => (2 * r * Real.exp 1)⁻¹) x - M * Real.exp (-(r_c / (4 * r₀))) ≤
          (∑ j : Fin (n + 1), partialAt j (fun z =>
            (1 : ℂ) * g (sd Ω z) * ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x).re := by
      intro x hx
      rw [hsum_pt x]
      have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
      by_cases hlt : |sd Ω x| < r_c
      · simp only [hlt, ↓reduceIte, one_mul]
        have hg_real : g (sd Ω x) = ((Real.exp (-(sd Ω x) / r) : ℝ) : ℂ) := by
          simp only [g, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg]
        have hg'_real : -(g' (sd Ω x)) = (((r⁻¹ * Real.exp (-(sd Ω x) / r)) : ℝ) : ℂ) := by
          simp only [g', neg_mul, neg_neg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp,
            Complex.ofReal_div, Complex.ofReal_neg]
        rw [hg_real, hg'_real]
        have hre_val : (((r⁻¹ * Real.exp (-(sd Ω x) / r) : ℝ) : ℂ) * ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) +
            ((Real.exp (-(sd Ω x) / r) : ℝ) : ℂ) * divField x).re =
            r⁻¹ * Real.exp (-(sd Ω x) / r) * collarBump r_c hr_c (sd Ω x) +
              Real.exp (-(sd Ω x) / r) * (divField x).re := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, zero_mul]
        rw [hre_val]
        have hre_bd : -M ≤ (divField x).re := by
          have h1 := Complex.abs_re_le_norm (divField x)
          have h2 := hdiv_bd x hx
          linarith [neg_abs_le (divField x).re]
        by_cases hcol_in : sd Ω x ≤ r_c / 4
        · -- Inside sd Ω x ≤ r_c / 4: collarBump = 1, so r⁻¹ - M ≥ (2 r)⁻¹!
          have hb1 : collarBump r_c hr_c (sd Ω x) = 1 :=
            (collarBump r_c hr_c).one_of_mem_closedBall (by
              rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; dsimp [collarBump]; exact hcol_in)
          rw [hb1, mul_one]
          have hlow1 : (2 * r)⁻¹ * Real.exp (-(sd Ω x) / r) ≤
              r⁻¹ * Real.exp (-(sd Ω x) / r) + Real.exp (-(sd Ω x) / r) * (divField x).re := by
            have hcoef : (2 * r)⁻¹ ≤ r⁻¹ - M := by
              have : M ≤ (2 * r)⁻¹ := by
                rw [le_inv_comm₀ hM_pos (by positivity)]
                have := hr_M
                rw [inv_eq_one_div]; rw [le_div_iff₀ hM_pos]; linarith
              have hr2 : r⁻¹ = 2 * (2 * r)⁻¹ := by field_simp [hr.ne']
              linarith
            nlinarith [Real.exp_pos (-(sd Ω x) / r)]
          have hlow2 : S_r.indicator (fun _ => (2 * r * Real.exp 1)⁻¹) x ≤ (2 * r)⁻¹ * Real.exp (-(sd Ω x) / r) := by
            by_cases hxs : x ∈ S_r
            · rw [indicator_of_mem hxs]
              have hexp : (Real.exp 1)⁻¹ ≤ Real.exp (-(sd Ω x) / r) := by
                rw [← Real.exp_neg]
                exact Real.exp_le_exp.mpr (by
                  rw [le_div_iff₀ hr]; linarith [hxs.2])
              have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (2 * r)⁻¹)
              calc (2 * r * Real.exp 1)⁻¹ = (2 * r)⁻¹ * (Real.exp 1)⁻¹ := by rw [mul_inv]
                _ ≤ (2 * r)⁻¹ * Real.exp (-(sd Ω x) / r) := hmul
            · rw [indicator_of_notMem hxs]; positivity
          have htail : 0 ≤ M * Real.exp (-(r_c / (4 * r₀))) := by positivity
          linarith
        · -- sd Ω x > r_c / 4: x ∉ S_r and exp(-sd Ω x / r) ≤ exp(-r_c / (4 r₀))!
          have hnot : x ∉ S_r := fun h => hcol_in (h.2.trans (by linarith))
          rw [indicator_of_notMem hnot, zero_sub]
          have hb_nn : 0 ≤ collarBump r_c hr_c (sd Ω x) := (collarBump r_c hr_c).nonneg
          have hexp_le : Real.exp (-(sd Ω x) / r) ≤ Real.exp (-(r_c / (4 * r₀))) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : r_c / (4 * r₀) ≤ r_c / (4 * r) :=
              div_le_div_of_nonneg_left hr_c.le (by positivity) (by linarith)
            have h2 : r_c / (4 * r) ≤ sd Ω x / r := by
              rw [div_le_div_iff₀ (by positivity) hr]; nlinarith [not_le.mp hcol_in]
            rw [neg_div]; linarith
          have hterm1 : 0 ≤ r⁻¹ * Real.exp (-(sd Ω x) / r) * collarBump r_c hr_c (sd Ω x) := by positivity
          have hterm2 : -(M * Real.exp (-(r_c / (4 * r₀)))) ≤ Real.exp (-(sd Ω x) / r) * (divField x).re := by
            have h1 : -(M * Real.exp (-(sd Ω x) / r)) ≤ Real.exp (-(sd Ω x) / r) * (divField x).re := by
              nlinarith [Real.exp_pos (-(sd Ω x) / r)]
            have h2 : M * Real.exp (-(sd Ω x) / r) ≤ M * Real.exp (-(r_c / (4 * r₀))) :=
              mul_le_mul_of_nonneg_left hexp_le hM_pos.le
            linarith
          linarith
      · simp only [hlt, ↓reduceIte, Complex.zero_re]
        have hnot : x ∉ S_r := fun h => hlt (by rw [abs_of_pos hsd_pos]; linarith [h.2])
        rw [indicator_of_notMem hnot, zero_sub]
        have : 0 ≤ M * Real.exp (-(r_c / (4 * r₀))) := by positivity
        linarith
    have hint_lhs : Integrable (fun x => S_r.indicator (fun _ => (2 * r * Real.exp 1)⁻¹) x -
        M * Real.exp (-(r_c / (4 * r₀)))) (dx Ω) :=
      ((integrable_const _).indicator hSr_meas).sub (integrable_const _)
    have hint_rhs : Integrable (fun x => (∑ j : Fin (n + 1), partialAt j (fun z =>
        (1 : ℂ) * g (sd Ω z) * ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x).re) (dx Ω) :=
      (integrable_finsetSum' fun j _ =>
        (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_partial (hX_cd j) j).continuous).integrable (by norm_num)).re
    have hineq := integral_mono_ae hint_lhs hint_rhs ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono hpt_low)
    rw [hre_eq, integral_sub ((integrable_const _).indicator hSr_meas) (integrable_const _),
      integral_indicator_const _ hSr_meas, integral_const, smul_eq_mul, smul_eq_mul] at hineq
    have hmul := mul_le_mul_of_nonneg_left (show (dx Ω).real S_r * (2 * r * Real.exp 1)⁻¹ ≤
        A_Ω + M * V_Ω * Real.exp (-(r_c / (4 * r₀))) by
      change (dx Ω).real S_r * (2 * r * Real.exp 1)⁻¹ - V_Ω * (M * Real.exp (-(r_c / (4 * r₀)))) ≤ A_Ω at hineq
      linarith) (by positivity : (0 : ℝ) ≤ 2 * r * Real.exp 1)
    have hcancel : 2 * r * Real.exp 1 * ((dx Ω).real S_r * (2 * r * Real.exp 1)⁻¹) = (dx Ω).real S_r := by
      field_simp [hr.ne', (Real.exp_pos 1).ne']
    rw [hcancel] at hmul
    have hC1 : 2 * Real.exp 1 * (A_Ω + M * V_Ω * Real.exp (-(r_c / (4 * r₀))) + 1) ≤ C_col := le_max_left _ _
    calc (dx Ω).real S_r ≤ (2 * Real.exp 1 * (A_Ω + M * V_Ω * Real.exp (-(r_c / (4 * r₀))))) * r := by linarith
      _ ≤ C_col * r := by
          refine mul_le_mul_of_nonneg_right ?_ hr.le
          have : 0 ≤ 2 * Real.exp 1 := by positivity
          linarith
  · -- Large r > r₀: trivial from (dx Ω).real ≤ V_Ω ≤ (V_Ω / r₀) * r ≤ C_col * r!
    have hgt : r₀ < r := not_le.mp hle
    have hleV : (dx Ω).real {x : V (n + 1) | x ∈ Ω ∧ sd Ω x ≤ r} ≤ V_Ω :=
      measureReal_mono (subset_univ _)
    have hV_le : V_Ω ≤ (V_Ω / r₀) * r := by
      have h1 : 1 ≤ r / r₀ := (one_le_div hr₀_pos).mpr hgt.le
      have h2 := mul_le_mul_of_nonneg_left h1 (measureReal_nonneg : 0 ≤ V_Ω)
      linarith [show V_Ω * (r / r₀) = (V_Ω / r₀) * r by ring]
    have hC2 : V_Ω / r₀ + 1 ≤ C_col := le_max_right _ _
    have : V_Ω / r₀ ≤ C_col := by linarith
    exact hleV.trans (hV_le.trans (mul_le_mul_of_nonneg_right this hr.le))

/-- **Collar Gaussian Integral Bound**: for any `Domain Ω ⊆ V (n + 1)` and `p ≥ 0`,
`∫ x, (sd Ω x)^p * exp(-(sd Ω x)^2 / L^2) ∂dx Ω ≤ C * L^{p + 1}` for all `0 < L ≤ 1`! -/
theorem collar_gauss_integral_bound {Ω : Set (V (n + 1))} (hΩ : Domain Ω) (p : ℕ) :
    ∃ C_cg : ℝ, 0 < C_cg ∧ ∀ L : ℝ, 0 < L →
      (∫ x, (sd Ω x) ^ p * Real.exp (-((sd Ω x) ^ 2) / L ^ 2) ∂dx Ω) ≤ C_cg * L ^ (p + 1) := by
  obtain ⟨C_col, hC_col, hvol⟩ := exists_collar_volume_bound hΩ
  have := finite_dx hΩ.2.2.2.1
  -- Decompose Ω into shells k * L < sd Ω x ≤ (k + 1) * L for k : ℕ!
  -- Even simpler: by layer-cake / geometric sum over k : ℕ, ∑_{k=0}^∞ ((k+1)^p * exp(-k^2)) * (k+1) * C_col * L^{p+1}!
  have hsum_conv : Summable fun k : ℕ => ((k + 1 : ℝ) ^ (p + 1)) * Real.exp (-((k : ℝ) ^ 2)) := by
    have hgeo : Summable fun k : ℕ => ((1 / 2 : ℝ) ^ k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    -- For large k, (k + 1)^{p + 1} * exp(-k^2) ≤ (1/2)^k!
    have hlim : Tendsto (fun k : ℕ => ((k + 1 : ℝ) ^ (p + 1)) * Real.exp (-((k : ℝ) ^ 2)) / ((1 / 2 : ℝ) ^ k))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (t + 1) ^ (p + 1) * Real.exp (-t)) atTop (𝓝 0) := by
        have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p + 1)).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have h2 := h0.const_mul (Real.exp 1)
        rw [mul_zero] at h2
        refine h2.congr fun t => ?_
        simp only [Function.comp_apply, id_eq]
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hsub : ∀ᶠ k : ℕ in atTop,
          ((k + 1 : ℝ) ^ (p + 1)) * Real.exp (-((k : ℝ) ^ 2)) / ((1 / 2 : ℝ) ^ k) ≤
            ((k : ℝ) + 1) ^ (p + 1) * Real.exp (-(k : ℝ)) := by
        filter_upwards [eventually_ge_atTop 2] with k hk
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hexp_eq : Real.exp (-((k : ℝ) ^ 2)) / ((1 / 2 : ℝ) ^ k) =
            Real.exp (-((k : ℝ) ^ 2) + (k : ℝ) * Real.log 2) := by
          rw [one_div, inv_pow, div_inv_eq_mul, Real.exp_add,
            show Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k by
              rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]]
        rw [mul_div_assoc, hexp_eq]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hlog2 : Real.log 2 ≤ 1 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          exact (Real.log_le_iff_le_exp two_pos).mpr h2
        nlinarith
      exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) hsub
        (h1.comp tendsto_natCast_atTop_atTop)
    have hev : ∀ᶠ k : ℕ in atTop,
        ((k + 1 : ℝ) ^ (p + 1)) * Real.exp (-((k : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ k := by
      filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with k hk
      exact (div_le_one (by positivity)).mp hk.le
    exact Summable.of_norm_bounded_eventually_nat hgeo (hev.mono fun k hk => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hk)
  let S_p : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ (p + 1)) * Real.exp (-((k : ℝ) ^ 2))
  have hSp_pos : 0 < S_p := by
    have h0 : (1 : ℝ) ≤ S_p := by
      have hterm := hsum_conv.le_tsum 0 (fun k _ => by positivity)
      simpa using hterm
    linarith
  refine ⟨C_col * S_p, mul_pos hC_col hSp_pos, fun L hL => ?_⟩
  let A : ℕ → Set (V (n + 1)) := fun k =>
    {x : V (n + 1) | x ∈ Ω ∧ (k : ℝ) * L < sd Ω x ∧ sd Ω x ≤ (k + 1 : ℝ) * L}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k =>
    hΩ.2.2.1.measurableSet.inter
      ((isOpen_lt continuous_const (Collar.sd_cont Ω)).measurableSet.inter
        (isClosed_le (Collar.sd_cont Ω) continuous_const).measurableSet)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁ + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : (k₁ + 1 : ℝ) * L ≤ (k₂ : ℝ) * L := mul_le_mul_of_nonneg_right hk hL.le
      linarith [h1.2.2, h2.2.1]
    · have hk : (k₂ + 1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : (k₂ + 1 : ℝ) * L ≤ (k₁ : ℝ) * L := mul_le_mul_of_nonneg_right hk hL.le
      linarith [h2.2.2, h1.2.1]
  have hA_cover : Ω = ⋃ k : ℕ, A k := by
    ext x
    constructor
    · intro hx
      have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
      let m : ℕ := Nat.ceil (sd Ω x / L)
      have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have hle0 : sd Ω x / L ≤ 0 := by
          have := Nat.le_ceil (sd Ω x / L)
          dsimp only [m] at h0; rw [h0] at this; simpa using this
        exact absurd (div_pos hsd_pos hL) (not_lt.mpr hle0)
      let k : ℕ := m - 1
      have hmk : m = k + 1 := (Nat.sub_add_cancel hm_pos).symm
      refine mem_iUnion.mpr ⟨k, hx, ?_, ?_⟩
      · have hlt : (k : ℝ) < sd Ω x / L := by
          by_contra hnot
          have hge : sd Ω x / L ≤ (k : ℝ) := not_lt.mp hnot
          have hceil : m ≤ k := Nat.ceil_le.mpr hge
          omega
        exact (lt_div_iff₀ hL).mp hlt
      · have hle : sd Ω x / L ≤ (k + 1 : ℝ) := by
          have := Nat.le_ceil (sd Ω x / L)
          dsimp only [m] at hmk; rw [hmk] at this; exact_mod_cast this
        exact (div_le_iff₀ hL).mp hle
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact hk.1
  let f : V (n + 1) → ℝ := fun x => (sd Ω x) ^ p * Real.exp (-((sd Ω x) ^ 2) / L ^ 2)
  have hf_cont : Continuous f :=
    ((Collar.sd_cont Ω).pow p).mul (Real.continuous_exp.comp (((Collar.sd_cont Ω).pow 2).neg.div_const (L ^ 2)))
  have hf_int : Integrable f (dx Ω) := by
    obtain ⟨M, hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hf_cont.continuousOn
    exact (integrable_const M).mono' hf_cont.aestronglyMeasurable
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => hM x (subset_closure hx))
  have hpiece : ∀ k : ℕ, (∫ x in A k, f x ∂dx Ω) ≤
      C_col * L ^ (p + 1) * (((k + 1 : ℝ) ^ (p + 1)) * Real.exp (-((k : ℝ) ^ 2))) := fun k => by
    have hpt : ∀ x ∈ A k, f x ≤ ((k + 1 : ℝ) * L) ^ p * Real.exp (-((k : ℝ) ^ 2)) := fun x hx => by
      have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx.1
      have hpow : (sd Ω x) ^ p ≤ ((k + 1 : ℝ) * L) ^ p :=
        pow_le_pow_left₀ hsd_pos.le hx.2.2 p
      have hexp : Real.exp (-((sd Ω x) ^ 2) / L ^ 2) ≤ Real.exp (-((k : ℝ) ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (sq_pos_of_pos hL)]
        have hkL : (k : ℝ) * L ≤ sd Ω x := hx.2.1.le
        have hsq := pow_le_pow_left₀ (by positivity) hkL 2
        linarith [show ((k : ℝ) * L) ^ 2 = (k : ℝ) ^ 2 * L ^ 2 by ring]
      exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    have hmono : (∫ x in A k, f x ∂dx Ω) ≤
        (dx Ω).real (A k) * (((k + 1 : ℝ) * L) ^ p * Real.exp (-((k : ℝ) ^ 2))) := by
      calc (∫ x in A k, f x ∂dx Ω)
          ≤ ∫ _x in A k, ((k + 1 : ℝ) * L) ^ p * Real.exp (-((k : ℝ) ^ 2)) ∂dx Ω :=
            setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by simp)) (hA_meas k) hpt
        _ = (dx Ω).real (A k) * (((k + 1 : ℝ) * L) ^ p * Real.exp (-((k : ℝ) ^ 2))) := by
            rw [setIntegral_const, smul_eq_mul]
    have hvol_k : (dx Ω).real (A k) ≤ C_col * ((k + 1 : ℝ) * L) :=
      (measureReal_mono (s₁ := A k) (s₂ := {x : V (n + 1) | x ∈ Ω ∧ sd Ω x ≤ (k + 1 : ℝ) * L})
        (fun x hx => ⟨hx.1, hx.2.2⟩)).trans (hvol ((k + 1 : ℝ) * L) (by positivity))
    calc (∫ x in A k, f x ∂dx Ω)
        ≤ (C_col * ((k + 1 : ℝ) * L)) * (((k + 1 : ℝ) * L) ^ p * Real.exp (-((k : ℝ) ^ 2))) :=
          hmono.trans (mul_le_mul_of_nonneg_right hvol_k (by positivity))
      _ = C_col * L ^ (p + 1) * (((k + 1 : ℝ) ^ (p + 1)) * Real.exp (-((k : ℝ) ^ 2))) := by
          rw [mul_pow, pow_succ, pow_succ]; ring
  have hsplit : (∫ x, f x ∂dx Ω) = ∑' k : ℕ, ∫ x in A k, f x ∂dx Ω := by
    have hres : (∫ x, f x ∂dx Ω) = ∫ x in ⋃ k : ℕ, A k, f x ∂dx Ω := by
      rw [← hA_cover]
      unfold dx; rw [Measure.restrict_restrict_of_subset Subset.rfl]
    rw [hres]
    exact integral_iUnion hA_meas hA_disj hf_int.integrableOn
  have hsum_f : Summable fun k : ℕ => ∫ x in A k, f x ∂dx Ω :=
    Summable.of_nonneg_of_le (fun k => setIntegral_nonneg (hA_meas k) fun x hx =>
      mul_nonneg (pow_nonneg ((sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx.1).le p) (Real.exp_pos _).le)
      hpiece (hsum_conv.mul_left (C_col * L ^ (p + 1)))
  rw [hsplit]
  calc (∑' k : ℕ, ∫ x in A k, f x ∂dx Ω)
      ≤ ∑' k : ℕ, C_col * L ^ (p + 1) * (((k + 1 : ℝ) ^ (p + 1)) * Real.exp (-((k : ℝ) ^ 2))) :=
        hsum_f.tsum_le_tsum hpiece (hsum_conv.mul_left _)
    _ = C_col * L ^ (p + 1) * S_p := tsum_mul_left
    _ = C_col * S_p * L ^ (p + 1) := by ring

/-- Boundary sign function `ε_D(y) = -1` on `D` (Dirichlet), `+1` on `frontier Ω \ D` (Neumann). -/
def partSign (D : Set (V d)) (y : V d) : ℝ :=
  if y ∈ D then -1 else 1

theorem partSign_sq (D : Set (V d)) (y : V d) : (partSign D y) ^ 2 = 1 := by
  unfold partSign; split_ifs <;> norm_num

/-- On the open collar `{|sd Ω x| < r_c}`, `x ↦ partSign D (retract Ω x)` is locally constant, hence `C^∞`! -/
theorem partSign_retract_locally_const {Ω D : Set (V d)} (hΩ : Domain Ω) (hD : Partition Ω D)
    {r_c : ℝ} (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω)
    {x : V d} (hx : |sd Ω x| < r_c) :
    (fun z => partSign D (retract Ω z)) =ᶠ[𝓝 x] fun _ => partSign D (retract Ω x) := by
  obtain ⟨δ_sep, hδ_sep, hsep⟩ := partition_sep hΩ hD
  have hopen : IsOpen {z : V d | |sd Ω z| < r_c} :=
    isOpen_lt (Collar.sd_cont Ω).abs continuous_const
  have hret_cont : ContinuousAt (retract Ω) x :=
    (retract_contDiffAt (fun z hz => (hcol z hz).1) hx).continuousAt
  have hev_dist : ∀ᶠ z in 𝓝 x, dist (retract Ω z) (retract Ω x) < δ_sep :=
    (hret_cont.dist continuousAt_const).eventually (gt_mem_nhds (by simpa using hδ_sep))
  filter_upwards [hopen.mem_nhds hx, hev_dist] with z hz hdist
  have hrx_fr : retract Ω x ∈ frontier Ω := (hcol x hx.le).2
  have hrz_fr : retract Ω z ∈ frontier Ω := (hcol z hz.le).2
  unfold partSign
  by_cases h1 : retract Ω x ∈ D
  · have h2 : retract Ω z ∈ D := by
      by_contra hnot
      have hge := hsep (retract Ω x) h1 (retract Ω z) ⟨hrz_fr, hnot⟩
      rw [dist_comm, dist_eq_norm] at hdist
      linarith
    simp [h1, h2]
  · have h2 : retract Ω z ∉ D := by
      intro hzD
      have hge := hsep (retract Ω z) hzD (retract Ω x) ⟨hrx_fr, h1⟩
      rw [dist_eq_norm] at hdist
      linarith
    simp [h1, h2]

theorem partSign_retract_contDiffAt {Ω D : Set (V d)} (hΩ : Domain Ω) (hD : Partition Ω D)
    {r_c : ℝ} (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω)
    {x : V d} (hx : |sd Ω x| < r_c) :
    ContDiffAt ℝ ∞ (fun z => (partSign D (retract Ω z) : ℂ)) x :=
  contDiffAt_const.congr_of_eventuallyEq
    ((partSign_retract_locally_const hΩ hD hcol hx).mono fun _ h => congrArg Complex.ofReal h)

/-- Helper: 1D complex Gaussian tail antiderivative
`cGaussTail α z = (√(π α) / 2) - ∫ t in 0..z, exp(-t² / α)`. -/
def cGaussTail (α : ℂ) (z : ℝ) : ℂ :=
  ((Real.pi : ℂ) * α) ^ (1 / 2 : ℂ) / 2 - ∫ t in (0 : ℝ)..z, Complex.exp (-((t : ℂ) ^ 2) / α)

theorem cGaussTail_zero (α : ℂ) :
    cGaussTail α 0 = ((Real.pi : ℂ) * α) ^ (1 / 2 : ℂ) / 2 := by
  simp [cGaussTail]

theorem cGaussTail_hasDerivAt (α : ℂ) (z : ℝ) :
    HasDerivAt (cGaussTail α) (-Complex.exp (-((z : ℂ) ^ 2) / α)) z := by
  unfold cGaussTail
  have hc : Continuous (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2) / α)) := by fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact ((hasDerivAt_const z _).fun_sub hd).congr_deriv (by ring)

theorem cGaussTail_contDiff (α : ℂ) : ContDiff ℝ ∞ (cGaussTail α) := by
  have hderiv : deriv (cGaussTail α) = fun z : ℝ => -Complex.exp (-((z : ℂ) ^ 2) / α) :=
    funext fun z => (cGaussTail_hasDerivAt α z).deriv
  have hd_cd : ContDiff ℝ ∞ (fun z : ℝ => -Complex.exp (-((z : ℂ) ^ 2) / α)) := by
    have hsq : ContDiff ℝ ∞ (fun z : ℝ => (z : ℂ) ^ 2) := (Complex.ofRealCLM.contDiff).pow 2
    exact ((hsq.neg).div_const α).cexp.neg
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun z => (cGaussTail_hasDerivAt α z).differentiableAt, hderiv ▸ hd_cd⟩

theorem cGaussTail_eq_Ioi {α : ℂ} (hα : 0 < α.re) {z : ℝ} (hz : 0 ≤ z) :
    cGaussTail α z = ∫ t : ℝ in Ioi z, Complex.exp (-((t : ℂ) ^ 2) / α) := by
  have hinv_re : 0 < α⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hα (Complex.normSq_pos.mpr fun h0 => by rw [h0, Complex.zero_re] at hα; linarith)
  have hfull : (∫ t : ℝ in Ioi 0, Complex.exp (-((t : ℂ) ^ 2) / α)) =
      ((Real.pi : ℂ) * α) ^ (1 / 2 : ℂ) / 2 := by
    have h1 := integral_gaussian_complex_Ioi (b := α⁻¹) hinv_re
    have hfun : (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2) / α)) =
        fun t : ℝ => Complex.exp (-α⁻¹ * (t : ℂ) ^ 2) := by
      ext t; congr 1; ring
    rw [hfun, h1, div_inv_eq_mul]
  have hint_Ioi : IntegrableOn (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2) / α)) (Ioi 0) := by
    have hint_all : Integrable (fun t : ℝ => Complex.exp (-α⁻¹ * (t : ℂ) ^ 2)) :=
      (integrable_exp_neg_mul_sq hinv_re).mono'
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-α⁻¹ * (t : ℂ) ^ 2)).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Complex.norm_exp]
          have hre : (-α⁻¹ * (t : ℂ) ^ 2).re = -α⁻¹.re * t ^ 2 := by
            rw [← Complex.ofReal_pow, Complex.mul_re, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          rw [hre])
    have hfun : (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2) / α)) =
        fun t : ℝ => Complex.exp (-α⁻¹ * (t : ℂ) ^ 2) := by ext t; congr 1; ring
    rw [hfun]
    exact hint_all.integrableOn
  have hsplit : (∫ t : ℝ in Ioi 0, Complex.exp (-((t : ℂ) ^ 2) / α)) =
      (∫ t : ℝ in Ioc 0 z, Complex.exp (-((t : ℂ) ^ 2) / α)) +
      (∫ t : ℝ in Ioi z, Complex.exp (-((t : ℂ) ^ 2) / α)) := by
    have hunion : Ioc (0 : ℝ) z ∪ Ioi z = Ioi 0 := Ioc_union_Ioi_eq_Ioi hz
    have hdisj : Disjoint (Ioc (0 : ℝ) z) (Ioi z) := Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1.2 h2
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_Ioi.mono_set (Ioc_subset_Ioi_self)) (hint_Ioi.mono_set (Ioi_subset_Ioi hz))]
  unfold cGaussTail
  rw [← hfull, hsplit, intervalIntegral.integral_of_le hz]
  ring

theorem norm_cGaussTail_le {α : ℂ} (hα : 0 < α.re) {z : ℝ} (hz : 0 ≤ z) :
    ‖cGaussTail α z‖ ≤ Real.sqrt (Real.pi / 2) * (‖α‖ / Real.sqrt α.re) *
      Real.exp (-(z ^ 2) / (2 * (‖α‖ / Real.sqrt α.re) ^ 2)) := by
  let L : ℝ := ‖α‖ / Real.sqrt α.re
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hL_pos : 0 < L := div_pos (norm_pos_iff.mpr hα0) (Real.sqrt_pos.mpr hα)
  have hL_sq : L ^ 2 = ‖α‖ ^ 2 / α.re := by
    dsimp only [L]; rw [div_pow, Real.sq_sqrt hα.le]
  rw [cGaussTail_eq_Ioi hα hz]
  have hnorm_pt : ∀ t : ℝ, ‖Complex.exp (-((t : ℂ) ^ 2) / α)‖ = Real.exp (-(t ^ 2) / L ^ 2) := fun t => by
    rw [Complex.norm_exp]
    congr 1
    rw [Complex.div_re, Complex.neg_re, Complex.neg_im, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, zero_div, add_zero,
      Complex.normSq_eq_norm_sq, hL_sq]
    field_simp [hα.ne', (norm_pos_iff.mpr hα0).ne']
  have hbound_pt : ∀ t ∈ Ioi z, ‖Complex.exp (-((t : ℂ) ^ 2) / α)‖ ≤
      Real.exp (-(z ^ 2) / (2 * L ^ 2)) * Real.exp (-((t - z) ^ 2) / (2 * L ^ 2)) := fun t ht => by
    rw [hnorm_pt, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htz : 0 ≤ t - z := sub_nonneg.mpr (mem_Ioi.mp ht).le
    have hineq : z ^ 2 + (t - z) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    have hden : 0 < 2 * L ^ 2 := by positivity
    rw [show -(z ^ 2) / (2 * L ^ 2) + -((t - z) ^ 2) / (2 * L ^ 2) = -(z ^ 2 + (t - z) ^ 2) / (2 * L ^ 2) by ring,
      show -(t ^ 2) / L ^ 2 = -(2 * t ^ 2) / (2 * L ^ 2) by field_simp [hL_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have hint_rhs : IntegrableOn (fun t : ℝ => Real.exp (-(z ^ 2) / (2 * L ^ 2)) *
      Real.exp (-((t - z) ^ 2) / (2 * L ^ 2))) (Ioi z) := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-(1 / (2 * L ^ 2)) * u ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    have h2 := h1.comp_sub_right z
    refine (h2.const_mul (Real.exp (-(z ^ 2) / (2 * L ^ 2)))).integrableOn.congr_fun (fun t _ => ?_) measurableSet_Ioi
    ring_nf
  have hinv_re : 0 < α⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hα (Complex.normSq_pos.mpr hα0)
  have hint_lhs : IntegrableOn (fun t : ℝ => ‖Complex.exp (-((t : ℂ) ^ 2) / α)‖) (Ioi z) := by
    have h1 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / L ^ 2)) := by
      have := integrable_exp_neg_mul_sq (show 0 < 1 / L ^ 2 by positivity)
      refine this.congr (Eventually.of_forall fun t => ?_)
      dsimp only; congr 1; ring
    exact h1.integrableOn.congr_fun (fun t _ => (hnorm_pt t).symm) measurableSet_Ioi
  calc ‖∫ t : ℝ in Ioi z, Complex.exp (-((t : ℂ) ^ 2) / α)‖
      ≤ ∫ t : ℝ in Ioi z, ‖Complex.exp (-((t : ℂ) ^ 2) / α)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Ioi z, Real.exp (-(z ^ 2) / (2 * L ^ 2)) *
          Real.exp (-((t - z) ^ 2) / (2 * L ^ 2)) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hbound_pt
    _ = Real.exp (-(z ^ 2) / (2 * L ^ 2)) * ∫ t : ℝ in Ioi z, Real.exp (-((t - z) ^ 2) / (2 * L ^ 2)) :=
        integral_const_mul _ _
    _ = Real.exp (-(z ^ 2) / (2 * L ^ 2)) * ∫ u : ℝ in Ioi 0, Real.exp (-(1 / (2 * L ^ 2)) * u ^ 2) := by
        congr 1
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        have htr := integral_sub_right_eq_self (μ := volume)
          (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun v => Real.exp (-(1 / (2 * L ^ 2)) * v ^ 2)) u) z
        rw [← htr]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : z < t
        · have ht0 : 0 < t - z := sub_pos.mpr ht
          simp only [indicator_of_mem (mem_Ioi.mpr ht), indicator_of_mem (mem_Ioi.mpr ht0)]
          congr 1; ring
        · have ht0 : ¬ (0 < t - z) := fun h => ht (sub_pos.mp h)
          simp only [indicator_of_notMem (show t ∉ Ioi z from ht), indicator_of_notMem (show t - z ∉ Ioi 0 from ht0)]
    _ = Real.exp (-(z ^ 2) / (2 * L ^ 2)) * (Real.sqrt (Real.pi / (1 / (2 * L ^ 2))) / 2) := by
        rw [integral_gaussian_Ioi]
    _ = Real.sqrt (Real.pi / 2) * L * Real.exp (-(z ^ 2) / (2 * L ^ 2)) := by
        have hsq : Real.sqrt (Real.pi / (1 / (2 * L ^ 2))) / 2 = Real.sqrt (Real.pi / 2) * L := by
          rw [div_div_eq_mul_div, div_one, show Real.pi * (2 * L ^ 2) = (Real.pi / 2) * (2 * L) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          ring
        rw [hsq]; ring

/-- **Exact Complex Boundary Gaussian Integral Evaluation via Gauss Divergence Theorem**:
for any `Domain Ω ⊆ V (n + 1)`, `Partition Ω D`, smooth weight `ψ : Func (n + 1)`, and `r_c > 0`
from `exists_smooth_collar`, there exists `C > 0` (independent of `α`) such that for EVERY
`α : ℂ` with `0 < α.re` and `L := ‖α‖ / √(α.re) ≤ r_c / 8`:
`‖(4 π α)^{-(n+1)/2} ∫_Ω collarBump(sd Ω x) ψ(retract Ω x) ε_D(retract Ω x) exp(-sd Ω x² / α) dx`
`  - (1/4) (4 π α)^{-n/2} (∫_{∂Ω\D} ψ dS - ∫_D ψ dS)‖ ≤ C * ‖α‖^{-(n+1)/2} * L^2`! -/
theorem collar_boundary_gauss_eval {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol_all : ∀ x : V (n + 1), |sd Ω x| ≤ r_c →
      ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1 ∧ retract Ω x ∈ frontier Ω)
    {ψ : Func (n + 1)} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℂ, 0 < α.re →
      let L : ℝ := ‖α‖ / Real.sqrt α.re
      L ≤ r_c / 8 →
      ‖(4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
          (∫ x, ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
            ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) ∂dx Ω) -
        (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
          ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω)‖ ≤
        C * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 := by
  have hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖normal Ω x‖ = 1 :=
    fun x hx => ⟨(hcol_all x hx).1, (hcol_all x hx).2.1⟩
  have := finite_dx hΩ.2.2.2.1
  have := area_finite hΩ
  -- Smooth globally-defined weight w(x) := collarBump(2 r_c? No, smooth cutoff at 3/4 r_c) * ψ(retract Ω x) * ε_D(retract Ω x)
  let bumpOuter : ContDiffBump (0 : ℝ) := ⟨(3 / 4) * r_c, (7 / 8) * r_c, by positivity, by linarith⟩
  let w : Func (n + 1) := fun x =>
    if |sd Ω x| < r_c then ((bumpOuter (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
      ((partSign D (retract Ω x) : ℝ) : ℂ) else 0
  have hw_cd : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : |sd Ω x| < r_c
    · have hopen : IsOpen {z : V (n + 1) | |sd Ω z| < r_c} :=
        isOpen_lt (Collar.sd_cont Ω).abs continuous_const
      have hev : w =ᶠ[𝓝 x] fun z => ((bumpOuter (sd Ω z) : ℝ) : ℂ) * ψ (retract Ω z) *
          ((partSign D (retract Ω z) : ℝ) : ℂ) :=
        Filter.Eventually.mono (hopen.mem_nhds hx) fun z hz => by simp [w, hz]
      have hsd_cd := (hcol_all x hx.le).1
      have hret_cd := retract_contDiffAt (fun z hz => (hcol_all z hz).1) hx
      have hb_cd : ContDiffAt ℝ ∞ (fun z => ((bumpOuter (sd Ω z) : ℝ) : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp x (bumpOuter.contDiff.contDiffAt.comp x hsd_cd)
      have hψ_cd : ContDiffAt ℝ ∞ (fun z => ψ (retract Ω z)) x := hψ.contDiffAt.comp x hret_cd
      have hsgn_cd := partSign_retract_contDiffAt hΩ hD (fun z hz => ⟨(hcol_all z hz).1, (hcol_all z hz).2.2⟩) hx
      exact ((hb_cd.mul hψ_cd).mul hsgn_cd).congr_of_eventuallyEq hev
    · have hx_gt : (7 / 8) * r_c < |sd Ω x| := by linarith [not_lt.mp hx]
      have hopen : IsOpen {z : V (n + 1) | (7 / 8) * r_c < |sd Ω z|} :=
        isOpen_lt continuous_const (Collar.sd_cont Ω).abs
      have hev : w =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hx_gt] with z hz
        dsimp only [w]
        split_ifs with hlt
        · have hb0 : bumpOuter (sd Ω z) = 0 :=
            bumpOuter.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; dsimp [bumpOuter]; linarith)
          simp [hb0]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw_eq_in : ∀ x : V (n + 1), |sd Ω x| ≤ (3 / 4) * r_c →
      w x = ψ (retract Ω x) * ((partSign D (retract Ω x) : ℝ) : ℂ) := fun x hx => by
    have hlt : |sd Ω x| < r_c := by linarith
    have hb1 : bumpOuter (sd Ω x) = 1 :=
      bumpOuter.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, sub_zero]; dsimp [bumpOuter]; exact hx)
    simp [w, hlt, hb1]
  have hw_nor : ∀ x : V (n + 1), |sd Ω x| ≤ r_c / 2 → fderiv ℝ w x (normal Ω x) = 0 := by
    intro x hx
    have hlt34 : |sd Ω x| < (3 / 4) * r_c := by linarith
    have hopen : IsOpen {z : V (n + 1) | |sd Ω z| < (3 / 4) * r_c} :=
      isOpen_lt (Collar.sd_cont Ω).abs continuous_const
    have hx_rc : |sd Ω x| < r_c := by linarith
    have hsgn := partSign_retract_locally_const hΩ hD (fun z hz => ⟨(hcol_all z hz).1, (hcol_all z hz).2.2⟩) hx_rc
    have hev : w =ᶠ[𝓝 x] fun z => ψ (retract Ω z) * ((partSign D (retract Ω x) : ℝ) : ℂ) := by
      filter_upwards [hopen.mem_nhds hlt34, hsgn] with z hz hsz
      rw [hw_eq_in z hz.le, hsz]
    rw [hev.fderiv_eq]
    have hret_cd := retract_contDiffAt (fun z hz => (hcol_all z hz).1) hx_rc
    have hcomp1 : HasFDerivAt (fun z => ψ (retract Ω z))
        ((fderiv ℝ ψ (retract Ω x)).comp (fderiv ℝ (retract Ω) x)) x :=
      (hψ.differentiable (by simp) (retract Ω x)).hasFDerivAt.comp x (hret_cd.differentiableAt (by simp)).hasFDerivAt
    have hcomp2 := hcomp1.mul_const ((partSign D (retract Ω x) : ℝ) : ℂ)
    rw [hcomp2.fderiv]
    change ((partSign D (retract Ω x) : ℝ) : ℂ) •
      (fderiv ℝ ψ (retract Ω x) (fderiv ℝ (retract Ω) x (normal Ω x))) = 0
    rw [fderiv_retract_normal hcol hx_rc, map_zero, smul_zero]
  -- Uniform bounds on ‖w‖ and ‖div(η * normal)‖ on closure Ω
  let divField : Func (n + 1) := fun x =>
    ∑ j : Fin (n + 1), partialAt j (fun z => ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x
  have hdiv_cd : ContDiff ℝ ∞ divField :=
    ContDiff.sum fun j _ => smooth_partial (collarBump_normal_contDiff hr_c (fun z hz => (hcol z hz).1) j) j
  obtain ⟨Mw₀, hMw₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hw_cd.continuous.continuousOn
  obtain ⟨Md₀, hMd₀⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hdiv_cd.continuous.continuousOn
  let Mw : ℝ := max Mw₀ 0
  let Md : ℝ := max Md₀ 0
  have hMw_nn : 0 ≤ Mw := le_max_right _ _
  have hMd_nn : 0 ≤ Md := le_max_right _ _
  obtain ⟨C_cg, hC_cg, hcg⟩ := collar_gauss_integral_bound hΩ 0
  let C_pre : ℝ := (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2)
  have hCpre_pos : 0 < C_pre := by dsimp only [C_pre]; positivity
  let C : ℝ := C_pre * (Mw * Md * Real.sqrt (Real.pi / 2) * C_cg * Real.sqrt 2) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun α hα => ?_⟩
  intro L hL_le
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hL_pos : 0 < L := div_pos (norm_pos_iff.mpr hα0) (Real.sqrt_pos.mpr hα)
  obtain ⟨hX_cd, hsum_pt, hdiv_eq⟩ := collar_radial_divergence hΩ hr_c hcol
    (cGaussTail_contDiff α) (cGaussTail_hasDerivAt α) hw_cd hw_nor
  -- Evaluate boundary integral ∫ y, w y ∂area Ω = ∫_{∂Ω \ D} ψ - ∫_D ψ
  have hbd_split : (∫ y, w y ∂area Ω) =
      (∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω := by
    have hD_meas : MeasurableSet D := hD.2.1.measurableSet
    have hFD_meas : MeasurableSet (frontier Ω \ D) := isClosed_frontier.measurableSet.diff hD_meas
    have hdisj : Disjoint (frontier Ω \ D) D := Set.disjoint_sdiff_left
    have hunion : (frontier Ω \ D) ∪ D = frontier Ω := Set.sdiff_union_of_subset hD.1
    have hψ_int : Integrable ψ (area Ω) := by
      obtain ⟨Mψ, hMψ⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
      exact (integrable_const Mψ).mono' hψ.continuous.aestronglyMeasurable
        ((Boundary.wall_ae Ω).mono fun y hy => hMψ y (frontier_subset_closure hy))
    have hw_int : Integrable w (area Ω) :=
      (integrable_const Mw).mono' hw_cd.continuous.aestronglyMeasurable
        ((Boundary.wall_ae Ω).mono fun y hy => (hMw₀ y (frontier_subset_closure hy)).trans (le_max_left _ _))
    have hres : (∫ y, w y ∂area Ω) = ∫ y in frontier Ω, w y ∂area Ω := by
      rw [Measure.restrict_eq_self_of_ae_mem (Boundary.wall_ae Ω)]
    rw [hres]
    conv_lhs => rw [← hunion]
    rw [setIntegral_union hdisj hD_meas hw_int.integrableOn hw_int.integrableOn]
    have h1 : (∫ y in frontier Ω \ D, w y ∂area Ω) = ∫ y in frontier Ω \ D, ψ y ∂area Ω := by
      refine setIntegral_congr_fun hFD_meas fun y hy => ?_
      have hsd0 : sd Ω y = 0 := sd_boundary hy.1
      rw [hw_eq_in y (by rw [hsd0, abs_zero]; positivity), retract_frontier hy.1]
      simp [partSign, hy.2]
    have h2 : (∫ y in D, w y ∂area Ω) = -(∫ y in D, ψ y ∂area Ω) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hD_meas fun y hy => ?_
      have hsd0 : sd Ω y = 0 := sd_boundary (hD.1 hy)
      rw [hw_eq_in y (by rw [hsd0, abs_zero]; positivity), retract_frontier (hD.1 hy)]
      simp [partSign, hy]
    rw [h1, h2, sub_eq_add_neg]
  -- Evaluate the prefactor product (4 π α)^{-(n+1)/2} * cGaussTail α 0 = (1/4) (4 π α)^{-n/2}
  have hpref : (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * cGaussTail α 0 =
      (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) := by
    rw [cGaussTail_zero]
    have h4re : 0 < (4 * (Real.pi : ℂ) * α).re := by
      have : (4 * (Real.pi : ℂ) * α).re = 4 * Real.pi * α.re := by simp [mul_assoc]
      rw [this]; positivity
    have h4ne : 4 * (Real.pi : ℂ) * α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at h4re; linarith
    have hpire : 0 < ((Real.pi : ℂ) * α).re := by
      have : ((Real.pi : ℂ) * α).re = Real.pi * α.re := by simp
      rw [this]; positivity
    have hpine : (Real.pi : ℂ) * α ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hpire; linarith
    have hsplit_pow : (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) =
        (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) * (4 * (Real.pi : ℂ) * α) ^ (-(1 / 2 : ℂ)) := by
      rw [← Complex.cpow_add _ _ h4ne]; congr 1; push_cast; ring
    have h4half : (4 * (Real.pi : ℂ) * α) ^ (-(1 / 2 : ℂ)) =
        (1 / 2 : ℂ) * ((Real.pi : ℂ) * α) ^ (-(1 / 2 : ℂ)) := by
      rw [mul_assoc, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        Complex.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4)]
      have h4r : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      rw [h4r]; norm_num
    rw [hsplit_pow, h4half]
    calc (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) * ((1 / 2 : ℂ) * ((Real.pi : ℂ) * α) ^ (-(1 / 2 : ℂ))) *
          (((Real.pi : ℂ) * α) ^ (1 / 2 : ℂ) / 2)
        = (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
          (((Real.pi : ℂ) * α) ^ (-(1 / 2 : ℂ)) * ((Real.pi : ℂ) * α) ^ (1 / 2 : ℂ)) := by ring
      _ = (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) := by
          rw [← Complex.cpow_add _ _ hpine, neg_add_cancel, Complex.cpow_zero, mul_one]
  -- Extract the exact difference from hdiv_eq!
  have hsum_int : (∫ x, (∑ j : Fin (n + 1), partialAt j (fun z =>
      w z * cGaussTail α (sd Ω z) * ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) x) ∂dx Ω) =
      cGaussTail α 0 * ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω) := by
    rw [integral_finsetSum _ fun j _ =>
      (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_partial (hX_cd j) j).continuous).integrable (by norm_num),
      hdiv_eq, hbd_split]
  have hmain_int : Integrable (fun x : V (n + 1) =>
      ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
        ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) (dx Ω) := by
    have heq_m : ∀ x ∈ Ω, ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
        ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) =
        w x * ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) := fun x _ => by
      by_cases hle : |sd Ω x| ≤ r_c / 2
      · rw [hw_eq_in x (by linarith)]; ring
      · have hb0 : collarBump r_c hr_c (sd Ω x) = 0 :=
          (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact (not_le.mp hle).le)
        simp [hb0]
    have hcont : Continuous (fun x : V (n + 1) =>
        w x * ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) := by
      have hc1 := hw_cd.continuous
      have hc2 : Continuous (fun x : V (n + 1) => ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((collarBump r_c hr_c).continuous.comp (Collar.sd_cont Ω))
      have hc3 : Continuous (fun x : V (n + 1) => Complex.exp (-((sd Ω x : ℂ) ^ 2) / α)) :=
        Complex.continuous_exp.comp ((((Complex.continuous_ofReal.comp (Collar.sd_cont Ω)).pow 2).neg).div_const α)
      exact (hc1.mul hc2).mul hc3
    exact ((bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hcont).integrable (by norm_num)).congr
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => (heq_m x hx).symm)
  have herr_int : Integrable (fun x : V (n + 1) => w x * cGaussTail α (sd Ω x) * divField x) (dx Ω) := by
    have hcont : Continuous (fun x : V (n + 1) => w x * cGaussTail α (sd Ω x) * divField x) :=
      (hw_cd.continuous.mul ((cGaussTail_contDiff α).continuous.comp (Collar.sd_cont Ω))).mul hdiv_cd.continuous
    exact (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hcont).integrable (by norm_num)
  have hdiff_eq : (∫ x, ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
        ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) ∂dx Ω) -
      cGaussTail α 0 * ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω) =
      -(∫ x, w x * cGaussTail α (sd Ω x) * divField x ∂dx Ω) := by
    have hcomb : (∫ x, ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
          ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) ∂dx Ω) +
        (∫ x, w x * cGaussTail α (sd Ω x) * divField x ∂dx Ω) =
        cGaussTail α 0 * ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω) := by
      rw [← integral_add hmain_int herr_int, ← hsum_int]
      refine integral_congr_ae ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x _ => ?_)
      dsimp only
      rw [hsum_pt x]
      by_cases hlt : |sd Ω x| < r_c
      · simp only [hlt, ↓reduceIte, neg_neg]
        by_cases hle : |sd Ω x| ≤ r_c / 2
        · rw [hw_eq_in x (by linarith)]; dsimp only [divField]; ring
        · have hb0 : collarBump r_c hr_c (sd Ω x) = 0 :=
            (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact (not_le.mp hle).le)
          simp only [hb0, Complex.ofReal_zero, zero_mul, mul_zero, zero_add]
          dsimp only [divField]; ring
      · simp only [hlt, ↓reduceIte]
        have hx_gt : r_c / 2 < |sd Ω x| := by linarith [not_lt.mp hlt]
        have hb0 : collarBump r_c hr_c (sd Ω x) = 0 :=
          (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx_gt.le)
        have hdiv0 : divField x = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hopen : IsOpen {z : V (n + 1) | r_c / 2 < |sd Ω z|} :=
            isOpen_lt continuous_const (Collar.sd_cont Ω).abs
          have hev : (fun z : V (n + 1) => ((collarBump r_c hr_c (sd Ω z) * normal Ω z j : ℝ) : ℂ)) =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [hopen.mem_nhds hx_gt] with z hz
            have hz0 : collarBump r_c hr_c (sd Ω z) = 0 :=
              (collarBump r_c hr_c).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hz.le)
            simp [hz0]
          change fderiv ℝ _ x (axis j) = 0; rw [hev.fderiv_eq]; simp
        simp [hb0, hdiv0]
    linear_combination hcomb
  -- Bound the error integral!
  have hgoal_rw : (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
        (∫ x, ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
          ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) ∂dx Ω) -
      (1 / 4 : ℂ) * (4 * (Real.pi : ℂ) * α) ^ (-(n : ℂ) / 2) *
        ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω) =
      -((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
        ∫ x, w x * cGaussTail α (sd Ω x) * divField x ∂dx Ω) := by
    rw [← hpref]
    calc (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
          (∫ x, ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
            ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) ∂dx Ω) -
          (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) * cGaussTail α 0 *
            ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω)
        = (4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
          ((∫ x, ((collarBump r_c hr_c (sd Ω x) : ℝ) : ℂ) * ψ (retract Ω x) *
            ((partSign D (retract Ω x) : ℝ) : ℂ) * Complex.exp (-((sd Ω x : ℂ) ^ 2) / α) ∂dx Ω) -
            cGaussTail α 0 * ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω)) := by ring
      _ = -((4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2) *
            ∫ x, w x * cGaussTail α (sd Ω x) * divField x ∂dx Ω) := by rw [hdiff_eq]; ring
  rw [hgoal_rw, norm_neg, norm_mul]
  have hpow_norm : ‖(4 * (Real.pi : ℂ) * α) ^ (-((n + 1 : ℕ) : ℂ) / 2)‖ =
      C_pre * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) := by
    rw [show (-((n + 1 : ℕ) : ℂ) / 2) = (((-((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.mul_rpow (by positivity) (norm_nonneg α)]
  have herr_bd : ‖∫ x, w x * cGaussTail α (sd Ω x) * divField x ∂dx Ω‖ ≤
      (Mw * Md * Real.sqrt (Real.pi / 2) * C_cg * Real.sqrt 2) * L ^ 2 := by
    have hL2_pos : 0 < Real.sqrt 2 * L := by positivity
    have hcg_L := hcg (Real.sqrt 2 * L) hL2_pos
    simp only [pow_zero, one_mul, zero_add, pow_one] at hcg_L
    have hint_g : Integrable (fun x => (Mw * Md * Real.sqrt (Real.pi / 2) * L) *
        Real.exp (-((sd Ω x) ^ 2) / (Real.sqrt 2 * L) ^ 2)) (dx Ω) := by
      have hc : Continuous (fun x : V (n + 1) => (Mw * Md * Real.sqrt (Real.pi / 2) * L) *
          Real.exp (-((sd Ω x) ^ 2) / (Real.sqrt 2 * L) ^ 2)) :=
        continuous_const.mul (Real.continuous_exp.comp (((Collar.sd_cont Ω).pow 2).neg.div_const _))
      obtain ⟨M', hM'⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
      exact (integrable_const M').mono' hc.aestronglyMeasurable
        ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => hM' x (subset_closure hx))
    calc ‖∫ x, w x * cGaussTail α (sd Ω x) * divField x ∂dx Ω‖
        ≤ ∫ x, ‖w x * cGaussTail α (sd Ω x) * divField x‖ ∂dx Ω := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (Mw * Md * Real.sqrt (Real.pi / 2) * L) *
            Real.exp (-((sd Ω x) ^ 2) / (Real.sqrt 2 * L) ^ 2) ∂dx Ω := by
          refine integral_mono_ae herr_int.norm hint_g ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun x hx => ?_)
          dsimp only
          have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
          rw [norm_mul, norm_mul]
          have h1 : ‖w x‖ ≤ Mw := (hMw₀ x (subset_closure hx)).trans (le_max_left _ _)
          have h2 : ‖divField x‖ ≤ Md := (hMd₀ x (subset_closure hx)).trans (le_max_left _ _)
          have h3 := norm_cGaussTail_le hα hsd_pos.le
          have hden : (Real.sqrt 2 * L) ^ 2 = 2 * L ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
          rw [hden]
          calc ‖w x‖ * ‖cGaussTail α (sd Ω x)‖ * ‖divField x‖
              ≤ Mw * (Real.sqrt (Real.pi / 2) * L * Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2))) * Md := by
                have h12 := mul_le_mul h1 h3 (norm_nonneg _) hMw_nn
                exact mul_le_mul h12 h2 (norm_nonneg _) (by positivity)
            _ = (Mw * Md * Real.sqrt (Real.pi / 2) * L) * Real.exp (-((sd Ω x) ^ 2) / (2 * L ^ 2)) := by ring
      _ = (Mw * Md * Real.sqrt (Real.pi / 2) * L) *
            ∫ x, Real.exp (-((sd Ω x) ^ 2) / (Real.sqrt 2 * L) ^ 2) ∂dx Ω := integral_const_mul _ _
      _ ≤ (Mw * Md * Real.sqrt (Real.pi / 2) * L) * (C_cg * (Real.sqrt 2 * L)) :=
          mul_le_mul_of_nonneg_left hcg_L (by positivity)
      _ = (Mw * Md * Real.sqrt (Real.pi / 2) * C_cg * Real.sqrt 2) * L ^ 2 := by ring
  rw [hpow_norm]
  calc C_pre * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * ‖∫ x, w x * cGaussTail α (sd Ω x) * divField x ∂dx Ω‖
      ≤ C_pre * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          ((Mw * Md * Real.sqrt (Real.pi / 2) * C_cg * Real.sqrt 2) * L ^ 2) :=
        mul_le_mul_of_nonneg_left herr_bd (by positivity)
    _ = (C_pre * (Mw * Md * Real.sqrt (Real.pi / 2) * C_cg * Real.sqrt 2)) *
          ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 := by ring
    _ ≤ C * ‖α‖ ^ (-((n + 1 : ℕ) : ℝ) / 2) * L ^ 2 := by
        have h1 : C_pre * (Mw * Md * Real.sqrt (Real.pi / 2) * C_cg * Real.sqrt 2) ≤ C := by
          dsimp only [C]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (sq_nonneg L)

/-! ## Section 2: Scaled smooth mixed-partition lift `liftPartition` and exact `w`-scaled `C^2` bounds -/

/-- Canonical 1D smooth radial bump `η₀ = 1` on `|t| ≤ 1/4`, `= 0` on `|t| ≥ 1/2`. -/
def unitCollarBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Scaled collar weight `a_w(x)` for mixed `Partition Ω D` at collar thickness `w > 0`:
`η₀(sd Ω x / w)` when `retract Ω x ∈ D`, and `(-sd Ω x) * η₀(sd Ω x / w)` when `retract Ω x ∉ D`. -/
def liftPartWeight (Ω D : Set (V d)) (w : ℝ) (x : V d) : ℂ :=
  if retract Ω x ∈ D then ((unitCollarBump (sd Ω x / w) : ℝ) : ℂ)
  else (((-sd Ω x) * unitCollarBump (sd Ω x / w) : ℝ) : ℂ)

/-- Boundary trace value for mixed `Partition Ω D`: `v y` on `D`, `∂_ν v y` on `frontier Ω \ D`. -/
def partTraceVal (Ω D : Set (V d)) (v : Func d) (y : V d) : ℂ :=
  if y ∈ D then v y else fderiv ℝ v y (normal Ω y)

/-- Scaled smooth mixed-partition boundary lift supported in `{|sd Ω x| ≤ w / 2}` matching `v` on `D`
and `∂_ν v` on `frontier Ω \ D`. -/
def liftPartition (Ω D : Set (V d)) (w : ℝ) (v : Func d) (x : V d) : ℂ :=
  if |sd Ω x| < w then liftPartWeight Ω D w x * partTraceVal Ω D v (retract Ω x) else 0

theorem liftPartition_eq_zero_of_le (Ω D : Set (V d)) {w : ℝ} (hw : 0 < w) (v : Func d)
    {x : V d} (hx : w / 2 ≤ |sd Ω x|) :
    liftPartition Ω D w v x = 0 := by
  unfold liftPartition
  split_ifs with hlt
  · have hb0 : unitCollarBump (sd Ω x / w) = 0 :=
      unitCollarBump.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hw]
        dsimp only [unitCollarBump]
        exact (le_div_iff₀ hw).mpr (by linarith))
    simp [liftPartWeight, hb0]
  · rfl

/-- Helper: `liftPartition` is globally `ContDiff ℝ ∞` whenever `0 < w ≤ r_c` and `ContDiff ℝ ∞ v`! -/
theorem liftPartition_contDiff {Ω D : Set (V d)} (hΩ : Domain Ω) (hD : Partition Ω D)
    {r_c w : ℝ} (hw : 0 < w) (hwr : w ≤ r_c)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω)
    {v : Func d} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (liftPartition Ω D w v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |sd Ω x| < w
  · have hx_rc : |sd Ω x| < r_c := lt_of_lt_of_le hx hwr
    have hopen : IsOpen {z : V d | |sd Ω z| < w} := isOpen_lt (Collar.sd_cont Ω).abs continuous_const
    have hsgn := partSign_retract_locally_const hΩ hD hcol hx_rc
    have hsd_cd := (hcol x hx_rc.le).1
    have hret_cd := retract_contDiffAt (fun z hz => (hcol z hz).1) hx_rc
    have hb_cd : ContDiffAt ℝ ∞ (fun z => unitCollarBump (sd Ω z / w)) x :=
      unitCollarBump.contDiff.contDiffAt.comp x (hsd_cd.div_const w)
    by_cases hD_x : retract Ω x ∈ D
    · have hev : liftPartition Ω D w v =ᶠ[𝓝 x]
          fun z => ((unitCollarBump (sd Ω z / w) : ℝ) : ℂ) * v (retract Ω z) := by
        filter_upwards [hopen.mem_nhds hx, hsgn] with z hz hsz
        have hD_z : retract Ω z ∈ D := by
          unfold partSign at hsz; simp only [hD_x, ↓reduceIte] at hsz
          by_contra hnot; simp [hnot] at hsz; norm_num at hsz
        simp [liftPartition, liftPartWeight, partTraceVal, hz, hD_z]
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hb_cd).mul (hv.contDiffAt.comp x hret_cd)).congr_of_eventuallyEq hev
    · have hev : liftPartition Ω D w v =ᶠ[𝓝 x]
          fun z => (((-sd Ω z) * unitCollarBump (sd Ω z / w) : ℝ) : ℂ) *
            fderiv ℝ v (retract Ω z) (normal Ω (retract Ω z)) := by
        filter_upwards [hopen.mem_nhds hx, hsgn] with z hz hsz
        have hD_z : retract Ω z ∉ D := by
          unfold partSign at hsz; simp only [hD_x, ↓reduceIte] at hsz
          intro hmem; simp [hmem] at hsz; norm_num at hsz
        simp [liftPartition, liftPartWeight, partTraceVal, hz, hD_z]
      have hret_fr : retract Ω x ∈ frontier Ω := (hcol x hx_rc.le).2
      have hsd_ret := hΩ.2.2.2.2 _ hret_fr
      have hnorm_ret : ContDiffAt ℝ ∞ (normal Ω) (retract Ω x) := by
        have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
        rw [heq]
        exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
          (hsd_ret.fderiv_right (by simp))).neg
      have htr_cd := ((hv.contDiffAt.fderiv_right (by simp)).comp x hret_cd).clm_apply (hnorm_ret.comp x hret_cd)
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (hsd_cd.neg.mul hb_cd)).mul htr_cd).congr_of_eventuallyEq hev
  · have hx_gt : w / 2 < |sd Ω x| := by linarith [not_lt.mp hx]
    have hopen : IsOpen {z : V d | w / 2 < |sd Ω z|} := isOpen_lt continuous_const (Collar.sd_cont Ω).abs
    have hev : liftPartition Ω D w v =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.Eventually.mono (hopen.mem_nhds hx_gt) fun z hz => liftPartition_eq_zero_of_le Ω D hw v hz.le
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Subtracting `liftPartition` enforces exact `PartitionBC Ω D` on ALL of `frontier Ω`! -/
theorem sub_liftPartition_partitionBC {Ω D : Set (V d)} (hΩ : Domain Ω) (hD : Partition Ω D)
    {r_c w : ℝ} (hw : 0 < w) (hwr : w ≤ r_c)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω)
    {v : Func d} (hv : ContDiff ℝ ∞ v) :
    PartitionBC Ω D (fun x => v x - liftPartition Ω D w v x) := by
  refine ⟨?_, ?_⟩
  · intro y hyD
    have hy_fr : y ∈ frontier Ω := hD.1 hyD
    have hsd0 : sd Ω y = 0 := sd_boundary hy_fr
    have hlt : |sd Ω y| < w := by rw [hsd0, abs_zero]; exact hw
    have hb1 : unitCollarBump (sd Ω y / w) = 1 := by
      rw [hsd0, zero_div]
      exact unitCollarBump.one_of_mem_closedBall (mem_closedBall_self (by dsimp [unitCollarBump]; norm_num))
    simp [liftPartition, liftPartWeight, partTraceVal, hlt, retract_frontier hy_fr, hyD, hb1]
  · intro y hy
    have hy_fr : y ∈ frontier Ω := hy.1
    have hy_nD : y ∉ D := hy.2
    have hsd0 : sd Ω y = 0 := sd_boundary hy_fr
    have hlt : |sd Ω y| < w := by rw [hsd0, abs_zero]; exact hw
    have hlt_rc : |sd Ω y| < r_c := lt_of_lt_of_le hlt hwr
    have hret : retract Ω y = y := retract_frontier hy_fr
    have hlift_cd := liftPartition_contDiff hΩ hD hw hwr hcol hv
    have hsub_d : HasFDerivAt (fun x => v x - liftPartition Ω D w v x)
        (fderiv ℝ v y - fderiv ℝ (liftPartition Ω D w v) y) y :=
      (hv.differentiable (by simp) y).hasFDerivAt.sub (hlift_cd.differentiable (by simp) y).hasFDerivAt
    rw [hsub_d.fderiv]
    change fderiv ℝ v y (normal Ω y) - fderiv ℝ (liftPartition Ω D w v) y (normal Ω y) = 0
    let a : V d → ℂ := fun z => (((-sd Ω z) * unitCollarBump (sd Ω z / w) : ℝ) : ℂ)
    let g : V d → ℂ := fun z => fderiv ℝ v (retract Ω z) (normal Ω (retract Ω z))
    have hopen : IsOpen {z : V d | |sd Ω z| < w} := isOpen_lt (Collar.sd_cont Ω).abs continuous_const
    have hsgn := partSign_retract_locally_const hΩ hD hcol hlt_rc
    have hev : liftPartition Ω D w v =ᶠ[𝓝 y] fun z => a z * g z := by
      filter_upwards [hopen.mem_nhds hlt, hsgn] with z hz hsz
      have hz_nD : retract Ω z ∉ D := by
        unfold partSign at hsz; simp only [hret, hy_nD, ↓reduceIte] at hsz
        intro hmem; simp [hmem] at hsz; norm_num at hsz
      simp [liftPartition, liftPartWeight, partTraceVal, a, g, hz, hz_nD]
    have hsd_cd := (hcol y hlt_rc.le).1
    have ha_cd : ContDiffAt ℝ ∞ a y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (hsd_cd.neg.mul (unitCollarBump.contDiff.contDiffAt.comp y (hsd_cd.div_const w)))
    have hg_cd : ContDiffAt ℝ ∞ g y := by
      have hret_cd := retract_contDiffAt (fun z hz => (hcol z hz).1) hlt_rc
      have hsd_ret := hΩ.2.2.2.2 (retract Ω y) (by rwa [hret])
      have hnorm_ret : ContDiffAt ℝ ∞ (normal Ω) (retract Ω y) := by
        have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
        rw [heq]
        exact ((InnerProductSpace.toDual ℝ (V d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
          (hsd_ret.fderiv_right (by simp))).neg
      exact ((hv.contDiffAt.fderiv_right (by simp)).comp y hret_cd).clm_apply (hnorm_ret.comp y hret_cd)
    have ha0 : a y = 0 := by simp [a, hsd0]
    have hprod_d := (ha_cd.differentiableAt (by simp)).hasFDerivAt.mul (hg_cd.differentiableAt (by simp)).hasFDerivAt
    rw [hev.fderiv_eq]
    change fderiv ℝ v y (normal Ω y) - fderiv ℝ (a * g) y (normal Ω y) = 0
    rw [hprod_d.fderiv]
    change fderiv ℝ v y (normal Ω y) - (a y • fderiv ℝ g y (normal Ω y) + g y • fderiv ℝ a y (normal Ω y)) = 0
    rw [ha0, zero_smul, zero_add]
    have ha_deriv : fderiv ℝ a y (normal Ω y) = 1 := by
      have hsd_d := (hsd_cd.differentiableAt (by simp)).hasFDerivAt
      have hb_d := ((unitCollarBump.contDiff.contDiffAt.comp y (hsd_cd.div_const w)).differentiableAt (by simp)).hasFDerivAt
      have hprod_r := hsd_d.neg.mul hb_d
      have ha_d := Complex.ofRealCLM.hasFDerivAt.comp y hprod_r
      change fderiv ℝ (Complex.ofRealCLM ∘ (-sd Ω * ((unitCollarBump : ℝ → ℝ) ∘ fun x => sd Ω x / w))) y (normal Ω y) = 1
      rw [ha_d.fderiv]
      change Complex.ofRealCLM ((-sd Ω y) • fderiv ℝ _ y (normal Ω y) +
        unitCollarBump (sd Ω y / w) • (-(fderiv ℝ (sd Ω) y (normal Ω y)))) = 1
      have hb1 : unitCollarBump (0 : ℝ) = 1 :=
        unitCollarBump.one_of_mem_closedBall (mem_closedBall_self (by dsimp [unitCollarBump]; norm_num))
      have hval : -(fderiv ℝ (sd Ω) y (normal Ω y)) = 1 := by
        have h1 := Variation.normal_eval Ω y (normal Ω y)
        have h2 := normal_self hΩ hy_fr
        linarith
      rw [hsd0, zero_div, neg_zero, zero_smul, zero_add, hb1, one_smul, hval,
        Complex.ofRealCLM_apply, Complex.ofReal_one]
    rw [ha_deriv, smul_eq_mul, mul_one]
    simp [g, hret]

/-- Conjugation symmetry of `liftPartition`: `conj (liftPartition Ω D w v x) = liftPartition Ω D w (conj ∘ v) x`. -/
theorem liftPartition_conj (Ω D : Set (V d)) (w : ℝ) {v : Func d} (hv : ContDiff ℝ ∞ v) (x : V d) :
    conj (liftPartition Ω D w v x) = liftPartition Ω D w (fun z => conj (v z)) x := by
  unfold liftPartition
  split_ifs with hlt
  · rw [map_mul]
    congr 1
    · unfold liftPartWeight; split_ifs <;> simp [Complex.conj_ofReal]
    · unfold partTraceVal
      split_ifs
      · rfl
      · have hd := (hv.differentiable (by simp) (retract Ω x)).hasFDerivAt
        have hconj_clm : HasFDerivAt (fun z => conj (v z))
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ v (retract Ω x))) (retract Ω x) :=
          Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _ hd
        rw [hconj_clm.fderiv]; rfl
  · simp

/-- Factored helper: 2nd-order single-coordinate chain+Leibniz bound with separate `(A₀, A₁, A₂)` and `(M₀, M₁, M₂)`. -/
private theorem partialAt_two_scaled_bound {x : V (n + 1)} {f a : V (n + 1) → ℂ}
    {g_y : V n → ℂ} {u_map : V (n + 1) → V n} {A₀ A₁ A₂ R1 R2 M₀ M₁ M₂ : ℝ}
    (hA₀_nn : 0 ≤ A₀) (hA₁_nn : 0 ≤ A₁) (hA₂_nn : 0 ≤ A₂)
    (hR1_nn : 0 ≤ R1) (_hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (ha_cd : ContDiffAt ℝ ∞ a x) (hg_cd : ContDiffAt ℝ ∞ g_y 0) (hu_cd : ContDiffAt ℝ ∞ u_map x)
    (hu_x : u_map x = 0)
    (hf_eq : f =ᶠ[𝓝 x] fun z => a z * g_y (u_map z))
    (hg0 : ‖g_y 0‖ ≤ M₀) (hg1 : ‖fderiv ℝ g_y 0‖ ≤ M₁) (hg2 : ‖iteratedFDeriv ℝ 2 g_y 0‖ ≤ M₂)
    (hDu_norm : ‖fderiv ℝ u_map x‖ ≤ R1)
    (hD2u_norm : ∀ e : V (n + 1), ‖e‖ = 1 → ‖fderiv ℝ (fun z => fderiv ℝ u_map z e) x e‖ ≤ R2)
    (i : Fin (n + 1))
    (ha0 : ‖a x‖ ≤ A₀) (ha1 : ‖partialAt i a x‖ ≤ A₁) (ha2 : ‖partialAt i (partialAt i a) x‖ ≤ A₂) :
    ‖partialAt i (partialAt i f) x‖ ≤
      A₂ * M₀ + 2 * A₁ * R1 * M₁ + A₀ * (R1 ^ 2 * M₂ + R2 * M₁) := by
  let G : V (n + 1) → ℂ := fun z => g_y (u_map z)
  let e : V (n + 1) := axis i
  have he_norm : ‖e‖ = 1 := by simp [e, axis]
  have hG_cd : ContDiffAt ℝ ∞ G x := (hu_x.symm ▸ hg_cd).comp x hu_cd
  have hG1_eq : partialAt i G =ᶠ[𝓝 x] fun z => fderiv ℝ g_y (u_map z) (fderiv ℝ u_map z e) := by
    have hg_at : ContDiffAt ℝ ∞ g_y (u_map x) := by rw [hu_x]; exact hg_cd
    have hopen_g := (hg_at.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    have hopen_u := (hu_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [hu_cd.continuousAt.eventually hopen_g, hopen_u] with z hgz huz
    have hd := (hgz.differentiableAt (by norm_num)).hasFDerivAt.comp z (huz.differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (g_y ∘ u_map) z e = _; rw [hd.fderiv]; rfl
  have hG1_bound : ‖partialAt i G x‖ ≤ R1 * M₁ := by
    rw [hG1_eq.eq_of_nhds, hu_x]
    calc ‖fderiv ℝ g_y 0 (fderiv ℝ u_map x e)‖
        ≤ ‖fderiv ℝ g_y 0‖ * ‖fderiv ℝ u_map x e‖ := (fderiv ℝ g_y 0).le_opNorm _
      _ ≤ M₁ * (R1 * ‖e‖) := mul_le_mul hg1 ((fderiv ℝ u_map x).le_opNorm e |>.trans
          (mul_le_mul_of_nonneg_right hDu_norm (norm_nonneg e))) (norm_nonneg _) hM₁
      _ = R1 * M₁ := by rw [he_norm, mul_one, mul_comm]
  have hG2_bound : ‖partialAt i (partialAt i G) x‖ ≤ R1 ^ 2 * M₂ + R2 * M₁ := by
    change ‖fderiv ℝ (partialAt i G) x e‖ ≤ _
    rw [hG1_eq.fderiv_eq]
    have hfdg_cd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g_y (u_map z)) x :=
      ((hu_x.symm ▸ hg_cd).fderiv_right (by simp)).comp x hu_cd
    have hfdu_cd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ u_map z e) x :=
      (hu_cd.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hprod_d := (hfdg_cd.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hfdu_cd.differentiableAt (by simp)).hasFDerivAt
    rw [hprod_d.fderiv]
    change ‖fderiv ℝ g_y (u_map x) (fderiv ℝ (fun z => fderiv ℝ u_map z e) x e) +
        fderiv ℝ (fun z => fderiv ℝ g_y (u_map z)) x e (fderiv ℝ u_map x e)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖fderiv ℝ (fun z => fderiv ℝ g_y (u_map z)) x e (fderiv ℝ u_map x e)‖ ≤ R1 ^ 2 * M₂ := by
      have hcomp_d : HasFDerivAt (fun z => fderiv ℝ g_y (u_map z))
          ((fderiv ℝ (fderiv ℝ g_y) (u_map x)).comp (fderiv ℝ u_map x)) x :=
        (((hu_x.symm ▸ hg_cd).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.comp x
          (hu_cd.differentiableAt (by simp)).hasFDerivAt
      rw [hcomp_d.fderiv, ContinuousLinearMap.comp_apply, hu_x]
      let w₁ := fderiv ℝ u_map x e
      have h2eq : fderiv ℝ (fderiv ℝ g_y) 0 w₁ w₁ = iteratedFDeriv ℝ 2 g_y 0 ![w₁, w₁] := by
        let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V n) ℂ →L[ℝ] ℂ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => V n) ℂ (fun _ => w₁)
        have hfeq : (fun z => fderiv ℝ g_y z w₁) = ev ∘ iteratedFDeriv ℝ 1 g_y := by
          ext z; simp [ev, iteratedFDeriv_one_apply]
        have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 g_y) 0 :=
          (hg_cd.iteratedFDeriv_right (m := 1) (i := 1) (by simp)).differentiableAt one_ne_zero
        have hd_lhs : HasFDerivAt (fun z => fderiv ℝ g_y z w₁)
            ((fderiv ℝ (fderiv ℝ g_y) 0).flip w₁) 0 := by
          have h := ((hg_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
            (hasFDerivAt_const w₁ (0 : V n))
          simpa using h
        have hd_rhs : HasFDerivAt (fun z => fderiv ℝ g_y z w₁)
            (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 1 g_y) 0)) 0 := by
          rw [hfeq]; exact ev.hasFDerivAt.comp 0 hd1.hasFDerivAt
        have huniq := congrArg (fun L => L w₁) (hd_lhs.unique hd_rhs)
        change fderiv ℝ (fderiv ℝ g_y) 0 w₁ w₁ =
          fderiv ℝ (iteratedFDeriv ℝ 1 g_y) 0 w₁ (fun _ => w₁) at huniq
        rw [huniq, iteratedFDeriv_succ_apply_left]
        congr 1; ext j; fin_cases j; rfl
      rw [h2eq]
      have hw1 : ‖w₁‖ ≤ R1 := by
        have := (fderiv ℝ u_map x).le_opNorm e
        rw [he_norm, mul_one] at this; exact this.trans hDu_norm
      calc ‖iteratedFDeriv ℝ 2 g_y 0 ![w₁, w₁]‖
          ≤ ‖iteratedFDeriv ℝ 2 g_y 0‖ * ∏ k : Fin 2, ‖(![w₁, w₁] : Fin 2 → V n) k‖ :=
            (iteratedFDeriv ℝ 2 g_y 0).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 2 g_y 0‖ * (‖w₁‖ * ‖w₁‖) := by simp [Fin.prod_univ_two]
        _ ≤ M₂ * (R1 * R1) := mul_le_mul hg2 (mul_le_mul hw1 hw1 (norm_nonneg _) hR1_nn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM₂
        _ = R1 ^ 2 * M₂ := by ring
    have ht2 : ‖fderiv ℝ g_y (u_map x) (fderiv ℝ (fun z => fderiv ℝ u_map z e) x e)‖ ≤ R2 * M₁ := by
      rw [hu_x]
      calc ‖fderiv ℝ g_y 0 (fderiv ℝ (fun z => fderiv ℝ u_map z e) x e)‖
          ≤ ‖fderiv ℝ g_y 0‖ * ‖fderiv ℝ (fun z => fderiv ℝ u_map z e) x e‖ := (fderiv ℝ g_y 0).le_opNorm _
        _ ≤ M₁ * R2 := mul_le_mul hg1 (hD2u_norm e he_norm) (norm_nonneg _) hM₁
        _ = R2 * M₁ := mul_comm _ _
    linarith
  have hpar1_eq : partialAt i f =ᶠ[𝓝 x] fun z => partialAt i a z * G z + a z * partialAt i G z := by
    have hopen_a := (ha_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    have hopen_G := (hG_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [hf_eq.eventuallyEq_nhds, hopen_a, hopen_G] with z hz haz hGz
    change fderiv ℝ f z e = _
    rw [hz.fderiv_eq]
    have hd := (haz.differentiableAt (by norm_num)).hasFDerivAt.mul (hGz.differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (a * G) z e = _
    rw [hd.fderiv]
    change a z * partialAt i G z + G z * partialAt i a z = _
    ring
  have hpar2_eq : partialAt i (partialAt i f) x =
      partialAt i (partialAt i a) x * G x + 2 * partialAt i a x * partialAt i G x +
      a x * partialAt i (partialAt i G) x := by
    change fderiv ℝ (partialAt i f) x e = _
    rw [hpar1_eq.fderiv_eq]
    have ha1_cd : ContDiffAt ℝ ∞ (partialAt i a) x := (ha_cd.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hG1_cd : ContDiffAt ℝ ∞ (partialAt i G) x := (hG_cd.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hd1 := (ha1_cd.differentiableAt (by simp)).hasFDerivAt.mul (hG_cd.differentiableAt (by simp)).hasFDerivAt
    have hd2 := (ha_cd.differentiableAt (by simp)).hasFDerivAt.mul (hG1_cd.differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (partialAt i a * G + a * partialAt i G) x e = _
    rw [(hd1.add hd2).fderiv]
    change (partialAt i a x * partialAt i G x + G x * partialAt i (partialAt i a) x) +
      (a x * partialAt i (partialAt i G) x + partialAt i G x * partialAt i a x) = _
    ring
  rw [hpar2_eq]
  have hG0 : ‖G x‖ ≤ M₀ := by simp [G, hu_x, hg0]
  have h1 : ‖partialAt i (partialAt i a) x * G x‖ ≤ A₂ * M₀ := by
    rw [norm_mul]; exact mul_le_mul ha2 hG0 (norm_nonneg _) hA₂_nn
  have h2 : ‖2 * partialAt i a x * partialAt i G x‖ ≤ 2 * A₁ * R1 * M₁ := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := mul_le_mul ha1 hG1_bound (norm_nonneg _) hA₁_nn
    nlinarith
  have h3 : ‖a x * partialAt i (partialAt i G) x‖ ≤ A₀ * (R1 ^ 2 * M₂ + R2 * M₁) := by
    rw [norm_mul]
    exact mul_le_mul ha0 hG2_bound (norm_nonneg _) hA₀_nn
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

/-- Factored helper: 1st & 2nd coordinate-wise bounds for `b(z) = unitCollarBump (sd Ω z / w)` at `x`. -/
private theorem scaled_bump_deriv_bounds {Ω : Set (V (n + 1))} {w S1 S2 Bη : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (_hS1 : 1 ≤ S1) (_hS2 : 1 ≤ S2) (hBη : 1 ≤ Bη)
    {x : V (n + 1)} (hsd_cd : ContDiffAt ℝ ∞ (sd Ω) x)
    (hS1_x : ∀ i : Fin (n + 1), |fderiv ℝ (sd Ω) x (axis i)| ≤ S1)
    (hS2_x : ∀ i : Fin (n + 1), |fderiv ℝ (fun z => fderiv ℝ (sd Ω) z (axis i)) x (axis i)| ≤ S2)
    (hη1_bd : ∀ t : ℝ, |deriv unitCollarBump t| ≤ Bη)
    (hη2_bd : ∀ t : ℝ, |deriv (deriv unitCollarBump) t| ≤ Bη) :
    let b : V (n + 1) → ℝ := fun z => unitCollarBump (sd Ω z / w)
    ContDiffAt ℝ ∞ b x ∧
    (∀ i : Fin (n + 1), |fderiv ℝ b x (axis i)| ≤ w⁻¹ * (Bη * S1)) ∧
    (∀ i : Fin (n + 1), |fderiv ℝ (fun z => fderiv ℝ b z (axis i)) x (axis i)| ≤
      w⁻¹ ^ 2 * (Bη * (S1 ^ 2 + S2))) := by
  intro b
  have hη_cd : ContDiff ℝ ∞ (unitCollarBump : ℝ → ℝ) := unitCollarBump.contDiff
  have hη1_cd : ContDiff ℝ ∞ (deriv (unitCollarBump : ℝ → ℝ)) := (contDiff_infty_iff_deriv.mp hη_cd).2
  have hinv_ge1 : 1 ≤ w⁻¹ := (one_le_inv₀ hw).mpr hw1
  have hb_cd : ContDiffAt ℝ ∞ b x := hη_cd.contDiffAt.comp x (hsd_cd.div_const w)
  have hdiv_fderiv : ∀ z : V (n + 1), DifferentiableAt ℝ (sd Ω) z →
      HasFDerivAt (fun u => sd Ω u / w) (w⁻¹ • fderiv ℝ (sd Ω) z) z := fun z hdz => by
    have heq : (fun u : V (n + 1) => sd Ω u / w) = fun u => w⁻¹ • sd Ω u := by
      ext u; simp [div_eq_inv_mul]
    rw [heq]; exact hdz.hasFDerivAt.const_smul w⁻¹
  have hb1_eq : fderiv ℝ b =ᶠ[𝓝 x] fun z =>
      (w⁻¹ * deriv unitCollarBump (sd Ω z / w)) • fderiv ℝ (sd Ω) z := by
    have hopen := (hsd_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [hopen] with z hz
    have h1 := ((hη_cd.differentiable (by simp) (sd Ω z / w)).hasDerivAt).hasFDerivAt.comp z
      (hdiv_fderiv z (hz.differentiableAt (by norm_num)))
    have hb_comp : b = (unitCollarBump : ℝ → ℝ) ∘ fun u => sd Ω u / w := rfl
    rw [hb_comp, h1.fderiv]
    ext v
    change (w⁻¹ * fderiv ℝ (sd Ω) z v) • deriv unitCollarBump (sd Ω z / w) =
      (w⁻¹ * deriv unitCollarBump (sd Ω z / w)) * fderiv ℝ (sd Ω) z v
    simp [smul_eq_mul]; ring
  have hb1_bd : ∀ i : Fin (n + 1), |fderiv ℝ b x (axis i)| ≤ w⁻¹ * (Bη * S1) := fun i => by
    rw [hb1_eq.eq_of_nhds]
    change |w⁻¹ * deriv unitCollarBump (sd Ω x / w) * fderiv ℝ (sd Ω) x (axis i)| ≤ _
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hw)]
    have := mul_le_mul (hη1_bd (sd Ω x / w)) (hS1_x i) (abs_nonneg _) (by linarith)
    nlinarith [inv_pos.mpr hw]
  refine ⟨hb_cd, hb1_bd, fun i => ?_⟩
  have hev : (fun z => fderiv ℝ b z (axis i)) =ᶠ[𝓝 x]
      fun z => (w⁻¹ * deriv unitCollarBump (sd Ω z / w)) * fderiv ℝ (sd Ω) z (axis i) :=
    hb1_eq.mono fun z hz => by dsimp only; rw [hz]; rfl
  rw [hev.fderiv_eq]
  have hd1 : HasFDerivAt (fun z => w⁻¹ * deriv unitCollarBump (sd Ω z / w))
      ((w⁻¹ * deriv (deriv unitCollarBump) (sd Ω x / w) * w⁻¹) • fderiv ℝ (sd Ω) x) x := by
    have hη' := ((hη1_cd.differentiable (by simp) (sd Ω x / w)).hasDerivAt).hasFDerivAt
    have hcomp := (hη'.comp x (hdiv_fderiv x (hsd_cd.differentiableAt (by simp)))).const_mul w⁻¹
    refine hcomp.congr_fderiv ?_
    ext v
    change w⁻¹ * ((w⁻¹ * fderiv ℝ (sd Ω) x v) • deriv (deriv unitCollarBump) (sd Ω x / w)) =
      (w⁻¹ * deriv (deriv unitCollarBump) (sd Ω x / w) * w⁻¹) * fderiv ℝ (sd Ω) x v
    simp [smul_eq_mul]; ring
  have hd2 := ((hsd_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).clm_apply (contDiffAt_const (c := axis i))).differentiableAt one_ne_zero |>.hasFDerivAt
  change |(fderiv ℝ ((fun z => w⁻¹ * deriv unitCollarBump (sd Ω z / w)) *
      (fun z => fderiv ℝ (sd Ω) z (axis i))) x) (axis i)| ≤ _
  rw [(hd1.mul hd2).fderiv]
  change |w⁻¹ * deriv unitCollarBump (sd Ω x / w) * fderiv ℝ (fun z => fderiv ℝ (sd Ω) z (axis i)) x (axis i) +
    fderiv ℝ (sd Ω) x (axis i) * ((w⁻¹ * deriv (deriv unitCollarBump) (sd Ω x / w) * w⁻¹) * fderiv ℝ (sd Ω) x (axis i))| ≤ _
  refine (abs_add_le _ _).trans ?_
  have ht1 : |w⁻¹ * deriv unitCollarBump (sd Ω x / w) * fderiv ℝ (fun z => fderiv ℝ (sd Ω) z (axis i)) x (axis i)| ≤
      w⁻¹ ^ 2 * (Bη * S2) := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hw)]
    have hle1 : w⁻¹ ≤ w⁻¹ ^ 2 := by nlinarith
    have h12 := mul_le_mul (hη1_bd (sd Ω x / w)) (hS2_x i) (abs_nonneg _) (by linarith)
    have : w⁻¹ * (|deriv unitCollarBump (sd Ω x / w)| * |fderiv ℝ (fun z => fderiv ℝ (sd Ω) z (axis i)) x (axis i)|) ≤
        w⁻¹ ^ 2 * (Bη * S2) := mul_le_mul hle1 h12 (by positivity) (by positivity)
    linarith
  have ht2 : |fderiv ℝ (sd Ω) x (axis i) * ((w⁻¹ * deriv (deriv unitCollarBump) (sd Ω x / w) * w⁻¹) *
      fderiv ℝ (sd Ω) x (axis i))| ≤ w⁻¹ ^ 2 * (Bη * S1 ^ 2) := by
    have heq : fderiv ℝ (sd Ω) x (axis i) * ((w⁻¹ * deriv (deriv unitCollarBump) (sd Ω x / w) * w⁻¹) *
        fderiv ℝ (sd Ω) x (axis i)) = w⁻¹ ^ 2 * (deriv (deriv unitCollarBump) (sd Ω x / w) * (fderiv ℝ (sd Ω) x (axis i)) ^ 2) := by ring
    rw [heq, abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.mpr hw)), abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hη2_bd (sd Ω x / w)) (pow_le_pow_left₀ (abs_nonneg _) (hS1_x i) 2) (by positivity) (by linarith))
      (by positivity)
  linarith

private theorem alg_dir_bound {w S1 S2 Bη R1 R2 M₀ M₁ M₂ K_sd : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hS1 : 1 ≤ S1) (hS2 : 1 ≤ S2) (hBη : 1 ≤ Bη)
    (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hK_eq : K_sd = 3 * Bη * (S1 ^ 2 + S2) + 2 * Bη * S1 + S1 + S2 + 2) :
    w⁻¹ ^ 2 * (Bη * (S1 ^ 2 + S2)) * M₀ + 2 * (w⁻¹ * (Bη * S1)) * R1 * M₁ +
      1 * (R1 ^ 2 * M₂ + R2 * M₁) ≤
      K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * (w⁻¹ ^ 2 * M₀ + w⁻¹ * M₁ + M₂) := by
  have hinv : 1 ≤ w⁻¹ := (one_le_inv₀ hw).mpr hw1
  have hK_nn : 0 ≤ K_sd := by rw [hK_eq]; positivity
  have hc0 : Bη * (S1 ^ 2 + S2) ≤ K_sd := by rw [hK_eq]; nlinarith [sq_nonneg S1]
  have hc1 : Bη * S1 ≤ K_sd := by rw [hK_eq]; nlinarith [sq_nonneg S1]
  have hc2 : 1 ≤ K_sd := by rw [hK_eq]; nlinarith [sq_nonneg S1]
  have hR : 1 ≤ 1 + 2 * R1 + R1 ^ 2 + R2 := by nlinarith
  have h1 : w⁻¹ ^ 2 * (Bη * (S1 ^ 2 + S2)) * M₀ ≤ K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * (w⁻¹ ^ 2 * M₀) := by
    have hK : Bη * (S1 ^ 2 + S2) ≤ K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) :=
      hc0.trans (le_mul_of_one_le_right hK_nn hR)
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ w⁻¹ ^ 2 * M₀)
    linarith
  have h2 : 2 * (w⁻¹ * (Bη * S1)) * R1 * M₁ + R2 * M₁ ≤
      K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * (w⁻¹ * M₁) := by
    have h2a : 2 * (Bη * S1) * R1 ≤ K_sd * (2 * R1) := by nlinarith
    have h2b : R2 * M₁ ≤ K_sd * R2 * (w⁻¹ * M₁) := by
      have h1' : R2 ≤ K_sd * R2 := by nlinarith
      have h2' : M₁ ≤ w⁻¹ * M₁ := le_mul_of_one_le_left hM₁ hinv
      exact mul_le_mul h1' h2' hM₁ (by positivity)
    have h2a' : 2 * (w⁻¹ * (Bη * S1)) * R1 * M₁ ≤ K_sd * (2 * R1) * (w⁻¹ * M₁) := by
      have := mul_le_mul_of_nonneg_right h2a (by positivity : (0 : ℝ) ≤ w⁻¹ * M₁)
      linarith
    have h2c : K_sd * (2 * R1) + K_sd * R2 ≤ K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) := by
      have : 0 ≤ K_sd * (1 + R1 ^ 2) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right h2c (by positivity : (0 : ℝ) ≤ w⁻¹ * M₁)
    linarith
  have h3 : R1 ^ 2 * M₂ ≤ K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * M₂ := by
    have hK : R1 ^ 2 ≤ K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) := by nlinarith
    exact mul_le_mul_of_nonneg_right hK hM₂
  linarith

private theorem alg_neu_bound {w S1 S2 Bη R1 R2 M₀ M₁ M₂ K_sd : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hS1 : 1 ≤ S1) (hS2 : 1 ≤ S2) (hBη : 1 ≤ Bη)
    (hR1 : 1 ≤ R1) (hR2 : 1 ≤ R2) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hK_eq : K_sd = 3 * Bη * (S1 ^ 2 + S2) + 2 * Bη * S1 + S1 + S2 + 2) :
    w⁻¹ * K_sd * M₀ + 2 * (S1 + Bη * S1) * R1 * M₁ + w * (R1 ^ 2 * M₂ + R2 * M₁) ≤
      K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * (w⁻¹ * M₀ + M₁ + w * M₂) := by
  have hK_nn : 0 ≤ K_sd := by rw [hK_eq]; positivity
  have hK1 : 1 ≤ K_sd := by rw [hK_eq]; nlinarith [sq_nonneg S1]
  have ha1_le : S1 + Bη * S1 ≤ K_sd := by rw [hK_eq]; nlinarith [sq_nonneg S1]
  have hR : 1 ≤ 1 + 2 * R1 + R1 ^ 2 + R2 := by nlinarith
  have h1 : w⁻¹ * K_sd * M₀ ≤ K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * (w⁻¹ * M₀) := by
    have hK := le_mul_of_one_le_right hK_nn hR
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ w⁻¹ * M₀)
    linarith
  have h2 : 2 * (S1 + Bη * S1) * R1 * M₁ + w * (R2 * M₁) ≤
      K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * M₁ := by
    have h2a : 2 * (S1 + Bη * S1) * R1 ≤ K_sd * (2 * R1) := by nlinarith
    have h2b : w * R2 ≤ K_sd * R2 := by nlinarith
    have h2c : K_sd * (2 * R1) + K_sd * R2 ≤ K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) := by
      have : 0 ≤ K_sd * (1 + R1 ^ 2) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right (show 2 * (S1 + Bη * S1) * R1 + w * R2 ≤
      K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) by linarith) hM₁
    linarith
  have h3 : w * (R1 ^ 2 * M₂) ≤ K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * (w * M₂) := by
    have hK : R1 ^ 2 ≤ K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) := by nlinarith
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ w * M₂)
    linarith
  linarith

/-- Factored helper: 1st & 2nd coordinate-wise bounds for Neumann weight `a(z) = ((-sd Ω z) * b z : ℂ)`. -/
private theorem scaled_neumann_weight_bounds {Ω : Set (V (n + 1))} {w S1 S2 Bη K_sd : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hS1 : 1 ≤ S1) (hS2 : 1 ≤ S2) (hBη : 1 ≤ Bη)
    (hK_eq : K_sd = 3 * Bη * (S1 ^ 2 + S2) + 2 * Bη * S1 + S1 + S2 + 2)
    {x : V (n + 1)} (hx : |sd Ω x| ≤ w / 2) (hsd_cd : ContDiffAt ℝ ∞ (sd Ω) x)
    (hS1_x : ∀ i : Fin (n + 1), |fderiv ℝ (sd Ω) x (axis i)| ≤ S1)
    (hS2_x : ∀ i : Fin (n + 1), |fderiv ℝ (fun z => fderiv ℝ (sd Ω) z (axis i)) x (axis i)| ≤ S2)
    {b : V (n + 1) → ℝ} (hb_cd : ContDiffAt ℝ ∞ b x) (hb0_bd : |b x| ≤ 1)
    (hb1_bd : ∀ i : Fin (n + 1), |fderiv ℝ b x (axis i)| ≤ w⁻¹ * (Bη * S1))
    (hb2_bd : ∀ i : Fin (n + 1), |fderiv ℝ (fun z => fderiv ℝ b z (axis i)) x (axis i)| ≤
      w⁻¹ ^ 2 * (Bη * (S1 ^ 2 + S2))) (i : Fin (n + 1)) :
    let a : Func (n + 1) := fun z => (((-sd Ω z) * b z : ℝ) : ℂ)
    ‖a x‖ ≤ w ∧ ‖partialAt i a x‖ ≤ S1 + Bη * S1 ∧ ‖partialAt i (partialAt i a) x‖ ≤ w⁻¹ * K_sd := by
  intro a
  have hinv_ge1 : 1 ≤ w⁻¹ := (one_le_inv₀ hw).mpr hw1
  have ha0 : ‖a x‖ ≤ w := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
    calc |sd Ω x| * |b x| ≤ (w / 2) * 1 := mul_le_mul hx hb0_bd (abs_nonneg _) (by linarith)
      _ ≤ w := by linarith
  let ar : V (n + 1) → ℝ := fun z => (-sd Ω z) * b z
  have har_cd : ContDiffAt ℝ ∞ ar x := hsd_cd.neg.mul hb_cd
  have har1_eq : (fun z => fderiv ℝ ar z (axis i)) =ᶠ[𝓝 x] fun z =>
      (-(fderiv ℝ (sd Ω) z (axis i))) * b z + (-sd Ω z) * fderiv ℝ b z (axis i) := by
    have hopen1 := (hsd_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    have hopen2 := (hb_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [hopen1, hopen2] with z h1 h2
    have hd := (h1.differentiableAt (by norm_num)).hasFDerivAt.neg.mul (h2.differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ ((-sd Ω) * b) z (axis i) = _
    rw [hd.fderiv]
    change (-sd Ω z) * fderiv ℝ b z (axis i) + b z * (-(fderiv ℝ (sd Ω) z (axis i))) = _
    ring
  have ha1 : ‖partialAt i a x‖ ≤ S1 + Bη * S1 := by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x (har_cd.differentiableAt (by simp)).hasFDerivAt
    change ‖fderiv ℝ (Complex.ofRealCLM ∘ ar) x (axis i)‖ ≤ _
    rw [hd.fderiv]; simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.norm_real, Real.norm_eq_abs]
    rw [har1_eq.eq_of_nhds]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_neg]
    have h1 : |fderiv ℝ (sd Ω) x (axis i)| * |b x| ≤ S1 * 1 :=
      mul_le_mul (hS1_x i) hb0_bd (abs_nonneg _) (by linarith)
    have h2 : |sd Ω x| * |fderiv ℝ b x (axis i)| ≤ w * (w⁻¹ * (Bη * S1)) :=
      mul_le_mul (by linarith) (hb1_bd i) (abs_nonneg _) hw.le
    rw [← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul] at h2
    linarith
  refine ⟨ha0, ha1, ?_⟩
  have hev1 : partialAt i a =ᶠ[𝓝 x] fun z => (fderiv ℝ ar z (axis i) : ℂ) := by
    have hopen := (har_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
    filter_upwards [hopen] with z hz
    have hd := Complex.ofRealCLM.hasFDerivAt.comp z (hz.differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ (Complex.ofRealCLM ∘ ar) z (axis i) = _; rw [hd.fderiv]; rfl
  change ‖fderiv ℝ (partialAt i a) x (axis i)‖ ≤ _
  rw [hev1.fderiv_eq]
  have hdar1 := ((har_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).clm_apply (contDiffAt_const (c := axis i))).differentiableAt one_ne_zero |>.hasFDerivAt
  change ‖fderiv ℝ (Complex.ofRealCLM ∘ fun z => fderiv ℝ ar z (axis i)) x (axis i)‖ ≤ _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x hdar1).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [har1_eq.fderiv_eq]
  have hd_s1 := ((hsd_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).clm_apply (contDiffAt_const (c := axis i))).differentiableAt one_ne_zero |>.hasFDerivAt
  have hd_b1 := ((hb_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).clm_apply (contDiffAt_const (c := axis i))).differentiableAt one_ne_zero |>.hasFDerivAt
  have hd_s := (hsd_cd.differentiableAt (by simp)).hasFDerivAt
  have hd_b := (hb_cd.differentiableAt (by simp)).hasFDerivAt
  have htot := (hd_s1.neg.mul hd_b).add (hd_s.neg.mul hd_b1)
  change |fderiv ℝ (((-(fun z => fderiv ℝ (sd Ω) z (axis i))) * b) +
      ((-sd Ω) * fun z => fderiv ℝ b z (axis i))) x (axis i)| ≤ _
  rw [htot.fderiv]
  change |(-(fderiv ℝ (sd Ω) x (axis i))) * fderiv ℝ b x (axis i) +
      b x * (-(fderiv ℝ (fun z => fderiv ℝ (sd Ω) z (axis i)) x (axis i))) +
      ((-sd Ω x) * fderiv ℝ (fun z => fderiv ℝ b z (axis i)) x (axis i) +
      fderiv ℝ b x (axis i) * (-(fderiv ℝ (sd Ω) x (axis i))))| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  have ht1 : |(-(fderiv ℝ (sd Ω) x (axis i))) * fderiv ℝ b x (axis i)| ≤ w⁻¹ * (Bη * S1 ^ 2) := by
    rw [abs_mul, abs_neg]
    have := mul_le_mul (hS1_x i) (hb1_bd i) (abs_nonneg _) (by linarith)
    linarith [show S1 * (w⁻¹ * (Bη * S1)) = w⁻¹ * (Bη * S1 ^ 2) by ring]
  have ht2 : |b x * (-(fderiv ℝ (fun z => fderiv ℝ (sd Ω) z (axis i)) x (axis i)))| ≤ w⁻¹ * S2 := by
    rw [abs_mul, abs_neg]
    have h1 := mul_le_mul hb0_bd (hS2_x i) (abs_nonneg _) zero_le_one
    nlinarith
  have ht3 : |(-sd Ω x) * fderiv ℝ (fun z => fderiv ℝ b z (axis i)) x (axis i)| ≤
      w⁻¹ * (Bη * (S1 ^ 2 + S2)) := by
    rw [abs_mul, abs_neg]
    have h1 := mul_le_mul (by linarith : |sd Ω x| ≤ w) (hb2_bd i) (abs_nonneg _) hw.le
    have hcancel : w * (w⁻¹ ^ 2 * (Bη * (S1 ^ 2 + S2))) = w⁻¹ * (Bη * (S1 ^ 2 + S2)) := by
      field_simp [hw.ne']
    linarith
  have ht4 : |fderiv ℝ b x (axis i) * (-(fderiv ℝ (sd Ω) x (axis i)))| ≤ w⁻¹ * (Bη * S1 ^ 2) := by
    rw [mul_comm]; exact ht1
  have hsum_le : Bη * S1 ^ 2 + S2 + Bη * (S1 ^ 2 + S2) + Bη * S1 ^ 2 ≤ K_sd := by
    have hpos : 0 ≤ 2 * Bη * S2 + 2 * Bη * S1 + S1 + 2 := by positivity
    rw [hK_eq]; linarith
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hw).le
  linarith

/-- **Scaled Pointwise `C^2` Bound for `liftPartition`** at arbitrary collar width `0 < w ≤ min r_c 1`:
for any `x` with `|sd Ω x| ≤ w / 2` and `y = retract Ω x ∈ frontier Ω` with a `BoundaryChart Ω y`,
letting `g_y u := partTraceVal Ω D v (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))` with bounds
`M₀, M₁, M₂` at `u = 0`:
- If `y ∈ D`: `‖lift x‖ ≤ C * M₀`, `‖lap lift x‖ ≤ C * (w⁻² * M₀ + w⁻¹ * M₁ + M₁ + M₂)`.
- If `y ∉ D`: `‖lift x‖ ≤ C * w * M₀`, `‖lap lift x‖ ≤ C * (w⁻¹ * M₀ + M₁ + w * M₂)`. -/
theorem exists_liftPartition_scaled_C2_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    {r_c : ℝ} (hr_c : 0 < r_c)
    (hcol : ∀ x : V (n + 1), |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ retract Ω x ∈ frontier Ω) :
    ∃ C_lift : ℝ, 1 ≤ C_lift ∧
      ∀ (w : ℝ), 0 < w → w ≤ min r_c 1 →
      ∀ (v : Func (n + 1)), ContDiff ℝ ∞ v →
      ∀ (x : V (n + 1)), |sd Ω x| ≤ w / 2 →
      ∀ (ch : BoundaryChart Ω (retract Ω x)) (M₀ M₁ M₂ : ℝ),
        0 ≤ M₀ → 0 ≤ M₁ → 0 ≤ M₂ →
        let g_y : V n → ℂ := fun u =>
          partTraceVal Ω D v (retract Ω x + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))
        ‖g_y 0‖ ≤ M₀ → ‖fderiv ℝ g_y 0‖ ≤ M₁ → ‖iteratedFDeriv ℝ 2 g_y 0‖ ≤ M₂ →
        if retract Ω x ∈ D then
          ‖liftPartition Ω D w v x‖ ≤ C_lift * M₀ ∧
          ‖lap (liftPartition Ω D w v) x‖ ≤ C_lift * (w⁻¹ ^ 2 * M₀ + w⁻¹ * M₁ + M₂)
        else
          ‖liftPartition Ω D w v x‖ ≤ C_lift * w * M₀ ∧
          ‖lap (liftPartition Ω D w v) x‖ ≤ C_lift * (w⁻¹ * M₀ + M₁ + w * M₂) := by
  let K_half : Set (V (n + 1)) := {x : V (n + 1) | |sd Ω x| ≤ r_c / 2}
  have hK_comp : IsCompact K_half := by
    obtain ⟨R, hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V (n + 1))
    have hK_cl : IsClosed K_half := isClosed_le (Collar.sd_cont Ω).abs continuous_const
    refine (isCompact_closedBall (0 : V (n + 1)) (r_c / 2 + R)).of_isClosed_subset hK_cl fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := Analytic.exists_frontier_dist_le_abs_sd hΩ x
    have hy' : y ∈ closedBall (0 : V (n + 1)) R :=
      closure_minimal hR isClosed_closedBall (frontier_subset_closure hy)
    rw [mem_closedBall] at hy' ⊢
    exact (dist_triangle x y 0).trans (add_le_add (by rw [dist_eq_norm]; exact hxy.trans hx) hy')
  -- Uniform C^2 bounds on sd Ω and retract Ω on K_half
  have hsd_cd : ∀ x ∈ K_half, ContDiffAt ℝ ∞ (sd Ω) x := fun x hx => (hcol x (hx.trans (by linarith))).1
  have hret_cd : ∀ x ∈ K_half, ContDiffAt ℝ ∞ (retract Ω) x := fun x hx =>
    retract_contDiffAt (fun z hz => (hcol z hz).1) (lt_of_le_of_lt hx (by linarith))
  obtain ⟨S1_raw, hS1_raw⟩ := hK_comp.exists_bound_of_continuousOn fun x hx =>
    (((hsd_cd x hx).fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨S2_raw, hS2_raw⟩ := hK_comp.exists_bound_of_continuousOn fun x hx =>
    (((hsd_cd x hx).iteratedFDeriv_right (m := 0) (i := 2) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨R1_raw, hR1_raw⟩ := hK_comp.exists_bound_of_continuousOn fun x hx =>
    (((hret_cd x hx).fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨R2_raw, hR2_raw⟩ := hK_comp.exists_bound_of_continuousOn fun x hx =>
    (((hret_cd x hx).iteratedFDeriv_right (m := 0) (i := 2) (by simp)).continuousAt.norm).continuousWithinAt
  let S1 : ℝ := max S1_raw 1
  let S2 : ℝ := max S2_raw 1
  let R1 : ℝ := max R1_raw 1
  let R2 : ℝ := max R2_raw 1
  have hS1_pos : 1 ≤ S1 := le_max_right _ _
  have hS2_pos : 1 ≤ S2 := le_max_right _ _
  have hR1_pos : 1 ≤ R1 := le_max_right _ _
  have hR2_pos : 1 ≤ R2 := le_max_right _ _
  -- Uniform C^2 bounds on unitCollarBump on [-1, 1] (zero outside [-1/2, 1/2])
  have hη_cd : ContDiff ℝ ∞ (unitCollarBump : ℝ → ℝ) := unitCollarBump.contDiff
  have hη1_cd : ContDiff ℝ ∞ (deriv (unitCollarBump : ℝ → ℝ)) := (contDiff_infty_iff_deriv.mp hη_cd).2
  have hη2_cd : ContDiff ℝ ∞ (deriv (deriv (unitCollarBump : ℝ → ℝ))) := (contDiff_infty_iff_deriv.mp hη1_cd).2
  obtain ⟨B1_raw, hB1_raw⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hη1_cd.continuous.continuousOn
  obtain ⟨B2_raw, hB2_raw⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hη2_cd.continuous.continuousOn
  let Bη : ℝ := max (max B1_raw B2_raw) 1
  have hBη_pos : 1 ≤ Bη := le_max_right _ _
  have hη0_bd : ∀ t : ℝ, |unitCollarBump t| ≤ 1 := fun t => by
    rw [abs_of_nonneg unitCollarBump.nonneg]; exact unitCollarBump.le_one
  have hη1_bd : ∀ t : ℝ, |deriv unitCollarBump t| ≤ Bη := fun t => by
    by_cases ht : |t| ≤ 1
    · have h := hB1_raw t (abs_le.mp ht)
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hgt : (1 / 2 : ℝ) < |t| := by linarith [not_le.mp ht]
      have hev : (unitCollarBump : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact unitCollarBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; dsimp [unitCollarBump]; exact hs.le)
      rw [hev.deriv_eq, deriv_const, abs_zero]; linarith
  have hη2_bd : ∀ t : ℝ, |deriv (deriv unitCollarBump) t| ≤ Bη := fun t => by
    by_cases ht : |t| ≤ 1
    · have h := hB2_raw t (abs_le.mp ht)
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hgt : (1 / 2 : ℝ) < |t| := by linarith [not_le.mp ht]
      have hev : deriv unitCollarBump =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        have h2 : (unitCollarBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with r hr
          exact unitCollarBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; dsimp [unitCollarBump]; exact hr.le)
        rw [h2.deriv_eq, deriv_const]
      rw [hev.deriv_eq, deriv_const, abs_zero]; linarith
  -- Choose universal constant C_lift
  let K_sd : ℝ := 3 * Bη * (S1 ^ 2 + S2) + 2 * Bη * S1 + S1 + S2 + 2
  let C_lift : ℝ := (n + 1 : ℝ) * (K_sd * (1 + 2 * R1 + R1 ^ 2 + R2)) + 1
  have hClift_ge : 1 ≤ C_lift := by
    have : 0 ≤ (n + 1 : ℝ) * (K_sd * (1 + 2 * R1 + R1 ^ 2 + R2)) := by
      have hK_pos : 0 ≤ K_sd := by dsimp only [K_sd]; positivity
      positivity
    dsimp only [C_lift]; linarith
  refine ⟨C_lift, hClift_ge, fun w hw hwr v hv x hx ch M₀ M₁ M₂ hM₀ hM₁ hM₂ => ?_⟩
  intro g_y hg0 hg1 hg2
  have hwr_rc : w ≤ r_c := hwr.trans (min_le_left _ _)
  have hwr_1 : w ≤ 1 := hwr.trans (min_le_right _ _)
  have hx_K : x ∈ K_half := hx.trans (by linarith)
  have hx_lt_w : |sd Ω x| < w := by linarith
  have hx_lt_rc : |sd Ω x| < r_c := lt_of_lt_of_le hx_lt_w hwr_rc
  -- Bounds on sd Ω derivatives at x
  have hS1_x : ∀ i : Fin (n + 1), |fderiv ℝ (sd Ω) x (axis i)| ≤ S1 := fun i => by
    have h := hS1_raw x hx_K; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    calc |fderiv ℝ (sd Ω) x (axis i)|
        = ‖fderiv ℝ (sd Ω) x (axis i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (sd Ω) x‖ * ‖axis i‖ := (fderiv ℝ (sd Ω) x).le_opNorm _
      _ = ‖fderiv ℝ (sd Ω) x‖ := by simp [axis]
      _ ≤ S1 := h.trans (le_max_left _ _)
  have hS2_x : ∀ i : Fin (n + 1), |fderiv ℝ (fun z => fderiv ℝ (sd Ω) z (axis i)) x (axis i)| ≤ S2 := fun i => by
    have h := hS2_raw x hx_K; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    let e : V (n + 1) := axis i
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V (n + 1)) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => V (n + 1)) ℝ (fun _ => e)
    have heq_ev : (fun z => fderiv ℝ (sd Ω) z e) = ev ∘ iteratedFDeriv ℝ 1 (sd Ω) := by
      ext z; simp [ev, iteratedFDeriv_one_apply]
    have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (sd Ω)) x :=
      ((hsd_cd x hx_K).iteratedFDeriv_right (m := 1) (i := 1) (by simp)).differentiableAt one_ne_zero
    have h2eq : fderiv ℝ (fun z => fderiv ℝ (sd Ω) z e) x e =
        iteratedFDeriv ℝ 2 (sd Ω) x (fun _ => e) := by
      rw [heq_ev, (ev.hasFDerivAt.comp x hd1.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, iteratedFDeriv_succ_apply_left]; rfl
    rw [← Real.norm_eq_abs, h2eq]
    refine ((iteratedFDeriv ℝ 2 (sd Ω) x).le_opNorm _).trans ?_
    simp only [Fin.prod_univ_two, e, show ‖axis i‖ = 1 by simp [axis], mul_one]
    exact h.trans (le_max_left _ _)
  -- Local chart map u_map near x (identical to exists_liftWall_C2_bound)
  let y : V (n + 1) := retract Ω x
  have hy_fr : y ∈ frontier Ω := (hcol x hx_lt_rc.le).2
  let Ly : V (n + 1) →L[ℝ] V n := (projLastCLM n).comp ch.Q.toContinuousLinearMap
  have hLy_norm : ∀ z : V (n + 1), ‖Ly z‖ ≤ ‖z‖ := fun z =>
    (norm_projLastCLM_le n (ch.Q z)).trans_eq (ch.Q.norm_map z)
  let u_map : V (n + 1) → V n := fun z => Ly (retract Ω z - y)
  have hu_x : u_map x = 0 := by simp [u_map, y]
  have hu_cd : ContDiffAt ℝ ∞ u_map x := Ly.contDiff.contDiffAt.comp x ((hret_cd x hx_K).sub contDiffAt_const)
  have hDu_norm : ‖fderiv ℝ u_map x‖ ≤ R1 := by
    have hd := Ly.hasFDerivAt.comp x (((hret_cd x hx_K).differentiableAt (by simp)).hasFDerivAt.sub_const y)
    change ‖fderiv ℝ (Ly ∘ fun z => retract Ω z - y) x‖ ≤ R1
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z => ?_
    have h := hR1_raw x hx_K; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact (hLy_norm _).trans (((fderiv ℝ (retract Ω) x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (norm_nonneg z)))
  have hD2u_norm : ∀ e : V (n + 1), ‖e‖ = 1 → ‖fderiv ℝ (fun z => fderiv ℝ u_map z e) x e‖ ≤ R2 := fun e he => by
    have hev_du : (fun z => fderiv ℝ u_map z e) =ᶠ[𝓝 x] fun z => Ly (fderiv ℝ (retract Ω) z e) := by
      have hopen : IsOpen {z : V (n + 1) | |sd Ω z| < r_c} := isOpen_lt (Collar.sd_cont Ω).abs continuous_const
      filter_upwards [hopen.mem_nhds hx_lt_rc] with z hz
      have hcdz := retract_contDiffAt (fun u hu => (hcol u hu).1) hz
      have hd := Ly.hasFDerivAt.comp z ((hcdz.differentiableAt (by simp)).hasFDerivAt.sub_const y)
      change fderiv ℝ (Ly ∘ fun u => retract Ω u - y) z e = _
      rw [hd.fderiv]; rfl
    rw [hev_du.fderiv_eq]
    have hre_diff : DifferentiableAt ℝ (fun z => fderiv ℝ (retract Ω) z e) x :=
      (((hret_cd x hx_K).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    change ‖fderiv ℝ (Ly ∘ fun z => fderiv ℝ (retract Ω) z e) x e‖ ≤ R2
    rw [(Ly.hasFDerivAt.comp x hre_diff.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
    refine (hLy_norm _).trans ?_
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V (n + 1)) (V (n + 1)) →L[ℝ] V (n + 1) :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => V (n + 1)) (V (n + 1)) (fun _ => e)
    have heq_ev : (fun z => fderiv ℝ (retract Ω) z e) = ev ∘ iteratedFDeriv ℝ 1 (retract Ω) := by
      ext z; simp [ev, iteratedFDeriv_one_apply]
    have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (retract Ω)) x :=
      ((hret_cd x hx_K).iteratedFDeriv_right (m := 1) (i := 1) (by simp)).differentiableAt one_ne_zero
    have h2eq : fderiv ℝ (fun z => fderiv ℝ (retract Ω) z e) x e =
        iteratedFDeriv ℝ 2 (retract Ω) x (fun _ => e) := by
      rw [heq_ev, (ev.hasFDerivAt.comp x hd1.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, iteratedFDeriv_succ_apply_left]; rfl
    rw [h2eq]
    have h := hR2_raw x hx_K; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    refine ((iteratedFDeriv ℝ 2 (retract Ω) x).le_opNorm _).trans ?_
    simp only [Fin.prod_univ_two, he, mul_one]
    exact h.trans (le_max_left _ _)
  -- Local retraction identity retract Ω z = y + ch.Q.symm (insertV (u_map z) (ch.φ (u_map z)))
  have hret_local : ∀ᶠ z in 𝓝 x,
      |sd Ω z| < w ∧ retract Ω z = y + ch.Q.symm (insertV (Fin.last n) (u_map z) (ch.φ (u_map z))) := by
    have hopen1 : IsOpen {z : V (n + 1) | |sd Ω z| < w} := isOpen_lt (Collar.sd_cont Ω).abs continuous_const
    have hev_dist : ∀ᶠ z in 𝓝 x, ‖retract Ω z - y‖ < ch.r :=
      ((hret_cd x hx_K).continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simp [ch.hr_pos]))
    filter_upwards [hopen1.mem_nhds hx_lt_w, hev_dist] with z hz_lt hz_dist
    refine ⟨hz_lt, ?_⟩
    let q : V (n + 1) := ch.Q (retract Ω z - y)
    have hq_norm : ‖q‖ < ch.r := by rwa [ch.Q.norm_map]
    have hu_lt : u_map z ∈ ball (0 : V n) ch.r := by
      rw [mem_ball, dist_zero_right]; exact (hLy_norm (retract Ω z - y)).trans_lt hz_dist
    have hs_lt : q (Fin.last n) ∈ Ioo (-ch.r) ch.r := by
      have habs : |q (Fin.last n)| ≤ ‖q‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q (Fin.last n)
      exact abs_lt.mp (habs.trans_lt hq_norm)
    have hq_decomp : insertV (Fin.last n) (u_map z) (q (Fin.last n)) = q := by
      ext k
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
      · simp [insertV_apply_self]
      · rw [insertV_apply_succAbove]; simp [u_map, Ly, projLastCLM, projV, q]
    have hpt_eq : y + ch.Q.symm (insertV (Fin.last n) (u_map z) (q (Fin.last n))) = retract Ω z := by
      rw [hq_decomp]; simp [q]
    have hfr_z : y + ch.Q.symm (insertV (Fin.last n) (u_map z) (q (Fin.last n))) ∈ frontier Ω := by
      rw [hpt_eq]; exact (hcol z (lt_of_lt_of_le hz_lt hwr_rc).le).2
    have hs_eq : q (Fin.last n) = ch.φ (u_map z) := (ch.hmem_fr (u_map z) hu_lt (q (Fin.last n)) hs_lt).mp hfr_z
    rw [← hs_eq, hpt_eq]
  -- Smoothness of g_y at 0
  have hmap_cd : ContDiff ℝ ∞ (fun u : V n => y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) :=
    contDiff_const.add (ch.Q.symm.toContinuousLinearMap.contDiff.comp
      ((insertLastCLM n).contDiff.comp (contDiff_id.prodMk ch.hφ_smooth)))
  have hmap0 : y + ch.Q.symm (insertV (Fin.last n) (0 : V n) (ch.φ 0)) = y := by
    rw [ch.hφ_zero, show insertV (Fin.last n) (0 : V n) (0 : ℝ) = 0 from map_zero (insertLastCLM n), map_zero, add_zero]
  have hsgn_at_y := partSign_retract_locally_const hΩ hD hcol hx_lt_rc
  have hg_cd : ContDiffAt ℝ ∞ g_y 0 := by
    obtain ⟨δ_sep, hδ_sep, hsep⟩ := partition_sep hΩ hD
    have hopen_u : ∀ᶠ u : V n in 𝓝 (0 : V n), u ∈ ball (0 : V n) ch.r ∧
        dist (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) y < δ_sep := by
      have h1 : ∀ᶠ u : V n in 𝓝 (0 : V n), u ∈ ball (0 : V n) ch.r :=
        isOpen_ball.mem_nhds (mem_ball_self ch.hr_pos)
      have h2 : ∀ᶠ u : V n in 𝓝 (0 : V n),
          dist (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) y < δ_sep :=
        (hmap_cd.continuous.continuousAt.dist continuousAt_const).eventually
          (gt_mem_nhds (by dsimp only; rw [hmap0, dist_self]; exact hδ_sep))
      filter_upwards [h1, h2] with u hu1 hu2; exact ⟨hu1, hu2⟩
    have hfr_u : ∀ᶠ u : V n in 𝓝 (0 : V n), y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)) ∈ frontier Ω := by
      have hφ_sm : ∀ᶠ u : V n in 𝓝 (0 : V n), ch.φ u ∈ Ioo (-ch.r) ch.r :=
        ch.hφ_smooth.continuous.continuousAt.eventually
          (isOpen_Ioo.mem_nhds ⟨by linarith [ch.hr_pos, ch.hφ_zero], by linarith [ch.hr_pos, ch.hφ_zero]⟩)
      filter_upwards [hopen_u, hφ_sm] with u hu hφu
      exact (ch.hmem_fr u hu.1 (ch.φ u) hφu).mpr rfl
    by_cases hyD : y ∈ D
    · have hev : g_y =ᶠ[𝓝 (0 : V n)] fun u => v (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) := by
        filter_upwards [hopen_u, hfr_u] with u hu hfr
        have huD : y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)) ∈ D := by
          by_contra hnot
          have := hsep y hyD _ ⟨hfr, hnot⟩
          rw [dist_comm, dist_eq_norm] at hu; linarith [hu.2]
        simp [g_y, partTraceVal, y, huD]
      exact (hv.contDiffAt.comp 0 hmap_cd.contDiffAt).congr_of_eventuallyEq hev
    · have hev : g_y =ᶠ[𝓝 (0 : V n)] fun u => fderiv ℝ v (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))
          (normal Ω (y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)))) := by
        filter_upwards [hopen_u, hfr_u] with u hu hfr
        have huD : y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u)) ∉ D := by
          intro hmem
          have := hsep _ hmem y ⟨hy_fr, hyD⟩
          rw [dist_eq_norm] at hu; linarith [hu.2]
        simp [g_y, partTraceVal, y, huD]
      have hsd_y : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy_fr
      have hnorm_y : ContDiffAt ℝ ∞ (normal Ω) y := by
        have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
        rw [heq]
        exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
          (hsd_y.fderiv_right (by simp))).neg
      have hfdv : ContDiffAt ℝ ∞ (fderiv ℝ v) ((fun u : V n => y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) 0) := by
        dsimp only; rw [hmap0]; exact hv.contDiffAt.fderiv_right (by simp)
      have hny : ContDiffAt ℝ ∞ (normal Ω) ((fun u : V n => y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) 0) := by
        dsimp only; rw [hmap0]; exact hnorm_y
      exact ((hfdv.comp 0 hmap_cd.contDiffAt).clm_apply
        (ContDiffAt.comp (g := normal Ω) (f := fun u : V n => y + ch.Q.symm (insertV (Fin.last n) u (ch.φ u))) 0 hny hmap_cd.contDiffAt)).congr_of_eventuallyEq hev
  -- Derivatives of b(z) = unitCollarBump (sd Ω z / w) at x via scaled_bump_deriv_bounds
  let b : V (n + 1) → ℝ := fun z => unitCollarBump (sd Ω z / w)
  have hb0_bd : |b x| ≤ 1 := hη0_bd _
  obtain ⟨hb_cd, hb1_bd, hb2_bd⟩ := scaled_bump_deriv_bounds hw hwr_1 hS1_pos hS2_pos hBη_pos
    (hsd_cd x hx_K) hS1_x hS2_x hη1_bd hη2_bd
  have hlift_cd := liftPartition_contDiff hΩ hD hw hwr_rc hcol hv
  split_ifs with hyD
  · -- Dirichlet case: a(z) = (b z : ℂ)
    let a : Func (n + 1) := fun z => (b z : ℂ)
    have ha_cd : ContDiffAt ℝ ∞ a x := Complex.ofRealCLM.contDiff.contDiffAt.comp x hb_cd
    have hf_eq : liftPartition Ω D w v =ᶠ[𝓝 x] fun z => a z * g_y (u_map z) := by
      filter_upwards [hret_local, hsgn_at_y] with z ⟨hz_lt, hz_ret⟩ hsz
      have hzD : retract Ω z ∈ D := by
        unfold partSign at hsz; simp only [hyD, ↓reduceIte] at hsz
        by_contra hnot; simp [hnot] at hsz; norm_num at hsz
      simp only [liftPartition, liftPartWeight, partTraceVal, hz_lt, hzD, ↓reduceIte, a, b, g_y, y, ← hz_ret]
    have hval_bd : ‖liftPartition Ω D w v x‖ ≤ C_lift * M₀ := by
      rw [hf_eq.eq_of_nhds, norm_mul, hu_x]
      have ha0 : ‖a x‖ ≤ 1 := by simp only [a, Complex.norm_real, Real.norm_eq_abs]; exact hb0_bd
      calc ‖a x‖ * ‖g_y 0‖ ≤ 1 * M₀ := mul_le_mul ha0 hg0 (norm_nonneg _) zero_le_one
        _ ≤ C_lift * M₀ := mul_le_mul_of_nonneg_right hClift_ge hM₀
    refine ⟨hval_bd, ?_⟩
    rw [lap_eq_sum_partialAt hlift_cd x]
    have hterm : ∀ i : Fin (n + 1), ‖partialAt i (partialAt i (liftPartition Ω D w v)) x‖ ≤
        K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * (w⁻¹ ^ 2 * M₀ + w⁻¹ * M₁ + M₂) := fun i => by
      have ha0 : ‖a x‖ ≤ 1 := by simp only [a, Complex.norm_real, Real.norm_eq_abs]; exact hb0_bd
      have ha1 : ‖partialAt i a x‖ ≤ w⁻¹ * (Bη * S1) := by
        have hd := Complex.ofRealCLM.hasFDerivAt.comp x (hb_cd.differentiableAt (by simp)).hasFDerivAt
        change ‖fderiv ℝ (Complex.ofRealCLM ∘ b) x (axis i)‖ ≤ _
        rw [hd.fderiv]; simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          Complex.norm_real, Real.norm_eq_abs]; exact hb1_bd i
      have ha2 : ‖partialAt i (partialAt i a) x‖ ≤ w⁻¹ ^ 2 * (Bη * (S1 ^ 2 + S2)) := by
        have hev1 : partialAt i a =ᶠ[𝓝 x] fun z => (fderiv ℝ b z (axis i) : ℂ) := by
          have hopen := (hb_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)
          filter_upwards [hopen] with z hz
          have hd := Complex.ofRealCLM.hasFDerivAt.comp z (hz.differentiableAt (by norm_num)).hasFDerivAt
          change fderiv ℝ (Complex.ofRealCLM ∘ b) z (axis i) = _; rw [hd.fderiv]; rfl
        change ‖fderiv ℝ (partialAt i a) x (axis i)‖ ≤ _
        rw [hev1.fderiv_eq]
        have hdb1 := ((hb_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).clm_apply (contDiffAt_const (c := axis i))).differentiableAt one_ne_zero |>.hasFDerivAt
        change ‖fderiv ℝ (Complex.ofRealCLM ∘ fun z => fderiv ℝ b z (axis i)) x (axis i)‖ ≤ _
        rw [(Complex.ofRealCLM.hasFDerivAt.comp x hdb1).fderiv]
        simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
        exact hb2_bd i
      have hbnd := partialAt_two_scaled_bound zero_le_one (by positivity) (by positivity)
        (by linarith) hM₀ hM₁ hM₂ ha_cd hg_cd hu_cd hu_x hf_eq hg0 hg1 hg2 hDu_norm hD2u_norm i ha0 ha1 ha2
      exact hbnd.trans (alg_dir_bound hw hwr_1 hS1_pos hS2_pos hBη_pos hR1_pos hR2_pos hM₀ hM₁ hM₂ rfl)
    calc ‖∑ i : Fin (n + 1), partialAt i (partialAt i (liftPartition Ω D w v)) x‖
        ≤ ∑ i : Fin (n + 1), ‖partialAt i (partialAt i (liftPartition Ω D w v)) x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (n + 1), K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * (w⁻¹ ^ 2 * M₀ + w⁻¹ * M₁ + M₂) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ((n + 1 : ℝ) * (K_sd * (1 + 2 * R1 + R1 ^ 2 + R2))) * (w⁻¹ ^ 2 * M₀ + w⁻¹ * M₁ + M₂) := by
          simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ C_lift * (w⁻¹ ^ 2 * M₀ + w⁻¹ * M₁ + M₂) := by
          refine mul_le_mul_of_nonneg_right (by dsimp only [C_lift]; linarith) (by positivity)
  · -- Neumann case: a(z) = ((-sd Ω z) * b z : ℂ)
    let a : Func (n + 1) := fun z => (((-sd Ω z) * b z : ℝ) : ℂ)
    have ha_cd : ContDiffAt ℝ ∞ a x := Complex.ofRealCLM.contDiff.contDiffAt.comp x ((hsd_cd x hx_K).neg.mul hb_cd)
    have hf_eq : liftPartition Ω D w v =ᶠ[𝓝 x] fun z => a z * g_y (u_map z) := by
      filter_upwards [hret_local, hsgn_at_y] with z ⟨hz_lt, hz_ret⟩ hsz
      have hzD : retract Ω z ∉ D := by
        unfold partSign at hsz; simp only [hyD, ↓reduceIte] at hsz
        intro hmem; simp [hmem] at hsz; norm_num at hsz
      simp only [liftPartition, liftPartWeight, partTraceVal, hz_lt, hzD, ↓reduceIte, a, b, g_y, y, ← hz_ret]
    have ha0 : ‖a x‖ ≤ w := by
      simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
      calc |sd Ω x| * |b x| ≤ (w / 2) * 1 := mul_le_mul hx hb0_bd (abs_nonneg _) (by linarith)
        _ ≤ w := by linarith
    have hval_bd : ‖liftPartition Ω D w v x‖ ≤ C_lift * w * M₀ := by
      rw [hf_eq.eq_of_nhds, norm_mul, hu_x]
      have h1 : ‖a x‖ * ‖g_y 0‖ ≤ w * M₀ := mul_le_mul ha0 hg0 (norm_nonneg _) hw.le
      have h2 : 1 * (w * M₀) ≤ C_lift * (w * M₀) := mul_le_mul_of_nonneg_right hClift_ge (mul_nonneg hw.le hM₀)
      linarith
    refine ⟨hval_bd, ?_⟩
    rw [lap_eq_sum_partialAt hlift_cd x]
    have hterm : ∀ i : Fin (n + 1), ‖partialAt i (partialAt i (liftPartition Ω D w v)) x‖ ≤
        K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * (w⁻¹ * M₀ + M₁ + w * M₂) := fun i => by
      obtain ⟨ha0_i, ha1, ha2⟩ := scaled_neumann_weight_bounds hw hwr_1 hS1_pos hS2_pos hBη_pos rfl
        hx (hsd_cd x hx_K) hS1_x hS2_x hb_cd hb0_bd hb1_bd hb2_bd i
      have hbnd := partialAt_two_scaled_bound hw.le (by positivity) (by
        have hK_nn : 0 ≤ K_sd := by dsimp only [K_sd]; positivity
        positivity)
        (by linarith) hM₀ hM₁ hM₂ ha_cd hg_cd hu_cd hu_x hf_eq hg0 hg1 hg2 hDu_norm hD2u_norm i ha0_i ha1 ha2
      exact hbnd.trans (alg_neu_bound hw hwr_1 hS1_pos hS2_pos hBη_pos hR1_pos hR2_pos hM₀ hM₁ hM₂ rfl)
    calc ‖∑ i : Fin (n + 1), partialAt i (partialAt i (liftPartition Ω D w v)) x‖
        ≤ ∑ i : Fin (n + 1), ‖partialAt i (partialAt i (liftPartition Ω D w v)) x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (n + 1), K_sd * (1 + 2 * R1 + R1 ^ 2 + R2) * (w⁻¹ * M₀ + M₁ + w * M₂) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ((n + 1 : ℝ) * (K_sd * (1 + 2 * R1 + R1 ^ 2 + R2))) * (w⁻¹ * M₀ + M₁ + w * M₂) := by
          simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ C_lift * (w⁻¹ * M₀ + M₁ + w * M₂) := by
          refine mul_le_mul_of_nonneg_right (by dsimp only [C_lift]; linarith) (by positivity)

/-- Pointwise time derivative of `liftPartition` with smoothly varying collar width `w(s) > 0`
(for `s ↦ liftPartition Ω D (w s) (v s) x`)! -/
theorem liftPartition_hasDerivAt_time_scaled (Ω D : Set (V d))
    (w w' : ℝ → ℝ) (v vt : ℝ → Func d) {s : ℝ} (hws : 0 < w s)
    (hw_d : HasDerivAt w (w' s) s)
    (hv_d : ∀ y ∈ frontier Ω, HasDerivAt (fun r => partTraceVal Ω D (v r) y) (partTraceVal Ω D (vt s) y) s)
    (hret : ∀ x : V d, |sd Ω x| < w s → retract Ω x ∈ frontier Ω) (x : V d) :
    let dtBump : ℝ := -((sd Ω x * w' s) / (w s) ^ 2) * deriv unitCollarBump (sd Ω x / w s)
    let derivVal : ℂ :=
      if |sd Ω x| < w s then
        (if retract Ω x ∈ D then
          ((dtBump : ℝ) : ℂ) * partTraceVal Ω D (v s) (retract Ω x) +
          ((unitCollarBump (sd Ω x / w s) : ℝ) : ℂ) * partTraceVal Ω D (vt s) (retract Ω x)
        else
          (((-sd Ω x) * dtBump : ℝ) : ℂ) * partTraceVal Ω D (v s) (retract Ω x) +
          (((-sd Ω x) * unitCollarBump (sd Ω x / w s) : ℝ) : ℂ) * partTraceVal Ω D (vt s) (retract Ω x))
      else 0
    HasDerivAt (fun r => liftPartition Ω D (w r) (v r) x) derivVal s := by
  intro dtBump derivVal
  by_cases hx : |sd Ω x| < (3 / 4) * w s
  · have hx_lt : |sd Ω x| < w s := by linarith
    have hev_lt : ∀ᶠ r : ℝ in 𝓝 s, |sd Ω x| < w r :=
      hw_d.continuousAt.eventually (lt_mem_nhds hx_lt)
    have hdiv_d : HasDerivAt (fun r : ℝ => sd Ω x / w r) (-((sd Ω x * w' s) / (w s) ^ 2)) s := by
      have h1 := (hw_d.inv hws.ne').const_mul (sd Ω x)
      have heq : (fun r : ℝ => sd Ω x / w r) = fun r => sd Ω x * (w r)⁻¹ := by
        ext r; rw [div_eq_mul_inv]
      rw [heq]
      exact h1.congr_deriv (by field_simp [hws.ne'])
    have hb_d : HasDerivAt (fun r : ℝ => unitCollarBump (sd Ω x / w r)) dtBump s := by
      have hη_cd : ContDiff ℝ ∞ (unitCollarBump : ℝ → ℝ) := unitCollarBump.contDiff
      have h1 := ((hη_cd.differentiable (by simp) (sd Ω x / w s)).hasDerivAt).comp s hdiv_d
      exact h1.congr_deriv (by dsimp only [dtBump]; ring)
    have htr_d := hv_d (retract Ω x) (hret x hx_lt)
    have hev_eq : (fun r => liftPartition Ω D (w r) (v r) x) =ᶠ[𝓝 s]
        fun r => liftPartWeight Ω D (w r) x * partTraceVal Ω D (v r) (retract Ω x) :=
      hev_lt.mono fun r hr => by simp [liftPartition, hr]
    by_cases hD_x : retract Ω x ∈ D
    · have hw_cd : HasDerivAt (fun r => liftPartWeight Ω D (w r) x) ((dtBump : ℝ) : ℂ) s := by
        have heq : (fun r => liftPartWeight Ω D (w r) x) = fun r => ((unitCollarBump (sd Ω x / w r) : ℝ) : ℂ) := by
          ext r; simp [liftPartWeight, hD_x]
        rw [heq]
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hb_d).congr_deriv (by simp)
      refine ((hw_cd.mul htr_d).congr_of_eventuallyEq hev_eq).congr_deriv ?_
      simp [derivVal, hx_lt, hD_x, liftPartWeight]
    · have hw_cd : HasDerivAt (fun r => liftPartWeight Ω D (w r) x) (((-sd Ω x) * dtBump : ℝ) : ℂ) s := by
        have heq : (fun r => liftPartWeight Ω D (w r) x) =
            fun r => (((-sd Ω x) * unitCollarBump (sd Ω x / w r) : ℝ) : ℂ) := by
          ext r; simp [liftPartWeight, hD_x]
        rw [heq]
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hb_d.const_mul (-sd Ω x))).congr_deriv (by simp)
      refine ((hw_cd.mul htr_d).congr_of_eventuallyEq hev_eq).congr_deriv ?_
      simp [derivVal, hx_lt, hD_x, liftPartWeight]
  · -- |sd Ω x| ≥ (3/4) * w s > w s / 2: vanishes identically on a neighborhood of s!
    have hx_gt : w s / 2 < |sd Ω x| := by linarith [not_lt.mp hx]
    have hev_gt : ∀ᶠ r : ℝ in 𝓝 s, 0 < w r ∧ w r / 2 < |sd Ω x| := by
      have h1 := hw_d.continuousAt.eventually (lt_mem_nhds hws)
      have h2 := (hw_d.continuousAt.div_const 2).eventually (gt_mem_nhds hx_gt)
      filter_upwards [h1, h2] with r hr1 hr2; exact ⟨hr1, hr2⟩
    have hev0 : (fun r => liftPartition Ω D (w r) (v r) x) =ᶠ[𝓝 s] fun _ => 0 :=
      hev_gt.mono fun r ⟨hr1, hr2⟩ => liftPartition_eq_zero_of_le Ω D hr1 (v r) hr2.le
    have hval0 : derivVal = 0 := by
      have hb0 : unitCollarBump (sd Ω x / w s) = 0 :=
        unitCollarBump.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hws]
          dsimp [unitCollarBump]; exact (le_div_iff₀ hws).mpr (by linarith))
      have hdb0 : deriv unitCollarBump (sd Ω x / w s) = 0 := by
        have hgt12 : (1 / 2 : ℝ) < |sd Ω x / w s| := by
          rw [abs_div, abs_of_pos hws]; exact (lt_div_iff₀ hws).mpr (by linarith)
        have hev_b : (unitCollarBump : ℝ → ℝ) =ᶠ[𝓝 (sd Ω x / w s)] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt12] with t ht
          exact unitCollarBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; dsimp [unitCollarBump]; exact ht.le)
        rw [hev_b.deriv_eq, deriv_const]
      dsimp only [derivVal, dtBump]
      simp [hb0, hdb0]
    rw [hval0]
    exact (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev0

/-! ## Section 3: Exact tangent-plane reflection geometry and uniform quadratic boundary estimates -/

/-- Exact tangent-plane reflection of `x` across the tangent hyperplane at `retract Ω x`:
`reflectPt Ω x = x + (2 * sd Ω x) • normal Ω x`. -/
def reflectPt (Ω : Set (V d)) (x : V d) : V d :=
  x + (2 * sd Ω x) • normal Ω x

/-- Exact algebraic identities for `reflectPt`:
`‖y - x^*‖² - ‖y - x‖² = -4 sd Ω x * ⟪normal Ω x, y - retract Ω x⟫` and `(y - x) + (y - x^*) = 2 • (y - retract Ω x)`. -/
theorem reflectPt_algebra (Ω : Set (V d)) (x y : V d) :
    ‖y - reflectPt Ω x‖ ^ 2 - ‖y - x‖ ^ 2 = -4 * sd Ω x * ⟪normal Ω x, y - retract Ω x⟫ ∧
    (y - x) + (y - reflectPt Ω x) = (2 : ℝ) • (y - retract Ω x) := by
  have hsum : (y - x) + (y - reflectPt Ω x) = (2 : ℝ) • (y - retract Ω x) := by
    unfold reflectPt retract; module
  have hdiff : (y - reflectPt Ω x) - (y - x) = (-(2 * sd Ω x)) • normal Ω x := by
    unfold reflectPt; module
  refine ⟨?_, hsum⟩
  have hsq : ‖y - reflectPt Ω x‖ ^ 2 - ‖y - x‖ ^ 2 =
      ⟪(y - reflectPt Ω x) - (y - x), (y - reflectPt Ω x) + (y - x)⟫ := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (y - x) (y - reflectPt Ω x)]
    ring
  rw [hsq, add_comm (y - reflectPt Ω x) (y - x), hsum, hdiff,
    inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- Uniform quadratic tangent-plane deviation and Lipschitz normal bound on `frontier Ω`. -/
theorem exists_frontier_quadratic_normal_bound {Ω : Set (V (n + 1))} (hΩ : Domain Ω) :
    ∃ (r_g C_g : ℝ), 0 < r_g ∧ 1 ≤ C_g ∧ C_g * r_g ≤ 1 / 4 ∧
      ∀ y₁ ∈ frontier Ω, ∀ y₂ ∈ frontier Ω, ‖y₂ - y₁‖ ≤ r_g →
        |⟪normal Ω y₁, y₂ - y₁⟫| ≤ C_g * ‖y₂ - y₁‖ ^ 2 ∧
        ‖normal Ω y₂ - normal Ω y₁‖ ≤ C_g * ‖y₂ - y₁‖ := by
  obtain ⟨r₀, B, hr₀, hB_nn, hatlas⟩ := exists_uniform_boundary_atlas hΩ
  obtain ⟨r_c, _, hr_c, _, hcol_all⟩ := exists_smooth_collar hΩ
  -- Uniform Lipschitz constant for normal Ω on the compact collar {|sd Ω z| ≤ r_c / 2}
  let K_half : Set (V (n + 1)) := {z : V (n + 1) | |sd Ω z| ≤ r_c / 2}
  have hK_comp : IsCompact K_half := by
    obtain ⟨R, hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V (n + 1))
    refine (isCompact_closedBall (0 : V (n + 1)) (r_c / 2 + R)).of_isClosed_subset
      (isClosed_le (Collar.sd_cont Ω).abs continuous_const) fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := Analytic.exists_frontier_dist_le_abs_sd hΩ z
    have hy' : y ∈ closedBall (0 : V (n + 1)) R :=
      closure_minimal hR isClosed_closedBall (frontier_subset_closure hy)
    rw [mem_closedBall] at hy' ⊢
    exact (dist_triangle z y 0).trans (add_le_add (by rw [dist_eq_norm]; exact hzy.trans hz) hy')
  have hnorm_cd : ∀ z ∈ K_half, ContDiffAt ℝ ∞ (normal Ω) z := fun z hz => by
    have heq : normal Ω = fun w => -gradient (sd Ω) w := by ext w; simp [normal]
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (((hcol_all z (hz.trans (by linarith))).1).fderiv_right (by simp))).neg
  obtain ⟨L_raw, hL_raw⟩ := hK_comp.exists_bound_of_continuousOn fun z hz =>
    (((hnorm_cd z hz).fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuousAt.norm).continuousWithinAt
  let C_g : ℝ := max (max (B 2) (max L_raw 0)) 1
  have hCg_ge1 : 1 ≤ C_g := le_max_right _ _
  let r_g : ℝ := min (min (r₀ / 2) (r_c / 2)) (1 / (4 * C_g))
  have hrg_pos : 0 < r_g := lt_min (lt_min (half_pos hr₀) (half_pos hr_c)) (by positivity)
  have hCg_rg : C_g * r_g ≤ 1 / 4 := by
    have h1 : r_g ≤ 1 / (4 * C_g) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C_g)
    exact h2.trans_eq (by field_simp [show C_g ≠ 0 by linarith])
  refine ⟨r_g, C_g, hrg_pos, hCg_ge1, hCg_rg, fun y₁ hy₁ y₂ hy₂ hdist => ?_⟩
  have hdist_r0 : ‖y₂ - y₁‖ < r₀ := lt_of_le_of_lt hdist (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith))
  have hdist_rc : ‖y₂ - y₁‖ ≤ r_c / 2 := hdist.trans ((min_le_left _ _).trans (min_le_right _ _))
  constructor
  · -- Quadratic tangent-plane deviation via BoundaryChart Ω y₁!
    obtain ⟨ch, hchr, hchB⟩ := hatlas y₁ hy₁
    let q : V (n + 1) := ch.Q (y₂ - y₁)
    have hq_norm : ‖q‖ = ‖y₂ - y₁‖ := ch.Q.norm_map _
    let u : V n := projLastCLM n q
    let s : ℝ := q (Fin.last n)
    have hu_le : ‖u‖ ≤ ‖y₂ - y₁‖ := by
      rw [← hq_norm]; exact norm_projLastCLM_le n q
    have hu_ball : u ∈ ball (0 : V n) ch.r := by
      rw [mem_ball, dist_zero_right, hchr]; exact hu_le.trans_lt hdist_r0
    have hs_Ioo : s ∈ Ioo (-ch.r) ch.r := by
      rw [hchr]
      have habs : |s| ≤ ‖q‖ := by simpa [s, Real.norm_eq_abs] using PiLp.norm_apply_le q (Fin.last n)
      exact abs_lt.mp (habs.trans_lt (hq_norm ▸ hdist_r0))
    have hq_eq : insertV (Fin.last n) u s = q := by
      ext k
      rcases Fin.eq_self_or_eq_succAbove (Fin.last n) k with rfl | ⟨j, rfl⟩
      · simp [insertV_apply_self, s]
      · rw [insertV_apply_succAbove]; simp [u, projLastCLM, projV]
    have hy2_eq : y₁ + ch.Q.symm (insertV (Fin.last n) u s) = y₂ := by
      rw [hq_eq]; simp [q]
    have hs_eq : s = ch.φ u := (ch.hmem_fr u hu_ball s hs_Ioo).mp (hy2_eq.symm ▸ hy₂)
    have hinner : ⟪normal Ω y₁, y₂ - y₁⟫ = -s := by
      have h1 := ch.Q.inner_map_map (-normal Ω y₁) (y₂ - y₁)
      rw [ch.hQ_normal, inner_neg_left] at h1
      have h2 : ⟪axis (Fin.last n), q⟫ = s := by
        rw [axis, EuclideanSpace.inner_single_left]; simp [s]
      change ⟪axis (Fin.last n), q⟫ = -⟪normal Ω y₁, y₂ - y₁⟫ at h1
      linarith
    rw [hinner, abs_neg, hs_eq]
    -- Taylor bound |ch.φ u| ≤ B 2 * ‖u‖^2 from ch.φ 0 = 0 and fderiv ℝ ch.φ 0 = 0!
    have hφ_lip : ∀ v : V n, ‖fderiv ℝ ch.φ v‖ ≤ B 2 * ‖v‖ := fun v => by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ => ((ch.hφ_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z))
        (fun z _ => by rw [show ‖fderiv ℝ (fderiv ℝ ch.φ) z‖ = ‖iteratedFDeriv ℝ 2 ch.φ z‖ by
          rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]]; exact hchB 2 z)
        convex_univ (mem_univ (0 : V n)) (mem_univ v)
      simpa [ch.hφ_deriv] using hmv
    have hφ_quad : |ch.φ u| ≤ B 2 * ‖u‖ ^ 2 := by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := ch.φ) (C := B 2 * ‖u‖)
        (fun z _ => ch.hφ_smooth.differentiable (by simp) z)
        (fun z hz => by
          have hz_le : ‖z‖ ≤ ‖u‖ := by
            rw [mem_closedBall_zero_iff] at hz; exact hz
          exact (hφ_lip z).trans (mul_le_mul_of_nonneg_left hz_le (hB_nn 2)))
        (convex_closedBall (0 : V n) ‖u‖) (mem_closedBall_self (norm_nonneg u))
        (by rw [mem_closedBall_zero_iff])
      rw [ch.hφ_zero, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
      linarith [show B 2 * ‖u‖ * ‖u‖ = B 2 * ‖u‖ ^ 2 by ring]
    have hB2_le : B 2 ≤ C_g := (le_max_left _ _).trans (le_max_left _ _)
    calc |ch.φ u| ≤ B 2 * ‖u‖ ^ 2 := hφ_quad
      _ ≤ C_g * ‖y₂ - y₁‖ ^ 2 := mul_le_mul hB2_le (pow_le_pow_left₀ (norm_nonneg _) hu_le 2) (sq_nonneg _) (by linarith)
  · -- Lipschitz normal bound on segment [y₁, y₂] ⊆ K_half!
    have hseg_K : ∀ z ∈ closedBall y₁ (r_c / 2), z ∈ K_half := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 : |sd Ω z| ≤ ‖z - y₁‖ := by
        have ho := hΩ.2.2.1
        have hy1c : y₁ ∈ Ωᶜ := fun h => hy₁.2 (by rwa [ho.interior_eq])
        by_cases hzΩ : z ∈ Ω
        · rw [sd_inside hzΩ, abs_of_nonneg infDist_nonneg, ← dist_eq_norm]
          exact infDist_le_dist_of_mem hy1c
        · rw [sd, infDist_zero_of_mem (show z ∈ Ωᶜ from hzΩ), zero_sub, abs_neg, abs_of_nonneg infDist_nonneg,
            ← dist_eq_norm]
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨w, hwΩ, hwy⟩ := Metric.mem_closure_iff.mp hy₁.1 ε hε
          calc infDist z Ω ≤ dist z w := infDist_le_dist_of_mem hwΩ
            _ ≤ dist z y₁ + dist y₁ w := dist_triangle z y₁ w
            _ ≤ dist z y₁ + ε := by linarith
      exact h1.trans hz
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := normal Ω) (C := C_g)
      (fun z hz => (hnorm_cd z (hseg_K z hz)).differentiableAt (by simp))
      (fun z hz => by
        have h := hL_raw z (hseg_K z hz); rw [Real.norm_of_nonneg (norm_nonneg _)] at h
        exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
      (convex_closedBall y₁ (r_c / 2)) (mem_closedBall_self (by positivity))
      (by rw [mem_closedBall, dist_eq_norm]; exact hdist_rc)
    exact hmv

/-- Lower bound `‖y - x‖² ≥ (3/4) (‖y - retract Ω x‖² + (sd Ω x)²)` and the same for `reflectPt Ω x`! -/
theorem norm_sq_boundary_ge_three_fourths {Ω : Set (V d)} {x y : V d} {C_g r_g : ℝ}
    (hCg : 0 ≤ C_g) (hCg_rg : C_g * r_g ≤ 1 / 4) (hsd_nn : 0 ≤ sd Ω x)
    (hnorm_x : ‖normal Ω x‖ = 1) (hnorm_ret : normal Ω (retract Ω x) = normal Ω x)
    (hdist : ‖y - retract Ω x‖ ≤ r_g)
    (hquad : |⟪normal Ω (retract Ω x), y - retract Ω x⟫| ≤ C_g * ‖y - retract Ω x‖ ^ 2) :
    (3 / 4 : ℝ) * (‖y - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2) ≤ ‖y - x‖ ^ 2 ∧
    (3 / 4 : ℝ) * (‖y - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2) ≤ ‖y - reflectPt Ω x‖ ^ 2 := by
  have h1 : y - x = (y - retract Ω x) + (sd Ω x) • normal Ω x := by unfold retract; module
  have h2 : y - reflectPt Ω x = (y - retract Ω x) - (sd Ω x) • normal Ω x := by unfold reflectPt retract; module
  have hexp1 : ‖y - x‖ ^ 2 = ‖y - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2 +
      2 * sd Ω x * ⟪normal Ω x, y - retract Ω x⟫ := by
    rw [h1, norm_add_sq_real, norm_smul, hnorm_x, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right, real_inner_comm]; ring
  have hexp2 : ‖y - reflectPt Ω x‖ ^ 2 = ‖y - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2 -
      2 * sd Ω x * ⟪normal Ω x, y - retract Ω x⟫ := by
    rw [h2, norm_sub_sq_real, norm_smul, hnorm_x, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right, real_inner_comm]; ring
  have hcross : |2 * sd Ω x * ⟪normal Ω x, y - retract Ω x⟫| ≤
      (1 / 4 : ℝ) * (‖y - retract Ω x‖ ^ 2 + (sd Ω x) ^ 2) := by
    rw [← hnorm_ret]
    have hq1 : |⟪normal Ω (retract Ω x), y - retract Ω x⟫| ≤ (1 / 4) * ‖y - retract Ω x‖ := by
      calc |⟪normal Ω (retract Ω x), y - retract Ω x⟫|
          ≤ C_g * ‖y - retract Ω x‖ ^ 2 := hquad
        _ = (C_g * ‖y - retract Ω x‖) * ‖y - retract Ω x‖ := by ring
        _ ≤ (C_g * r_g) * ‖y - retract Ω x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hCg) (norm_nonneg _)
        _ ≤ (1 / 4) * ‖y - retract Ω x‖ := mul_le_mul_of_nonneg_right hCg_rg (norm_nonneg _)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hsd_nn]
    have h2' := mul_le_mul_of_nonneg_left hq1 (by positivity : (0 : ℝ) ≤ 2 * sd Ω x)
    nlinarith [sq_nonneg (‖y - retract Ω x‖ - sd Ω x)]
  have hlo := (neg_abs_le (2 * sd Ω x * ⟪normal Ω x, y - retract Ω x⟫)).trans' (neg_le_neg hcross)
  have hhi := (le_abs_self (2 * sd Ω x * ⟪normal Ω x, y - retract Ω x⟫)).trans hcross
  rw [hexp1, hexp2]
  constructor <;> linarith

end Weyl.Dyn
