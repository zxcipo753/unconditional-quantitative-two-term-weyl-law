module

public import TwoTermWeylLawLean.R10DynHeatEst

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal BigOperators ComplexConjugate Classical

namespace Weyl.Dyn

open Dirichlet Boundary MeasureId GaussDiv

variable {d n : ℕ}

/-! ## Section 1: Heat residual definitions, Laplacian product rule, and universal measurability -/

/-- Full heat residual `(∂_s - α' Δ_y) heatParam G α' s x y`. -/
def heatParamRes {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x y : V (n + 1)) : ℂ :=
  (heatParamBaseDt G α' s x y - heatParamLiftDt G α' s x y) - α' * lap (heatParam G α' s x) y

/-- Interior cutoff residual `(∂_s - α' Δ_y) heatParamBase G α' s x y` (supported on the annulus
`G.r₁ / 4 ≤ ‖y - x‖ ≤ G.r₁ / 2`). -/
def heatParamResCut {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x y : V (n + 1)) : ℂ :=
  heatParamBaseDt G α' s x y - α' * lap (heatParamBase G α' s x) y

/-- Boundary lift residual `(α' Δ_y - ∂_s) heatParamLift G α' s x y` (supported on `sd Ω y ≤ √s L`). -/
def heatParamResLift {Ω D : Set (V (n + 1))} (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ)
    (x y : V (n + 1)) : ℂ :=
  α' * lap (heatParamLift G α' s x) y - heatParamLiftDt G α' s x y

/-- Smooth Gaussian collar weight `W_L(x) = exp(-(sd Ω x)² / (16384 L²))` isolating the collar
for full `O(L²)` trace error estimates. -/
def collarWeight (Ω : Set (V (n + 1))) (L : ℝ) (x : V (n + 1)) : ℝ :=
  Real.exp (-(sd Ω x) ^ 2 / (16384 * L ^ 2))

theorem collarWeight_pos (Ω : Set (V (n + 1))) (L : ℝ) (x : V (n + 1)) :
    0 < collarWeight Ω L x :=
  Real.exp_pos _

theorem collarWeight_le_one (Ω : Set (V (n + 1))) (L : ℝ) (x : V (n + 1)) :
    collarWeight Ω L x ≤ 1 := by
  unfold collarWeight
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem heatParamRes_eq_add {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x y : V (n + 1)) :
    heatParamRes G α' s x y = heatParamResCut G α' s x y + heatParamResLift G α' s x y := by
  have hbase : ContDiff ℝ ∞ (heatParamBase G α' s x) := heatParamBase_contDiff_y G α' s x
  have hlift : ContDiff ℝ ∞ (heatParamLift G α' s x) :=
    liftPartition_contDiff hΩ hD (scaleW_pos hα hs) (scaleW_le_rc G hα hL hs1)
      (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) hbase
  have hlap_sub : lap (heatParam G α' s x) y =
      lap (heatParamBase G α' s x) y - lap (heatParamLift G α' s x) y := by
    have hsub : heatParam G α' s x = fun z => heatParamBase G α' s x z - heatParamLift G α' s x z := rfl
    have hpar : ContDiff ℝ ∞ (heatParam G α' s x) := hbase.sub hlift
    rw [lap_eq_sum_partialAt hpar y, lap_eq_sum_partialAt hbase y,
      lap_eq_sum_partialAt hlift y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ z : V (n + 1), partialAt i (heatParam G α' s x) z =
        partialAt i (heatParamBase G α' s x) z - partialAt i (heatParamLift G α' s x) z := fun z => by
      unfold partialAt
      have hd := (hbase.differentiable (by simp) z).hasFDerivAt.fun_sub (hlift.differentiable (by simp) z).hasFDerivAt
      rw [hsub, hd.fderiv]; rfl
    have heq : partialAt i (heatParam G α' s x) =
        fun z => partialAt i (heatParamBase G α' s x) z - partialAt i (heatParamLift G α' s x) z :=
      funext h1
    rw [heq]
    have hp1 : ContDiff ℝ ∞ (partialAt i (heatParamBase G α' s x)) :=
      (hbase.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
    have hp2 : ContDiff ℝ ∞ (partialAt i (heatParamLift G α' s x)) :=
      (hlift.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
    have hd2 := (hp1.differentiable (by simp) y).hasFDerivAt.fun_sub (hp2.differentiable (by simp) y).hasFDerivAt
    change fderiv ℝ (fun z => partialAt i (heatParamBase G α' s x) z - partialAt i (heatParamLift G α' s x) z) y (axis i) = _
    rw [hd2.fderiv]; rfl
  unfold heatParamRes heatParamResCut heatParamResLift
  rw [hlap_sub]; ring

/-- Product rule for the Euclidean Laplacian on smooth complex functions. -/
theorem lap_mul_eq {f g : Func d} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : V d) :
    lap (fun z => f z * g z) y =
      f y * lap g y + 2 * (∑ i : Fin d, partialAt i f y * partialAt i g y) + lap f y * g y := by
  have hp_mul : ∀ (i : Fin d) (z : V d),
      partialAt i (fun w => f w * g w) z = f z * partialAt i g z + g z * partialAt i f z := fun i z => by
    unfold partialAt
    have hd := (hf.differentiable (by simp) z).hasFDerivAt.mul (hg.differentiable (by simp) z).hasFDerivAt
    change fderiv ℝ (f * g) z (axis i) = _
    rw [hd.fderiv]; rfl
  have hterm : ∀ i : Fin d,
      partialAt i (partialAt i (fun w => f w * g w)) y =
        f y * partialAt i (partialAt i g) y + 2 * (partialAt i f y * partialAt i g y) +
          partialAt i (partialAt i f) y * g y := fun i => by
    have heq : partialAt i (fun w => f w * g w) =
        fun z => f z * partialAt i g z + g z * partialAt i f z := funext (hp_mul i)
    rw [heq]
    have hpf : ContDiff ℝ ∞ (partialAt i f) := (hf.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
    have hpg : ContDiff ℝ ∞ (partialAt i g) := (hg.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
    have hd1 := (hf.differentiable (by simp) y).hasFDerivAt.mul (hpg.differentiable (by simp) y).hasFDerivAt
    have hd2 := (hg.differentiable (by simp) y).hasFDerivAt.mul (hpf.differentiable (by simp) y).hasFDerivAt
    unfold partialAt
    change fderiv ℝ (f * partialAt i g + g * partialAt i f) y (axis i) = _
    rw [(hd1.add hd2).fderiv]
    change (f y * partialAt i (partialAt i g) y + partialAt i g y * partialAt i f y) +
      (g y * partialAt i (partialAt i f) y + partialAt i f y * partialAt i g y) =
      f y * partialAt i (partialAt i g) y + 2 * (partialAt i f y * partialAt i g y) +
        partialAt i (partialAt i f) y * g y
    ring
  rw [lap_eq_sum_partialAt (hf.mul hg) y, lap_eq_sum_partialAt hf y, lap_eq_sum_partialAt hg y]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Universal measurability of `partialAt i (K x) y` in `(x, y)` for any jointly measurable kernel
`K` whose `y`-slices are smooth! -/
theorem measurable_partialAt_uncurry {K : V d → V d → ℂ} (hK : Measurable (Function.uncurry K))
    (hsmooth : ∀ x : V d, ContDiff ℝ ∞ (K x)) (i : Fin d) :
    Measurable (Function.uncurry fun x y => partialAt i (K x) y) := by
  let F : ℕ → V d × V d → ℂ := fun k p =>
    ((k + 1 : ℕ) : ℂ) * (K p.1 (p.2 + ((k + 1 : ℕ) : ℝ)⁻¹ • axis i) - K p.1 p.2)
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k => by
    have hshift : Measurable (fun p : V d × V d => (p.1, p.2 + ((k + 1 : ℕ) : ℝ)⁻¹ • axis i)) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact measurable_const.mul ((hK.comp hshift).sub hK)
  have hF_lim : ∀ p : V d × V d, Tendsto (fun k => F k p) atTop (𝓝 (partialAt i (K p.1) p.2)) := fun p => by
    have hcurve : HasDerivAt (fun t : ℝ => K p.1 (p.2 + t • axis i)) (partialAt i (K p.1) p.2) (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => p.2 + t • axis i) (axis i) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i)).const_add p.2
      have h2 := ((hsmooth p.1).differentiable (by simp) (p.2 + (0 : ℝ) • axis i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      rw [zero_smul, add_zero] at h2
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hcurve
    have hseq : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      · exact Eventually.of_forall fun k => inv_ne_zero (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)
    refine (hslope.comp hseq).congr fun k => ?_
    simp only [Function.comp_apply, F]
    rw [slope_def_module, sub_zero, zero_smul, add_zero, Complex.real_smul, inv_inv]
    push_cast; rfl
  exact measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr hF_lim)

/-- Universal measurability of `lap (K x) y` in `(x, y)` for any jointly measurable kernel `K`
whose `y`-slices are smooth! -/
theorem measurable_lap_uncurry {K : V d → V d → ℂ} (hK : Measurable (Function.uncurry K))
    (hsmooth : ∀ x : V d, ContDiff ℝ ∞ (K x)) :
    Measurable (Function.uncurry fun x y => lap (K x) y) := by
  have hterm : ∀ i : Fin d, Measurable (Function.uncurry fun x y => partialAt i (partialAt i (K x)) y) := fun i =>
    measurable_partialAt_uncurry (measurable_partialAt_uncurry hK hsmooth i)
      (fun x => ((hsmooth x).fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))) i
  have heq : Function.uncurry (fun x y => lap (K x) y) =
      fun p => ∑ i : Fin d, (Function.uncurry fun x y => partialAt i (partialAt i (K x)) y) p := by
    ext ⟨x, y⟩; exact lap_eq_sum_partialAt (hsmooth x) y
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ => hterm i

/-- Joint continuity of `heatParamBase G α' s` on `V (n + 1) × V (n + 1)`. -/
theorem continuous_heatParamBase_uncurry {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ) :
    Continuous (Function.uncurry (heatParamBase G α' s)) := by
  have h1 : Continuous (fun p : V (n + 1) × V (n + 1) =>
      ((locBump G (p.2 - p.1) : ℝ) : ℂ) * cGauss (n + 1) ((s : ℂ) * α') (p.2 - p.1)) :=
    (Complex.continuous_ofReal.comp ((locBump G).continuous.comp (continuous_snd.sub continuous_fst))).mul
      ((cGauss_contDiff (n + 1) _).continuous.comp (continuous_snd.sub continuous_fst))
  have h2 : Continuous (fun p : V (n + 1) × V (n + 1) =>
      ((colBump G (sd Ω p.1) * locBump G (p.2 - p.1) * partSign D (retract Ω p.1) : ℝ) : ℂ) *
        cGauss (n + 1) ((s : ℂ) * α') (p.2 - reflectPt Ω p.1)) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hlt : |sd Ω p.1| < G.r_c
    · have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) p.1 := (G.hcol p.1 hlt.le).1
      have hnorm_at : ContinuousAt (normal Ω) p.1 := by
        have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
        rw [heq]
        exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.continuous.continuousAt.comp
          (hsd_cd.continuousAt_fderiv (by simp))).neg
      have href_at : ContinuousAt (reflectPt Ω) p.1 :=
        continuousAt_id.add (((continuousAt_const.mul (Collar.sd_cont Ω).continuousAt).smul hnorm_at))
      have hps_at : ContinuousAt (fun x => partSign D (retract Ω x)) p.1 :=
        continuousAt_const.congr
          (partSign_retract_locally_const hΩ hD (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) hlt).symm
      have hcol_at : ContinuousAt (fun q : V (n + 1) × V (n + 1) => colBump G (sd Ω q.1)) p :=
        ((colBump G).continuous.comp ((Collar.sd_cont Ω).comp continuous_fst)).continuousAt
      have hloc_at : ContinuousAt (fun q : V (n + 1) × V (n + 1) => locBump G (q.2 - q.1)) p :=
        ((locBump G).continuous.comp (continuous_snd.sub continuous_fst)).continuousAt
      have hps_p : ContinuousAt (fun q : V (n + 1) × V (n + 1) => partSign D (retract Ω q.1)) p :=
        hps_at.comp continuous_fst.continuousAt
      have hcG_p : ContinuousAt (fun q : V (n + 1) × V (n + 1) =>
          cGauss (n + 1) ((s : ℂ) * α') (q.2 - reflectPt Ω q.1)) p :=
        (cGauss_contDiff (n + 1) _).continuous.continuousAt.comp
          (continuous_snd.continuousAt.sub (href_at.comp continuous_fst.continuousAt))
      exact (Complex.continuous_ofReal.continuousAt.comp ((hcol_at.mul hloc_at).mul hps_p)).mul hcG_p
    · have hgt : G.r₁ / 2 < |sd Ω p.1| := by linarith [not_lt.mp hlt, G.hr₁_rc, G.hr₁]
      have hopen : IsOpen {q : V (n + 1) × V (n + 1) | G.r₁ / 2 < |sd Ω q.1|} :=
        isOpen_lt continuous_const ((Collar.sd_cont Ω).comp continuous_fst).abs
      have hev0 : (fun q : V (n + 1) × V (n + 1) =>
          ((colBump G (sd Ω q.1) * locBump G (q.2 - q.1) * partSign D (retract Ω q.1) : ℝ) : ℂ) *
            cGauss (n + 1) ((s : ℂ) * α') (q.2 - reflectPt Ω q.1)) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hgt] with q hq
        have hb0 : colBump G (sd Ω q.1) = 0 :=
          (colBump G).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; dsimp [colBump]; exact hq.le)
        simp [hb0]
      exact (continuousAt_const (y := (0 : ℂ))).congr hev0.symm
  exact h1.add h2

/-- Joint continuity of `heatParamBaseDt G α' s` on `V (n + 1) × V (n + 1)`. -/
theorem continuous_heatParamBaseDt_uncurry {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ) :
    Continuous (Function.uncurry (heatParamBaseDt G α' s)) := by
  have hlapG : Continuous (fun z : V (n + 1) => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) z) :=
    continuous_const.mul (smooth_lap (cGauss_contDiff (n + 1) _)).continuous
  have h1 : Continuous (fun p : V (n + 1) × V (n + 1) =>
      ((locBump G (p.2 - p.1) : ℝ) : ℂ) * (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (p.2 - p.1))) :=
    (Complex.continuous_ofReal.comp ((locBump G).continuous.comp (continuous_snd.sub continuous_fst))).mul
      (hlapG.comp (continuous_snd.sub continuous_fst))
  have h2 : Continuous (fun p : V (n + 1) × V (n + 1) =>
      ((colBump G (sd Ω p.1) * locBump G (p.2 - p.1) * partSign D (retract Ω p.1) : ℝ) : ℂ) *
        (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (p.2 - reflectPt Ω p.1))) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hlt : |sd Ω p.1| < G.r_c
    · have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) p.1 := (G.hcol p.1 hlt.le).1
      have hnorm_at : ContinuousAt (normal Ω) p.1 := by
        have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
        rw [heq]
        exact ((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.continuous.continuousAt.comp
          (hsd_cd.continuousAt_fderiv (by simp))).neg
      have href_at : ContinuousAt (reflectPt Ω) p.1 :=
        continuousAt_id.add ((continuousAt_const.mul (Collar.sd_cont Ω).continuousAt).smul hnorm_at)
      have hps_at : ContinuousAt (fun x => partSign D (retract Ω x)) p.1 :=
        continuousAt_const.congr
          (partSign_retract_locally_const hΩ hD (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) hlt).symm
      have hcol_at : ContinuousAt (fun q : V (n + 1) × V (n + 1) => colBump G (sd Ω q.1)) p :=
        ((colBump G).continuous.comp ((Collar.sd_cont Ω).comp continuous_fst)).continuousAt
      have hloc_at : ContinuousAt (fun q : V (n + 1) × V (n + 1) => locBump G (q.2 - q.1)) p :=
        ((locBump G).continuous.comp (continuous_snd.sub continuous_fst)).continuousAt
      have hps_p : ContinuousAt (fun q : V (n + 1) × V (n + 1) => partSign D (retract Ω q.1)) p :=
        hps_at.comp continuous_fst.continuousAt
      have hlap_p : ContinuousAt (fun q : V (n + 1) × V (n + 1) =>
          α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (q.2 - reflectPt Ω q.1)) p :=
        hlapG.continuousAt.comp (continuous_snd.continuousAt.sub (href_at.comp continuous_fst.continuousAt))
      exact (Complex.continuous_ofReal.continuousAt.comp ((hcol_at.mul hloc_at).mul hps_p)).mul hlap_p
    · have hgt : G.r₁ / 2 < |sd Ω p.1| := by linarith [not_lt.mp hlt, G.hr₁_rc, G.hr₁]
      have hopen : IsOpen {q : V (n + 1) × V (n + 1) | G.r₁ / 2 < |sd Ω q.1|} :=
        isOpen_lt continuous_const ((Collar.sd_cont Ω).comp continuous_fst).abs
      have hev0 : (fun q : V (n + 1) × V (n + 1) =>
          ((colBump G (sd Ω q.1) * locBump G (q.2 - q.1) * partSign D (retract Ω q.1) : ℝ) : ℂ) *
            (α' * lap (cGauss (n + 1) ((s : ℂ) * α')) (q.2 - reflectPt Ω q.1))) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hgt] with q hq
        have hb0 : colBump G (sd Ω q.1) = 0 :=
          (colBump G).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; dsimp [colBump]; exact hq.le)
        simp [hb0]
      exact (continuousAt_const (y := (0 : ℂ))).congr hev0.symm
  exact h1.add h2

/-- Helper: on the open smooth collar `{|sd Ω y| < w}`, `y ↦ normal Ω y` and `y ↦ retract Ω y`
are measurable (in fact continuous on the open set, extended by 0 outside via `ite`). -/
private theorem measurable_partTrace_lift_helper {Ω D : Set (V (n + 1))} (hΩ : Domain Ω)
    (hD : Partition Ω D) (G : HeatGeom Ω D) {w : ℝ} (_hw : 0 < w) (hwr : w ≤ G.r_c)
    {K : V (n + 1) → V (n + 1) → ℂ} (hK : Measurable (Function.uncurry K))
    (hsmooth : ∀ x : V (n + 1), ContDiff ℝ ∞ (K x)) :
    Measurable (fun p : V (n + 1) × V (n + 1) =>
      if |sd Ω p.2| < w then partTraceVal Ω D (K p.1) (retract Ω p.2) else 0) := by
  let U : Set (V (n + 1)) := {y : V (n + 1) | |sd Ω y| < w}
  have hU_open : IsOpen U := isOpen_lt (Collar.sd_cont Ω).abs continuous_const
  -- Define measurable map retM(y) = if y ∈ U then retract Ω y else 0, normM(y) = if y ∈ U then normal Ω y else 0
  let normM : V (n + 1) → V (n + 1) := fun y => if y ∈ U then normal Ω y else 0
  let retM : V (n + 1) → V (n + 1) := fun y => if y ∈ U then retract Ω y else 0
  have hnorm_on : ContinuousOn (normal Ω) U := fun y hy => by
    have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) y := (G.hcol y (lt_of_lt_of_le hy hwr).le).1
    have heq : normal Ω = fun z => -gradient (sd Ω) z := by ext z; simp [normal]
    rw [heq]
    exact (((InnerProductSpace.toDual ℝ (V (n + 1))).symm.toContinuousLinearEquiv.continuous.continuousAt.comp
      (hsd_cd.continuousAt_fderiv (by simp))).neg).continuousWithinAt
  have hret_on : ContinuousOn (retract Ω) U := fun y hy =>
    (continuousAt_id.add ((Collar.sd_cont Ω).continuousAt.smul (hnorm_on y hy |>.continuousAt (hU_open.mem_nhds hy)))).continuousWithinAt
  have hnormM_meas : Measurable normM := by
    refine measurable_of_isOpen fun s hs => ?_
    have hpre : normM ⁻¹' s = (U ∩ normal Ω ⁻¹' s) ∪ (Uᶜ ∩ (fun _ => (0 : V (n + 1))) ⁻¹' s) := by
      ext y; simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, normM]
      by_cases hy : y ∈ U <;> simp [hy]
    rw [hpre]
    exact (hnorm_on.isOpen_inter_preimage hU_open hs).measurableSet.union
      (hU_open.measurableSet.compl.inter (measurable_const hs.measurableSet))
  have hretM_meas : Measurable retM := by
    refine measurable_of_isOpen fun s hs => ?_
    have hpre : retM ⁻¹' s = (U ∩ retract Ω ⁻¹' s) ∪ (Uᶜ ∩ (fun _ => (0 : V (n + 1))) ⁻¹' s) := by
      ext y; simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, retM]
      by_cases hy : y ∈ U <;> simp [hy]
    rw [hpre]
    exact (hret_on.isOpen_inter_preimage hU_open hs).measurableSet.union
      (hU_open.measurableSet.compl.inter (measurable_const hs.measurableSet))
  -- Also normal Ω (retract Ω y) = normal Ω y on U!
  have hnorm_ret : ∀ y ∈ U, normal Ω (retract Ω y) = normal Ω y := fun y hy =>
    normal_retract_eq_of_collar hΩ G.hcol (lt_of_lt_of_le hy hwr).le
  -- Measurability of {y ∈ U | retract Ω y ∈ D}
  have hD_meas : MeasurableSet {y : V (n + 1) | y ∈ U ∧ retract Ω y ∈ D} := by
    have hopen : IsOpen {y : V (n + 1) | y ∈ U ∧ retract Ω y ∈ D} := by
      rw [Metric.isOpen_iff]
      intro y ⟨hyU, hyD⟩
      have hps := partSign_retract_locally_const hΩ hD
        (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) (lt_of_lt_of_le hyU hwr)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds hyU) hps)
      refine ⟨r, hr, fun z hz => ?_⟩
      obtain ⟨hzU, hzeq⟩ := hball hz
      refine ⟨hzU, ?_⟩
      change partSign D (retract Ω z) = partSign D (retract Ω y) at hzeq
      by_contra hznot
      have h1 : partSign D (retract Ω y) = -1 := by simp [partSign, hyD]
      have h2 : partSign D (retract Ω z) = 1 := by simp [partSign, hznot]
      linarith
    exact hopen.measurableSet
  -- Rewrite the target in terms of K, partialAt i K, retM, normM!
  have hrew : (fun p : V (n + 1) × V (n + 1) =>
      if |sd Ω p.2| < w then partTraceVal Ω D (K p.1) (retract Ω p.2) else 0) =
      fun p => if p.2 ∈ U then
        if p.2 ∈ {y : V (n + 1) | y ∈ U ∧ retract Ω y ∈ D} then K p.1 (retM p.2)
        else ∑ i : Fin (n + 1), (((normM p.2) i : ℝ) : ℂ) * partialAt i (K p.1) (retM p.2)
      else 0 := by
    ext ⟨x, y⟩
    dsimp only
    by_cases hyU : y ∈ U
    · have hyU' : |sd Ω y| < w := hyU
      simp only [hyU', hyU, ↓reduceIte]
      unfold partTraceVal
      by_cases hyD : retract Ω y ∈ D
      · simp [retM, hyU, hyD]
      · simp only [hyD, ↓reduceIte, mem_ofPred_eq, and_false, retM, normM, hyU]
        rw [hnorm_ret y hyU]
        have hdecomp : normal Ω y = ∑ i : Fin (n + 1), (normal Ω y i) • axis i := by
          ext k; simp [axis, EuclideanSpace.single, Pi.single_apply]
        conv_lhs => rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Complex.real_smul]; rfl
    · have hyU' : ¬(|sd Ω y| < w) := hyU
      simp only [hyU', hyU, ↓reduceIte]
  rw [hrew]
  have hcomp_ret : Measurable (fun p : V (n + 1) × V (n + 1) => (p.1, retM p.2)) :=
    measurable_fst.prodMk (hretM_meas.comp measurable_snd)
  have hD_prod : MeasurableSet {p : V (n + 1) × V (n + 1) | p.2 ∈ {y : V (n + 1) | y ∈ U ∧ retract Ω y ∈ D}} :=
    hD_meas.preimage measurable_snd
  have hU_prod : MeasurableSet {p : V (n + 1) × V (n + 1) | p.2 ∈ U} :=
    hU_open.measurableSet.preimage measurable_snd
  have hdir_m : Measurable (fun p : V (n + 1) × V (n + 1) => K p.1 (retM p.2)) := hK.comp hcomp_ret
  have hneu_m : Measurable (fun p : V (n + 1) × V (n + 1) =>
      ∑ i : Fin (n + 1), (((normM p.2) i : ℝ) : ℂ) * partialAt i (K p.1) (retM p.2)) :=
    Finset.measurable_sum Finset.univ fun i _ => by
      have hcoord : Measurable (fun p : V (n + 1) × V (n + 1) => (((normM p.2) i : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).measurable.comp (hnormM_meas.comp measurable_snd))
      have hpart : Measurable (fun p : V (n + 1) × V (n + 1) => partialAt i (K p.1) (retM p.2)) :=
        (measurable_partialAt_uncurry hK hsmooth i).comp hcomp_ret
      exact hcoord.mul hpart
  exact Measurable.ite hU_prod (Measurable.ite hD_prod hdir_m hneu_m) measurable_const

theorem measurable_heatParamLift_uncurry {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Measurable (Function.uncurry (heatParamLift G α' s)) := by
  let w : ℝ := scaleW α' s
  have hw : 0 < w := scaleW_pos hα hs
  have hwr : w ≤ G.r_c := scaleW_le_rc G hα hL hs1
  have htr := measurable_partTrace_lift_helper hΩ hD G hw hwr
    (continuous_heatParamBase_uncurry hΩ hD G α' s).measurable (heatParamBase_contDiff_y G α' s)
  let U : Set (V (n + 1)) := {y : V (n + 1) | |sd Ω y| < w}
  have hU_open : IsOpen U := isOpen_lt (Collar.sd_cont Ω).abs continuous_const
  have hD_meas : MeasurableSet {y : V (n + 1) | y ∈ U ∧ retract Ω y ∈ D} := by
    have hopen : IsOpen {y : V (n + 1) | y ∈ U ∧ retract Ω y ∈ D} := by
      rw [Metric.isOpen_iff]
      intro y ⟨hyU, hyD⟩
      have hps := partSign_retract_locally_const hΩ hD
        (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) (lt_of_lt_of_le hyU hwr)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds hyU) hps)
      refine ⟨r, hr, fun z hz => ⟨(hball hz).1, ?_⟩⟩
      have hzeq : partSign D (retract Ω z) = partSign D (retract Ω y) := (hball hz).2
      by_contra hznot
      have h1 : partSign D (retract Ω y) = -1 := by simp [partSign, hyD]
      have h2 : partSign D (retract Ω z) = 1 := by simp [partSign, hznot]
      linarith
    exact hopen.measurableSet
  have hwt_meas : Measurable (fun y : V (n + 1) => if y ∈ U then liftPartWeight Ω D w y else 0) := by
    have heq : (fun y : V (n + 1) => if y ∈ U then liftPartWeight Ω D w y else 0) =
        fun y => if y ∈ U then
          if y ∈ {z : V (n + 1) | z ∈ U ∧ retract Ω z ∈ D} then ((unitCollarBump (sd Ω y / w) : ℝ) : ℂ)
          else (((-sd Ω y) * unitCollarBump (sd Ω y / w) : ℝ) : ℂ)
        else 0 := by
      ext y; by_cases hy : y ∈ U
      · simp only [hy, ↓reduceIte]; unfold liftPartWeight
        by_cases hD' : retract Ω y ∈ D <;> simp [hy, hD']
      · simp only [hy, ↓reduceIte]
    rw [heq]
    have hb_m : Measurable (fun y : V (n + 1) => unitCollarBump (sd Ω y / w)) :=
      unitCollarBump.continuous.measurable.comp ((Collar.sd_cont Ω).measurable.div_const w)
    exact Measurable.ite hU_open.measurableSet
      (Measurable.ite hD_meas (Complex.continuous_ofReal.measurable.comp hb_m)
        (Complex.continuous_ofReal.measurable.comp ((Collar.sd_cont Ω).measurable.neg.mul hb_m)))
      measurable_const
  have heq : Function.uncurry (heatParamLift G α' s) =
      fun p => (if p.2 ∈ U then liftPartWeight Ω D w p.2 else 0) *
        (if |sd Ω p.2| < w then partTraceVal Ω D (heatParamBase G α' s p.1) (retract Ω p.2) else 0) := by
    ext ⟨x, y⟩; unfold heatParamLift liftPartition; dsimp only [w]
    by_cases hy : |sd Ω y| < scaleW α' s
    · have hy' : y ∈ U := hy; simp [hy, hy']
    · have hy' : y ∉ U := hy; simp [hy, hy']
  rw [heq]
  exact (hwt_meas.comp measurable_snd).mul htr

theorem measurable_heatParamLiftDt_uncurry {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Measurable (Function.uncurry (heatParamLiftDt G α' s)) := by
  let w : ℝ := scaleW α' s
  have hw : 0 < w := scaleW_pos hα hs
  have hwr : w ≤ G.r_c := scaleW_le_rc G hα hL hs1
  have htr1 := measurable_partTrace_lift_helper hΩ hD G hw hwr
    (continuous_heatParamBase_uncurry hΩ hD G α' s).measurable (heatParamBase_contDiff_y G α' s)
  have hbaseDt_cd : ∀ x : V (n + 1), ContDiff ℝ ∞ (heatParamBaseDt G α' s x) := fun x => by
    unfold heatParamBaseDt
    have hloc : ContDiff ℝ ∞ (fun y : V (n + 1) => ((locBump G (y - x) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((locBump G).contDiff.comp (contDiff_id.sub contDiff_const))
    have hcoef2 : ContDiff ℝ ∞ (fun y : V (n + 1) =>
        ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ)) := by
      have : (fun y : V (n + 1) => ((colBump G (sd Ω x) * locBump G (y - x) * partSign D (retract Ω x) : ℝ) : ℂ)) =
          fun y => ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ) * ((locBump G (y - x) : ℝ) : ℂ) := by
        ext y; push_cast; ring
      rw [this]; exact contDiff_const.mul hloc
    have hlg : ContDiff ℝ ∞ (fun z : V (n + 1) => α' * lap (cGauss (n + 1) ((s : ℂ) * α')) z) :=
      contDiff_const.mul (smooth_lap (cGauss_contDiff (n + 1) ((s : ℂ) * α')))
    exact (hloc.mul (hlg.comp (contDiff_id.sub contDiff_const))).add
      (hcoef2.mul (hlg.comp (contDiff_id.sub contDiff_const)))
  have htr2 := measurable_partTrace_lift_helper hΩ hD G hw hwr
    (continuous_heatParamBaseDt_uncurry hΩ hD G α' s).measurable hbaseDt_cd
  let U : Set (V (n + 1)) := {y : V (n + 1) | |sd Ω y| < w}
  have hU_open : IsOpen U := isOpen_lt (Collar.sd_cont Ω).abs continuous_const
  have hD_meas : MeasurableSet {y : V (n + 1) | y ∈ U ∧ retract Ω y ∈ D} := by
    have hopen : IsOpen {y : V (n + 1) | y ∈ U ∧ retract Ω y ∈ D} := by
      rw [Metric.isOpen_iff]
      intro y ⟨hyU, hyD⟩
      have hps := partSign_retract_locally_const hΩ hD
        (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) (lt_of_lt_of_le hyU hwr)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds hyU) hps)
      refine ⟨r, hr, fun z hz => ⟨(hball hz).1, ?_⟩⟩
      have hzeq : partSign D (retract Ω z) = partSign D (retract Ω y) := (hball hz).2
      by_contra hznot
      have h1 : partSign D (retract Ω y) = -1 := by simp [partSign, hyD]
      have h2 : partSign D (retract Ω z) = 1 := by simp [partSign, hznot]
      linarith
    exact hopen.measurableSet
  have hη_cd : ContDiff ℝ ∞ (unitCollarBump : ℝ → ℝ) := unitCollarBump.contDiff
  have hdtB_meas : Measurable (fun y : V (n + 1) =>
      -((sd Ω y * (gaussLen α' / Real.sqrt s)) / w ^ 2) * deriv unitCollarBump (sd Ω y / w)) :=
    ((((Collar.sd_cont Ω).measurable.mul measurable_const).div_const (w ^ 2)).neg).mul
      ((hη_cd.continuous_deriv (by simp)).measurable.comp ((Collar.sd_cont Ω).measurable.div_const w))
  have hb_meas : Measurable (fun y : V (n + 1) => unitCollarBump (sd Ω y / w)) :=
    unitCollarBump.continuous.measurable.comp ((Collar.sd_cont Ω).measurable.div_const w)
  let c1 : V (n + 1) → ℂ := fun y =>
    if y ∈ U then
      if y ∈ {z : V (n + 1) | z ∈ U ∧ retract Ω z ∈ D} then
        ((-((sd Ω y * (gaussLen α' / Real.sqrt s)) / w ^ 2) * deriv unitCollarBump (sd Ω y / w) : ℝ) : ℂ)
      else
        (((-sd Ω y) * (-((sd Ω y * (gaussLen α' / Real.sqrt s)) / w ^ 2) * deriv unitCollarBump (sd Ω y / w)) : ℝ) : ℂ)
    else 0
  let c2 : V (n + 1) → ℂ := fun y =>
    if y ∈ U then
      if y ∈ {z : V (n + 1) | z ∈ U ∧ retract Ω z ∈ D} then ((unitCollarBump (sd Ω y / w) : ℝ) : ℂ)
      else (((-sd Ω y) * unitCollarBump (sd Ω y / w) : ℝ) : ℂ)
    else 0
  have hc1_m : Measurable c1 :=
    Measurable.ite hU_open.measurableSet
      (Measurable.ite hD_meas (Complex.continuous_ofReal.measurable.comp hdtB_meas)
        (Complex.continuous_ofReal.measurable.comp ((Collar.sd_cont Ω).measurable.neg.mul hdtB_meas)))
      measurable_const
  have hc2_m : Measurable c2 :=
    Measurable.ite hU_open.measurableSet
      (Measurable.ite hD_meas (Complex.continuous_ofReal.measurable.comp hb_meas)
        (Complex.continuous_ofReal.measurable.comp ((Collar.sd_cont Ω).measurable.neg.mul hb_meas)))
      measurable_const
  have heq : Function.uncurry (heatParamLiftDt G α' s) =
      fun p => c1 p.2 * (if |sd Ω p.2| < w then partTraceVal Ω D (heatParamBase G α' s p.1) (retract Ω p.2) else 0) +
        c2 p.2 * (if |sd Ω p.2| < w then partTraceVal Ω D (heatParamBaseDt G α' s p.1) (retract Ω p.2) else 0) := by
    ext ⟨x, y⟩; unfold heatParamLiftDt; dsimp only [c1, c2, w]
    by_cases hy : |sd Ω y| < scaleW α' s
    · have hy' : y ∈ U := hy
      by_cases hyD : retract Ω y ∈ D <;> simp [hy, hy', hyD]
    · have hy' : y ∉ U := hy; simp [hy, hy']
  rw [heq]
  exact ((hc1_m.comp measurable_snd).mul htr1).add ((hc2_m.comp measurable_snd).mul htr2)

theorem measurable_heatParam_uncurry {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Measurable (Function.uncurry (heatParam G α' s)) :=
  (continuous_heatParamBase_uncurry hΩ hD G α' s).measurable.sub
    (measurable_heatParamLift_uncurry hΩ hD G hα hL hs hs1)

theorem measurable_heatParamResCut_uncurry {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) (α' : ℂ) (s : ℝ) :
    Measurable (Function.uncurry (heatParamResCut G α' s)) :=
  (continuous_heatParamBaseDt_uncurry hΩ hD G α' s).measurable.sub
    (measurable_const.mul (measurable_lap_uncurry
      (continuous_heatParamBase_uncurry hΩ hD G α' s).measurable (heatParamBase_contDiff_y G α' s)))

theorem measurable_heatParamResLift_uncurry {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Measurable (Function.uncurry (heatParamResLift G α' s)) :=
  (measurable_const.mul (measurable_lap_uncurry
    (measurable_heatParamLift_uncurry hΩ hD G hα hL hs hs1)
    (fun x => liftPartition_contDiff hΩ hD (scaleW_pos hα hs) (scaleW_le_rc G hα hL hs1)
      (fun z hz => ⟨(G.hcol z hz).1, (G.hcol z hz).2.2⟩) (heatParamBase_contDiff_y G α' s x)))).sub
    (measurable_heatParamLiftDt_uncurry hΩ hD G hα hL hs hs1)

theorem measurable_heatParamRes_uncurry {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (hD : Partition Ω D)
    (G : HeatGeom Ω D) {α' : ℂ} (hα : 0 < α'.re) (hL : gaussLen α' ≤ G.r₁ / 8)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Measurable (Function.uncurry (heatParamRes G α' s)) := by
  have heq : Function.uncurry (heatParamRes G α' s) =
      fun p => heatParamResCut G α' s p.1 p.2 + heatParamResLift G α' s p.1 p.2 := by
    ext ⟨x, y⟩; exact heatParamRes_eq_add hΩ hD G hα hL hs hs1 x y
  rw [heq]
  exact (measurable_heatParamResCut_uncurry hΩ hD G α' s).add
    (measurable_heatParamResLift_uncurry hΩ hD G hα hL hs hs1)

/-! ## Section 2: Annulus lower distance dichotomy and cutoff residual bound `heatParamResCut` -/

/-- Exact length-scale identity `gaussLen α' ^ 2 = ‖α'‖ * (‖α'‖ / α'.re)`. -/
theorem gaussLen_sq_eq {α' : ℂ} (hα : 0 < α'.re) :
    gaussLen α' ^ 2 = ‖α'‖ * (‖α'‖ / α'.re) := by
  unfold gaussLen; rw [div_pow, Real.sq_sqrt hα.le]; ring

/-- Scaled Gaussian prefactor conversion:
`(4 π s ‖α'‖)^{-d/2} = (‖α'‖ / α'.re)^{d/2} * (4 π s L²)^{-d/2}`. -/
theorem cGauss_prefactor_eq (d : ℕ) {α' : ℂ} (hα : 0 < α'.re) {s : ℝ} (hs : 0 < s) :
    (4 * Real.pi * (s * ‖α'‖)) ^ (-(d : ℝ) / 2) =
      (‖α'‖ / α'.re) ^ ((d : ℝ) / 2) * (4 * Real.pi * (s * gaussLen α' ^ 2)) ^ (-(d : ℝ) / 2) := by
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hρ : 0 < ‖α'‖ / α'.re := div_pos hαn hα
  rw [gaussLen_sq_eq hα,
    show 4 * Real.pi * (s * (‖α'‖ * (‖α'‖ / α'.re))) = (4 * Real.pi * (s * ‖α'‖)) * (‖α'‖ / α'.re) by ring,
    Real.mul_rpow (by positivity) hρ.le,
    show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring]
  calc (4 * Real.pi * (s * ‖α'‖)) ^ (-((d : ℝ) / 2))
      = (4 * Real.pi * (s * ‖α'‖)) ^ (-((d : ℝ) / 2)) * 1 := (mul_one _).symm
    _ = (4 * Real.pi * (s * ‖α'‖)) ^ (-((d : ℝ) / 2)) * ((‖α'‖ / α'.re) ^ ((d : ℝ) / 2) * (‖α'‖ / α'.re) ^ (-((d : ℝ) / 2))) := by
        rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
    _ = (‖α'‖ / α'.re) ^ ((d : ℝ) / 2) * ((4 * Real.pi * (s * ‖α'‖)) ^ (-((d : ℝ) / 2)) * (‖α'‖ / α'.re) ^ (-((d : ℝ) / 2))) := by ring

/-- Annulus lower distance dichotomy for `reflectPt Ω x`: if `x ∈ Ω`, `sd Ω x ≤ G.r₁ / 2`,
`y ∈ closure Ω`, and `G.r₁ / 4 ≤ ‖y - x‖ ≤ G.r₁ / 2`, then `G.r₁ / 32 ≤ ‖y - reflectPt Ω x‖`! -/
theorem reflectPt_dist_ge_r1_div_32 {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D)
    {x y : V (n + 1)} (hx : x ∈ Ω) (hsd_le : sd Ω x ≤ G.r₁ / 2) (hy : y ∈ closure Ω)
    (hlo : G.r₁ / 4 ≤ ‖y - x‖) (hhi : ‖y - x‖ ≤ G.r₁ / 2) :
    G.r₁ / 32 ≤ ‖y - reflectPt Ω x‖ := by
  have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
  have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc]
  by_cases hsmall : sd Ω x ≤ G.r₁ / 16
  · have hsub : y - x = (y - reflectPt Ω x) + (2 * sd Ω x) • normal Ω x := by unfold reflectPt; module
    have htri : ‖y - x‖ ≤ ‖y - reflectPt Ω x‖ + 2 * sd Ω x := by
      rw [hsub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, (G.hcol x hsd_rc).2.1, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith [G.hr₁]
  · have hdist := reflectPt_dist_ge_half_sd hΩ G hx hsd_le hy hhi
    linarith [not_le.mp hsmall]

/-- Uniform `O(ρ^{d/2} L^4)` exponential-tail bound on the cutoff residual `heatParamResCut`! -/
theorem exists_heatParamResCut_bound {Ω D : Set (V (n + 1))} (hΩ : Domain Ω) (G : HeatGeom Ω D) :
    ∃ C_cut : ℝ, 0 < C_cut ∧
      ∀ {α' : ℂ}, 0 < α'.re → gaussLen α' ≤ G.r₁ / 8 →
      ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖heatParamResCut G α' s x y‖ ≤
          C_cut * (‖α'‖ / α'.re) ^ (((n + 1 : ℕ) : ℝ) / 2) * gaussLen α' ^ 4 := by
  have hloc_cd : ContDiff ℝ ∞ (locBump G : V (n + 1) → ℝ) := (locBump G).contDiff
  have hloc_C : ContDiff ℝ ∞ (fun z : V (n + 1) => ((locBump G z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hloc_cd
  -- Uniform bounds on ‖partialAt i (ofReal ∘ locBump G)‖ and ‖lap (ofReal ∘ locBump G)‖ on closedBall 0 G.r₁
  have hpart_bd : ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ i : Fin (n + 1), ∀ z : V (n + 1),
      ‖partialAt i (fun w => ((locBump G w : ℝ) : ℂ)) z‖ ≤ M₁ := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : V (n + 1)) G.r₁).exists_bound_of_continuousOn
      (hloc_C.fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuous.continuousOn
    refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun i z => ?_⟩
    by_cases hz : ‖z‖ ≤ G.r₁
    · unfold partialAt
      calc ‖fderiv ℝ (fun w => ((locBump G w : ℝ) : ℂ)) z (axis i)‖
          ≤ ‖fderiv ℝ (fun w => ((locBump G w : ℝ) : ℂ)) z‖ * ‖axis i‖ :=
            (fderiv ℝ (fun w => ((locBump G w : ℝ) : ℂ)) z).le_opNorm _
        _ = ‖fderiv ℝ (fun w => ((locBump G w : ℝ) : ℂ)) z‖ := by simp [axis]
        _ ≤ max M₀ 1 := (hM₀ z (by rw [mem_closedBall, dist_zero_right]; exact hz)).trans (le_max_left _ _)
    · have hgt : G.r₁ / 2 < ‖z‖ := by linarith [not_le.mp hz, G.hr₁]
      have hev : (fun w : V (n + 1) => ((locBump G w : ℝ) : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
        have hb0 : locBump G w = 0 := (locBump G).zero_of_le_dist (by rw [dist_zero_right]; dsimp [locBump]; exact hw.le)
        simp [hb0]
      unfold partialAt; rw [hev.fderiv_eq]; simp
  have hlap_bd : ∃ M₂ : ℝ, 0 < M₂ ∧ ∀ z : V (n + 1),
      ‖lap (fun w => ((locBump G w : ℝ) : ℂ)) z‖ ≤ M₂ := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : V (n + 1)) G.r₁).exists_bound_of_continuousOn
      (smooth_lap hloc_C).continuous.continuousOn
    refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ G.r₁
    · exact (hM₀ z (by rw [mem_closedBall, dist_zero_right]; exact hz)).trans (le_max_left _ _)
    · have hgt : G.r₁ / 2 < ‖z‖ := by linarith [not_le.mp hz, G.hr₁]
      have hev : (fun w : V (n + 1) => ((locBump G w : ℝ) : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
        have hb0 : locBump G w = 0 := (locBump G).zero_of_le_dist (by rw [dist_zero_right]; dsimp [locBump]; exact hw.le)
        simp [hb0]
      have h0 : lap (fun w => ((locBump G w : ℝ) : ℂ)) z = 0 := by
        rw [lap_eq_sum_partialAt hloc_C z]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hp0 : partialAt i (fun w => ((locBump G w : ℝ) : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
          have hev_w : (fun u : V (n + 1) => ((locBump G u : ℝ) : ℂ)) =ᶠ[𝓝 w] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
            have hb0 : locBump G u = 0 := (locBump G).zero_of_le_dist (by rw [dist_zero_right]; dsimp [locBump]; exact hu.le)
            simp [hb0]
          unfold partialAt; rw [hev_w.fderiv_eq]; simp
        change fderiv ℝ (partialAt i (fun w => ((locBump G w : ℝ) : ℂ))) z (axis i) = 0
        rw [hp0.fderiv_eq]; simp
      rw [h0, norm_zero]; exact zero_le_one.trans (le_max_right _ _)
  obtain ⟨M₁, hM₁, hM₁_bd⟩ := hpart_bd
  obtain ⟨M₂, hM₂, hM₂_bd⟩ := hlap_bd
  let c₀ : ℝ := (G.r₁ / 32) ^ 2 / 4
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; have := G.hr₁; positivity
  obtain ⟨C_e, hC_e, hexp_bd⟩ := exp_neg_div_sq_le_pow (n + 7) hc₀
  let C_cut : ℝ := 2 * (2 * ((n + 1 : ℝ) * M₁ * (G.r₁ + 1) / 2) + M₂) *
    (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e
  have hCcut_pos : 0 < C_cut := by dsimp only [C_cut]; have := G.hr₁; positivity
  refine ⟨C_cut, hCcut_pos, fun {α'} hα hL {s} hs hs1 x hx y hy => ?_⟩
  have hα0 : α' ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hα; linarith
  have hαn : 0 < ‖α'‖ := norm_pos_iff.mpr hα0
  have hsα0 : (s : ℂ) * α' ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hα0
  let L : ℝ := gaussLen α'
  have hL_pos : 0 < L := gaussLen_pos hα
  have hL_le1 : L ≤ 1 := hL.trans (by linarith [G.hr₁_one, G.hr₁])
  let ρ : ℝ := ‖α'‖ / α'.re
  have hρ_ge1 : 1 ≤ ρ := by
    dsimp only [ρ]; rw [one_le_div hα]; exact Complex.re_le_norm α'
  have hαn_le : ‖α'‖ ≤ L ^ 2 := by
    rw [show L ^ 2 = ‖α'‖ * ρ from gaussLen_sq_eq hα]
    nlinarith
  let χ : Func (n + 1) := fun z => ((locBump G (z - x) : ℝ) : ℂ)
  let c₂ : ℂ := ((colBump G (sd Ω x) * partSign D (retract Ω x) : ℝ) : ℂ)
  let G₁ : Func (n + 1) := fun z => cGauss (n + 1) ((s : ℂ) * α') (z - x)
  let G₂ : Func (n + 1) := fun z => cGauss (n + 1) ((s : ℂ) * α') (z - reflectPt Ω x)
  have hχ_cd : ContDiff ℝ ∞ χ := hloc_C.comp (contDiff_id.sub contDiff_const)
  have hG₁_cd : ContDiff ℝ ∞ G₁ := (cGauss_contDiff (n + 1) _).comp (contDiff_id.sub contDiff_const)
  have hG₂_cd : ContDiff ℝ ∞ G₂ := (cGauss_contDiff (n + 1) _).comp (contDiff_id.sub contDiff_const)
  -- Express heatParamResCut via lap_mul_eq!
  have hbase_eq : heatParamBase G α' s x = fun z => χ z * (G₁ z + c₂ * G₂ z) := by
    ext z; unfold heatParamBase; dsimp only [χ, c₂, G₁, G₂]; push_cast; ring
  have hshift_part : ∀ (f : Func (n + 1)) (p : V (n + 1)) (i : Fin (n + 1)) (z : V (n + 1)),
      ContDiff ℝ ∞ f → partialAt i (fun w => f (w - p)) z = partialAt i f (z - p) := fun f p i z hf => by
    unfold partialAt
    have hcomp := (hf.differentiable (by simp) (z - p)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)
    change fderiv ℝ (f ∘ fun w => id w - p) z (axis i) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  have hshift_lap : ∀ (f : Func (n + 1)) (p : V (n + 1)) (z : V (n + 1)),
      ContDiff ℝ ∞ f → lap (fun w => f (w - p)) z = lap f (z - p) := fun f p z hf => by
    have hcomp_cd : ContDiff ℝ ∞ (fun w => f (w - p)) := hf.comp (contDiff_id.sub contDiff_const)
    rw [lap_eq_sum_partialAt hcomp_cd z, lap_eq_sum_partialAt hf (z - p)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : partialAt i (fun w => f (w - p)) = fun w => partialAt i f (w - p) :=
      funext fun w => hshift_part f p i w hf
    rw [heq]
    exact hshift_part (partialAt i f) p i z ((hf.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i)))
  have hres_eq : heatParamResCut G α' s x y =
      -α' * (2 * (∑ i : Fin (n + 1), partialAt i χ y * (partialAt i G₁ y + c₂ * partialAt i G₂ y)) +
        lap χ y * (G₁ y + c₂ * G₂ y)) := by
    have hcomb_cd : ContDiff ℝ ∞ (fun z => G₁ z + c₂ * G₂ z) := hG₁_cd.add (contDiff_const.mul hG₂_cd)
    have hlap_comb : lap (fun z => G₁ z + c₂ * G₂ z) y = lap G₁ y + c₂ * lap G₂ y := by
      rw [lap_eq_sum_partialAt hcomb_cd y, lap_eq_sum_partialAt hG₁_cd y, lap_eq_sum_partialAt hG₂_cd y,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : partialAt i (fun z => G₁ z + c₂ * G₂ z) =
          fun z => partialAt i G₁ z + c₂ * partialAt i G₂ z := by
        ext z; unfold partialAt
        have hd := (hG₁_cd.differentiable (by simp) z).hasFDerivAt.fun_add
          ((hG₂_cd.differentiable (by simp) z).hasFDerivAt.const_mul c₂)
        rw [hd.fderiv]; rfl
      rw [h1]
      have hp1 : ContDiff ℝ ∞ (partialAt i G₁) := (hG₁_cd.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
      have hp2 : ContDiff ℝ ∞ (partialAt i G₂) := (hG₂_cd.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
      have hd2 := (hp1.differentiable (by simp) y).hasFDerivAt.fun_add
        ((hp2.differentiable (by simp) y).hasFDerivAt.const_mul c₂)
      change fderiv ℝ (fun z => partialAt i G₁ z + c₂ * partialAt i G₂ z) y (axis i) = _
      rw [hd2.fderiv]; rfl
    have hpart_comb : ∀ i : Fin (n + 1),
        partialAt i (fun z => G₁ z + c₂ * G₂ z) y = partialAt i G₁ y + c₂ * partialAt i G₂ y := fun i => by
      unfold partialAt
      have hd := (hG₁_cd.differentiable (by simp) y).hasFDerivAt.fun_add
        ((hG₂_cd.differentiable (by simp) y).hasFDerivAt.const_mul c₂)
      rw [hd.fderiv]; rfl
    unfold heatParamResCut heatParamBaseDt
    rw [hbase_eq, lap_mul_eq hχ_cd hcomb_cd y, hlap_comb,
      hshift_lap (cGauss (n + 1) ((s : ℂ) * α')) x y (cGauss_contDiff (n + 1) _),
      hshift_lap (cGauss (n + 1) ((s : ℂ) * α')) (reflectPt Ω x) y (cGauss_contDiff (n + 1) _)]
    simp_rw [hpart_comb]
    dsimp only [χ, c₂]; push_cast; ring
  rw [hres_eq]
  -- If ‖y - x‖ < G.r₁ / 4 or G.r₁ / 2 < ‖y - x‖, both partialAt i χ y and lap χ y vanish!
  by_cases hann : G.r₁ / 4 ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ G.r₁ / 2
  · -- Annulus case: BOTH ‖y - x‖ ≥ G.r₁ / 32 AND (when c₂ ≠ 0) ‖y - reflectPt Ω x‖ ≥ G.r₁ / 32!
    have hsqrtL_pos : 0 < Real.sqrt s * L := mul_pos (Real.sqrt_pos.mpr hs) hL_pos
    have hsqrtL_le : Real.sqrt s * L ≤ L := by
      have hsq : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
      nlinarith
    have hterm_bd : ∀ p : V (n + 1), G.r₁ / 32 ≤ ‖y - p‖ → ‖y - p‖ ≤ G.r₁ + 1 →
        ‖α'‖ * ‖cGauss (n + 1) ((s : ℂ) * α') (y - p)‖ ≤
          (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 ∧
        ∀ i : Fin (n + 1),
          ‖α'‖ * ‖partialAt i (fun z => cGauss (n + 1) ((s : ℂ) * α') (z - p)) y‖ ≤
            ((G.r₁ + 1) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e *
              ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := fun p hp_lo hp_hi => by
      have hexp1 : Real.exp (-(‖y - p‖ ^ 2) / (4 * s * L ^ 2)) ≤ Real.exp (-c₀ / (Real.sqrt s * L) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_pow, Real.sq_sqrt hs.le,
          show -c₀ / (s * L ^ 2) = -((G.r₁ / 32) ^ 2) / (4 * s * L ^ 2) by dsimp only [c₀]; ring,
          neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by have := G.hr₁; positivity) hp_lo 2) (by positivity)
      have hexp2 := hexp_bd (Real.sqrt s * L) hsqrtL_pos
      have hpow_simp : (4 * Real.pi * (s * L ^ 2)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s * L) ^ (n + 7) =
          (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s * L) ^ 6 := by
        have h1 : (4 * Real.pi * (s * L ^ 2)) ^ (-((n + 1 : ℕ) : ℝ) / 2) =
            (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s * L) ^ (-((n + 1 : ℕ) : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [show s * L ^ 2 = (Real.sqrt s * L) ^ (2 : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, Real.sq_sqrt hs.le],
            ← Real.rpow_mul hsqrtL_pos.le]
          congr 1; ring
        rw [h1, mul_assoc, ← Real.rpow_natCast (Real.sqrt s * L) (n + 7),
          ← Real.rpow_add hsqrtL_pos,
          show -((n + 1 : ℕ) : ℝ) + ((n + 7 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have hG_bd : ‖cGauss (n + 1) ((s : ℂ) * α') (y - p)‖ ≤
          (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s * L) ^ 6 := by
        rw [norm_cGauss_scaled (n + 1) hα hs (y - p), cGauss_prefactor_eq (n + 1) hα hs]
        calc ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi * (s * L ^ 2)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(‖y - p‖ ^ 2) / (4 * s * L ^ 2))
            ≤ ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (4 * Real.pi * (s * L ^ 2)) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
              (C_e * (Real.sqrt s * L) ^ (n + 7)) :=
              mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity)
          _ = C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) *
              ((4 * Real.pi * (s * L ^ 2)) ^ (-((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s * L) ^ (n + 7)) := by ring
          _ = (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) *
              (Real.sqrt s * L) ^ 6 := by rw [hpow_simp]; ring
      have hpow6_le : L ^ 2 * (Real.sqrt s * L) ^ 6 ≤ L ^ 4 := by
        have h1 : (Real.sqrt s * L) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ hsqrtL_pos.le hsqrtL_le 6
        have h2 : L ^ 4 ≤ 1 := pow_le_one₀ hL_pos.le hL_le1
        calc L ^ 2 * (Real.sqrt s * L) ^ 6 ≤ L ^ 2 * L ^ 6 := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
          _ = L ^ 4 * L ^ 4 := by ring
          _ ≤ L ^ 4 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = L ^ 4 := mul_one _
      have hpow4_le : L ^ 2 * (Real.sqrt s * L) ^ 4 ≤ L ^ 4 := by
        have h1 : (Real.sqrt s * L) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hsqrtL_pos.le hsqrtL_le 4
        have h2 : L ^ 2 ≤ 1 := pow_le_one₀ hL_pos.le hL_le1
        calc L ^ 2 * (Real.sqrt s * L) ^ 4 ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
          _ = L ^ 4 * L ^ 2 := by ring
          _ ≤ L ^ 4 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = L ^ 4 := mul_one _
      refine ⟨?_, fun i => ?_⟩
      · calc ‖α'‖ * ‖cGauss (n + 1) ((s : ℂ) * α') (y - p)‖
            ≤ L ^ 2 * ((4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s * L) ^ 6) :=
              mul_le_mul hαn_le hG_bd (norm_nonneg _) (sq_nonneg L)
          _ = (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) *
              (L ^ 2 * (Real.sqrt s * L) ^ 6) := by ring
          _ ≤ (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 :=
              mul_le_mul_of_nonneg_left hpow6_le (by positivity)
      · rw [hshift_part (cGauss (n + 1) ((s : ℂ) * α')) p i y (cGauss_contDiff (n + 1) _),
          cGauss_partialAt (n + 1) hsα0 (y - p) i, norm_mul, norm_div, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg hs.le]
        have hzi : |(y - p) i| ≤ G.r₁ + 1 :=
          (show |(y - p) i| ≤ ‖y - p‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - p) i).trans hp_hi
        have hcancel : ‖α'‖ * (|(y - p) i| / (2 * (s * ‖α'‖))) = |(y - p) i| / (2 * s) := by
          field_simp [hs.ne', hαn.ne']
        rw [← mul_assoc, hcancel]
        have hdiv : |(y - p) i| / (2 * s) ≤ (G.r₁ + 1) / (2 * s) := div_le_div_of_nonneg_right hzi (by positivity)
        have hsplit_s : (Real.sqrt s * L) ^ 6 / s = L ^ 2 * (Real.sqrt s * L) ^ 4 := by
          have : (Real.sqrt s * L) ^ 2 = s * L ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.le]
          calc (Real.sqrt s * L) ^ 6 / s = ((Real.sqrt s * L) ^ 2 * (Real.sqrt s * L) ^ 4) / s := by ring
            _ = (s * L ^ 2 * (Real.sqrt s * L) ^ 4) / s := by rw [this]
            _ = L ^ 2 * (Real.sqrt s * L) ^ 4 := by field_simp [hs.ne']
        calc |(y - p) i| / (2 * s) * ‖cGauss (n + 1) ((s : ℂ) * α') (y - p)‖
            ≤ ((G.r₁ + 1) / (2 * s)) *
              ((4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (Real.sqrt s * L) ^ 6) :=
              mul_le_mul hdiv hG_bd (norm_nonneg _) (by have := G.hr₁; positivity)
          _ = ((G.r₁ + 1) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e *
              ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * ((Real.sqrt s * L) ^ 6 / s) := by ring
          _ = ((G.r₁ + 1) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e *
              ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * (L ^ 2 * (Real.sqrt s * L) ^ 4) := by rw [hsplit_s]
          _ ≤ ((G.r₁ + 1) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e *
              ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 :=
              mul_le_mul_of_nonneg_left hpow4_le (by have := G.hr₁; positivity)
    have h1 := hterm_bd x (by linarith [hann.1, G.hr₁]) (by linarith [hann.2, G.hr₁])
    have h2 : ‖c₂‖ * (‖α'‖ * ‖G₂ y‖) ≤
          (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 ∧
        ∀ i : Fin (n + 1), ‖c₂‖ * (‖α'‖ * ‖partialAt i G₂ y‖) ≤
          ((G.r₁ + 1) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e *
            ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := by
      have hsd_pos : 0 < sd Ω x := (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mpr hx
      by_cases hsd_le : sd Ω x ≤ G.r₁ / 2
      · have hsd_rc : |sd Ω x| ≤ G.r_c := by rw [abs_of_pos hsd_pos]; linarith [G.hr₁_rc]
        have href_lo := reflectPt_dist_ge_r1_div_32 hΩ G hx hsd_le (subset_closure hy) hann.1 hann.2
        have href_hi : ‖y - reflectPt Ω x‖ ≤ G.r₁ + 1 := by
          have hsub : y - reflectPt Ω x = (y - x) - (2 * sd Ω x) • normal Ω x := by unfold reflectPt; module
          rw [hsub]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, (G.hcol x hsd_rc).2.1, mul_one, Real.norm_of_nonneg (by positivity)]
          linarith [hann.2, G.hr₁_one]
        have hc2_le : ‖c₂‖ ≤ 1 := by
          dsimp only [c₂]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have ha : |colBump G (sd Ω x)| ≤ 1 := by rw [abs_of_nonneg (colBump G).nonneg]; exact (colBump G).le_one
          have hb : |partSign D (retract Ω x)| ≤ 1 := by unfold partSign; split_ifs <;> norm_num
          exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hraw := hterm_bd (reflectPt Ω x) href_lo href_hi
        exact ⟨(mul_le_mul hc2_le hraw.1 (by positivity) zero_le_one).trans_eq (one_mul _),
          fun i => (mul_le_mul hc2_le (hraw.2 i) (by positivity) zero_le_one).trans_eq (one_mul _)⟩
      · have hb0 : colBump G (sd Ω x) = 0 :=
          (colBump G).zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_pos hsd_pos]; dsimp [colBump]; exact (not_le.mp hsd_le).le)
        have hc20 : c₂ = 0 := by simp [c₂, hb0]
        rw [hc20, norm_zero, zero_mul]
        exact ⟨by positivity, fun _ => by rw [zero_mul]; have := G.hr₁; positivity⟩
    -- Assemble the triangle inequality for heatParamResCut!
    rw [norm_mul, norm_neg]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg α')).trans ?_
    rw [mul_add]
    have hsum_part : ‖α'‖ * ‖2 * ∑ i : Fin (n + 1), partialAt i χ y * (partialAt i G₁ y + c₂ * partialAt i G₂ y)‖ ≤
        2 * (2 * ((n + 1 : ℝ) * M₁ * (G.r₁ + 1) / 2)) *
          (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := by
      rw [norm_mul, Complex.norm_ofNat, ← mul_assoc, mul_comm ‖α'‖ 2, mul_assoc]
      have hterm_i : ∀ i : Fin (n + 1),
          ‖α'‖ * ‖partialAt i χ y * (partialAt i G₁ y + c₂ * partialAt i G₂ y)‖ ≤
            2 * M₁ * ((G.r₁ + 1) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e *
              ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := fun i => by
        rw [norm_mul, ← mul_assoc, mul_comm ‖α'‖, mul_assoc]
        have hχi : ‖partialAt i χ y‖ ≤ M₁ := by
          rw [show partialAt i χ y = partialAt i (fun w => ((locBump G w : ℝ) : ℂ)) (y - x) from
            hshift_part (fun w => ((locBump G w : ℝ) : ℂ)) x i y hloc_C]
          exact hM₁_bd i (y - x)
        have hg_i : ‖α'‖ * ‖partialAt i G₁ y + c₂ * partialAt i G₂ y‖ ≤
            2 * ((G.r₁ + 1) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e *
              ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := by
          refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg α')).trans ?_
          rw [mul_add, norm_mul, ← mul_assoc, mul_comm ‖α'‖ ‖c₂‖, mul_assoc]
          linarith [h1.2 i, h2.2 i]
        calc ‖partialAt i χ y‖ * (‖α'‖ * ‖partialAt i G₁ y + c₂ * partialAt i G₂ y‖)
            ≤ M₁ * (2 * ((G.r₁ + 1) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e *
                ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4) :=
              mul_le_mul hχi hg_i (by positivity) hM₁.le
          _ = 2 * M₁ * ((G.r₁ + 1) / 2) * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e *
                ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := by ring
      calc (2 : ℝ) * (‖α'‖ * ‖∑ i : Fin (n + 1), partialAt i χ y * (partialAt i G₁ y + c₂ * partialAt i G₂ y)‖)
          ≤ 2 * (‖α'‖ * ∑ i : Fin (n + 1), ‖partialAt i χ y * (partialAt i G₁ y + c₂ * partialAt i G₂ y)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg α')) zero_le_two
        _ = 2 * ∑ i : Fin (n + 1), ‖α'‖ * ‖partialAt i χ y * (partialAt i G₁ y + c₂ * partialAt i G₂ y)‖ := by
            rw [Finset.mul_sum]
        _ ≤ 2 * ∑ _i : Fin (n + 1), 2 * M₁ * ((G.r₁ + 1) / 2) *
              (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_i i) zero_le_two
        _ = 2 * (2 * ((n + 1 : ℝ) * M₁ * (G.r₁ + 1) / 2)) *
              (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := by
            simp [Finset.sum_const, Finset.card_univ]; ring
    have hlap_part : ‖α'‖ * ‖lap χ y * (G₁ y + c₂ * G₂ y)‖ ≤
        2 * M₂ * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := by
      rw [norm_mul, ← mul_assoc, mul_comm ‖α'‖, mul_assoc]
      have hχl : ‖lap χ y‖ ≤ M₂ := by
        rw [show lap χ y = lap (fun w => ((locBump G w : ℝ) : ℂ)) (y - x) from
          hshift_lap (fun w => ((locBump G w : ℝ) : ℂ)) x y hloc_C]
        exact hM₂_bd (y - x)
      have hg_v : ‖α'‖ * ‖G₁ y + c₂ * G₂ y‖ ≤
          2 * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := by
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg α')).trans ?_
        rw [mul_add, norm_mul, ← mul_assoc, mul_comm ‖α'‖ ‖c₂‖, mul_assoc]
        linarith [h1.1, h2.1]
      calc ‖lap χ y‖ * (‖α'‖ * ‖G₁ y + c₂ * G₂ y‖)
          ≤ M₂ * (2 * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4) :=
            mul_le_mul hχl hg_v (by positivity) hM₂.le
        _ = 2 * M₂ * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := by ring
    calc ‖α'‖ * ‖2 * ∑ i : Fin (n + 1), partialAt i χ y * (partialAt i G₁ y + c₂ * partialAt i G₂ y)‖ +
          ‖α'‖ * ‖lap χ y * (G₁ y + c₂ * G₂ y)‖
        ≤ 2 * (2 * ((n + 1 : ℝ) * M₁ * (G.r₁ + 1) / 2)) *
            (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 +
          2 * M₂ * (4 * Real.pi) ^ (-((n + 1 : ℕ) : ℝ) / 2) * C_e * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 :=
          add_le_add hsum_part hlap_part
      _ = C_cut * ρ ^ (((n + 1 : ℕ) : ℝ) / 2) * L ^ 4 := by dsimp only [C_cut]; ring
  · -- Outside the annulus, χ is locally constant near y, so partialAt i χ y = 0 and lap χ y = 0!
    have hconst : ∃ c : ℂ, χ =ᶠ[𝓝 y] fun _ => c := by
      rcases lt_or_ge ‖y - x‖ (G.r₁ / 4) with hlt | hge
      · refine ⟨1, ?_⟩
        filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hlt] with z hz
        have hb1 : locBump G (z - x) = 1 :=
          (locBump G).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; dsimp [locBump]; exact hz.le)
        simp [χ, hb1]
      · have hgt : G.r₁ / 2 < ‖y - x‖ := not_le.mp fun hle => hann ⟨hge, hle⟩
        refine ⟨0, ?_⟩
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt] with z hz
        have hb0 : locBump G (z - x) = 0 :=
          (locBump G).zero_of_le_dist (by rw [dist_zero_right]; dsimp [locBump]; exact hz.le)
        simp [χ, hb0]
    obtain ⟨c, hc⟩ := hconst
    have hp0 : ∀ i : Fin (n + 1), partialAt i χ y = 0 := fun i => by
      unfold partialAt; rw [hc.fderiv_eq]; simp
    have hlap0 : lap χ y = 0 := by
      rw [lap_eq_sum_partialAt hχ_cd y]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hev_p : partialAt i χ =ᶠ[𝓝 y] fun _ => 0 := by
        obtain ⟨U, hUeq, hUopen, hUy⟩ := _root_.eventually_nhds_iff.mp hc
        filter_upwards [hUopen.mem_nhds hUy] with z hz
        have hcz : χ =ᶠ[𝓝 z] fun _ => c := Filter.Eventually.mono (hUopen.mem_nhds hz) hUeq
        unfold partialAt; rw [hcz.fderiv_eq]; simp
      change fderiv ℝ (partialAt i χ) y (axis i) = 0
      rw [hev_p.fderiv_eq]; simp
    simp [hp0, hlap0]
    positivity

end Weyl.Dyn
