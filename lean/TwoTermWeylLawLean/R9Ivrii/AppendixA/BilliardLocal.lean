module

public import TwoTermWeylLawLean.R9Ivrii.FormalData
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local Billiard Geometry, Normal Uniqueness, Charts, Smoothness, and Similarities

Self-contained foundation for Appendix A built directly on `IvriiEuclideanLean.FormalData`
and Mathlib.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Ivrii.AppendixA

variable {d : ℕ}

/-! ## Basic linear/smooth helpers for `State d` and `E d` -/

def posCLM (d : ℕ) : State d →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap
    { toFun := pos
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def velCLM (d : ℕ) : State d →L[ℝ] E d :=
  LinearMap.toContinuousLinearMap
    { toFun := vel
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def stateCLM (d : ℕ) : (E d × E d) →L[ℝ] State d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => state p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem posCLM_apply (z : State d) : posCLM d z = pos z := rfl
@[simp] theorem velCLM_apply (z : State d) : velCLM d z = vel z := rfl
@[simp] theorem stateCLM_apply (p : E d × E d) : stateCLM d p = state p.1 p.2 := rfl
@[simp] theorem pos_state (x v : E d) : pos (state x v) = x := rfl
@[simp] theorem vel_state (x v : E d) : vel (state x v) = v := rfl
@[simp] theorem state_pos_vel (z : State d) : state (pos z) (vel z) = z := rfl

theorem state_ext {z₁ z₂ : State d} (h₁ : pos z₁ = pos z₂) (h₂ : vel z₁ = vel z₂) :
    z₁ = z₂ := by
  rw [← state_pos_vel z₁, ← state_pos_vel z₂, h₁, h₂]

theorem contDiff_pos {r : ℕ∞ω} : ContDiff ℝ r (pos (d := d)) :=
  (posCLM d).contDiff

theorem contDiff_vel {r : ℕ∞ω} : ContDiff ℝ r (vel (d := d)) :=
  (velCLM d).contDiff

theorem continuous_pos : Continuous (pos (d := d)) :=
  (posCLM d).continuous

theorem continuous_vel : Continuous (vel (d := d)) :=
  (velCLM d).continuous

theorem contDiff_state {r : ℕ∞ω} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → E d} {s : Set X} (hf : ContDiffOn ℝ r f s) (hg : ContDiffOn ℝ r g s) :
    ContDiffOn ℝ r (fun x => state (f x) (g x)) s :=
  (stateCLM d).contDiff.comp_contDiffOn (hf.prodMk hg)

theorem contDiffAt_state {r : ℕ∞ω} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → E d} {x : X} (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x) :
    ContDiffAt ℝ r (fun y => state (f y) (g y)) x :=
  (stateCLM d).contDiff.contDiffAt.comp x (hf.prodMk hg)

theorem domain_mono {r₁ r₂ : ℕ∞ω} {Ω : Set (E d)} (h : Domain r₁ Ω) (hle : r₂ ≤ r₁) :
    Domain r₂ Ω := by
  rcases h with ⟨ho, hb, hc, hbd⟩
  refine ⟨ho, hb, hc, fun x hx => ?_⟩
  rcases hbd x hx with ⟨f, hf, U, hU, hcd⟩
  exact ⟨f, hf, U, hU, hcd.of_le hle⟩

theorem contDiffAt_gradient_of_contDiffOn {f : E d → ℝ} {U : Set (E d)} {x : E d}
    {m r : ℕ∞ω} (hU : U ∈ 𝓝 x) (hf : ContDiffOn ℝ r f U) (hm : m + 1 ≤ r) :
    ContDiffAt ℝ m (gradient f) x := by
  have h1 : ContDiffAt ℝ r f x := hf.contDiffAt hU
  have h2 : ContDiffAt ℝ (m + 1) f x := h1.of_le hm
  have hfd : ContDiffAt ℝ m (fderiv ℝ f) x := h2.fderiv_right (by simp)
  have hgrad : gradient f = fun y => (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ f y) := by
    ext y; rfl
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ (E d)).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x hfd

/-! ## Period 1 has no regular fixed points -/

theorem fixed_one_empty (Ω : Set (E d)) : fixed Ω 1 = ∅ := by
  ext z
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨⟨hzs, htr⟩, hfix⟩
  have ht0 := htr 0 Nat.zero_lt_one
  simp only [Function.iterate_zero, id_eq] at ht0
  have hfl : 0 < flight Ω z := ht0.1.1.1
  have hv : vel z ≠ 0 := by
    intro h0
    have := hzs.2.1
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hpos : pos (B Ω z) = pos z := congrArg pos (by simpa using hfix)
  simp only [B, pos_state, impact, ray] at hpos
  have hsmul : flight Ω z • vel z = 0 := by
    have := sub_eq_zero.mpr hpos
    simpa [add_sub_cancel_left] using this
  rcases smul_eq_zero.mp hsmul with h | h
  · exact hfl.ne' h
  · exact hv h

/-! ## Properties of `reflect` -/

theorem reflect_self {n v : E d} (hn : ‖n‖ = 1) : reflect n (reflect n v) = v := by
  simp only [reflect, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
    mul_one]
  module

theorem inner_reflect_left {n u v : E d} (hn : ‖n‖ = 1) :
    ⟪reflect n u, reflect n v⟫ = ⟪u, v⟫ := by
  simp only [reflect, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [real_inner_comm u n]
  ring

theorem norm_reflect {n v : E d} (hn : ‖n‖ = 1) : ‖reflect n v‖ = ‖v‖ := by
  have h : ‖reflect n v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_reflect_left hn]
  nlinarith [norm_nonneg (reflect n v), norm_nonneg v]

theorem inner_normal_reflect {n v : E d} (hn : ‖n‖ = 1) :
    ⟪n, reflect n v⟫ = -⟪n, v⟫ := by
  simp only [reflect, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
    mul_one]
  ring

/-! ## Uniqueness and local smoothness of `normal Ω` -/

theorem hasDerivAt_comp_line {f : E d → ℝ} {x v : E d} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) ⟪gradient f x, v⟫ (0 : ℝ) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h1
    exact h1.const_add x
  have h0 : x + (0 : ℝ) • v = x := by simp
  have h2 := (h0 ▸ hf.hasGradientAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
  simp only [h0, Function.comp_def, InnerProductSpace.toDual_apply_apply] at h2
  exact h2

theorem defines_gradient_eq {Ω : Set (E d)} {x : E d} {f g : E d → ℝ}
    (hf : Defines Ω x f) (hfd : ContDiffAt ℝ 1 f x)
    (hg : Defines Ω x g) (hgd : ContDiffAt ℝ 1 g x) :
    gradient f x = gradient g x := by
  have hhalf : ∀ v : E d, 0 < ⟪gradient f x, v⟫ → 0 ≤ ⟪gradient g x, v⟫ := by
    intro v hv
    have hcurve : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 : x + (0 : ℝ) • v = x := by simp
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by rw [h0])
    have hfv := hasDerivAt_comp_line (v := v) (hfd.differentiableAt (by simp))
    have hgv := hasDerivAt_comp_line (v := v) (hgd.differentiableAt (by simp))
    have hfpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (x + t • v) := by
      have hslope : Tendsto (fun t : ℝ => (f (x + t • v) - f x) / t) (𝓝[>] 0)
          (𝓝 ⟪gradient f x, v⟫) := by
        simpa [slope_def_field, zero_add, div_eq_inv_mul] using hfv.tendsto_slope_zero_right
      filter_upwards [hslope.eventually (Ioi_mem_nhds hv), self_mem_nhdsWithin] with t ht ht0
      rw [hf.1, sub_zero] at ht
      exact (div_pos_iff_of_pos_right ht0).mp ht
    have hgpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g (x + t • v) := by
      filter_upwards [hfpos, hcurve.eventually hf.2.2, hcurve.eventually hg.2.2] with t hft h1 h2
      exact h2.mp (h1.mpr hft)
    have hslope_g : Tendsto (fun t : ℝ => (g (x + t • v) - g x) / t) (𝓝[>] 0)
        (𝓝 ⟪gradient g x, v⟫) := by
      simpa [slope_def_field, zero_add, div_eq_inv_mul] using hgv.tendsto_slope_zero_right
    exact ge_of_tendsto hslope_g (by
      filter_upwards [hgpos, self_mem_nhdsWithin] with t hgt ht0
      rw [hg.1, sub_zero]
      exact (div_pos hgt ht0).le)
  set u := gradient f x
  set w := gradient g x
  have hu : ‖u‖ = 1 := hf.2.1
  have hw : ‖w‖ = 1 := hg.2.1
  have horth : ∀ z : E d, ⟪u, z⟫ = 0 → ⟪w, z⟫ = 0 := by
    intro z hz
    have hpos : ∀ ε : ℝ, 0 < ε → 0 ≤ ⟪w, ε • u + z⟫ := fun ε hε =>
      hhalf _ (by
        rw [inner_add_right, inner_smul_right, hz, add_zero, real_inner_self_eq_norm_sq, hu]
        positivity)
    have hneg : ∀ ε : ℝ, 0 < ε → 0 ≤ ⟪w, ε • u - z⟫ := fun ε hε =>
      hhalf _ (by
        rw [inner_sub_right, inner_smul_right, hz, sub_zero, real_inner_self_eq_norm_sq, hu]
        positivity)
    have h1 : 0 ≤ ⟪w, z⟫ := by
      by_contra hlt
      push Not at hlt
      have hnegz : 0 < -⟪w, z⟫ := by linarith
      have hε : 0 < (-⟪w, z⟫) / (2 * (|⟪w, u⟫| + 1)) := by positivity
      have h3 := hpos _ hε
      rw [inner_add_right, inner_smul_right] at h3
      have h4 : (-⟪w, z⟫) / (2 * (|⟪w, u⟫| + 1)) * ⟪w, u⟫ ≤ (-⟪w, z⟫) / 2 := by
        have hle : ⟪w, u⟫ ≤ |⟪w, u⟫| + 1 := by linarith [le_abs_self ⟪w, u⟫]
        calc (-⟪w, z⟫) / (2 * (|⟪w, u⟫| + 1)) * ⟪w, u⟫
            ≤ (-⟪w, z⟫) / (2 * (|⟪w, u⟫| + 1)) * (|⟪w, u⟫| + 1) :=
              mul_le_mul_of_nonneg_left hle hε.le
          _ = (-⟪w, z⟫) / 2 := by field_simp
      linarith
    have h2 : ⟪w, z⟫ ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hε : 0 < ⟪w, z⟫ / (2 * (|⟪w, u⟫| + 1)) := by positivity
      have h3 := hneg _ hε
      rw [inner_sub_right, inner_smul_right] at h3
      have h4 : ⟪w, z⟫ / (2 * (|⟪w, u⟫| + 1)) * ⟪w, u⟫ ≤ ⟪w, z⟫ / 2 := by
        have hle : ⟪w, u⟫ ≤ |⟪w, u⟫| + 1 := by linarith [le_abs_self ⟪w, u⟫]
        calc ⟪w, z⟫ / (2 * (|⟪w, u⟫| + 1)) * ⟪w, u⟫
            ≤ ⟪w, z⟫ / (2 * (|⟪w, u⟫| + 1)) * (|⟪w, u⟫| + 1) :=
              mul_le_mul_of_nonneg_left hle hε.le
          _ = ⟪w, z⟫ / 2 := by field_simp
      linarith
    linarith
  have hw_eq : w = ⟪u, w⟫ • u := by
    have hz : ⟪u, w - ⟪u, w⟫ • u⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
    have hzw := horth (w - ⟪u, w⟫ • u) hz
    have hsq : ‖w - ⟪u, w⟫ • u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, hzw, inner_smul_left,
        RCLike.conj_to_real, hz, mul_zero, sub_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hnonneg : 0 ≤ ⟪u, w⟫ := by
    rw [real_inner_comm]
    exact hhalf u (by rw [real_inner_self_eq_norm_sq, hu]; norm_num)
  have hnorm : |⟪u, w⟫| = 1 := by
    have := congrArg norm hw_eq
    rw [hw, norm_smul, hu, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  have h1 : ⟪u, w⟫ = 1 := by rwa [abs_of_nonneg hnonneg] at hnorm
  rw [hw_eq, h1, one_smul]

theorem defines_normal_eq {Ω : Set (E d)} {x : E d} {f : E d → ℝ}
    (hf : Defines Ω x f) (hfd : ContDiffAt ℝ 1 f x) :
    normal Ω x = gradient f x := by
  unfold normal
  have hex : ∃ g, Defines Ω x g ∧ ContDiffAt ℝ 1 g x := ⟨f, hf, hfd⟩
  simp only [hex, ↓reduceDIte]
  exact defines_gradient_eq hex.choose_spec.1 hex.choose_spec.2 hf hfd

theorem norm_normal_eq_one {r : ℕ∞ω} {Ω : Set (E d)} {x : E d}
    (hΩ : Domain r Ω) (hr : 1 ≤ r) (hx : x ∈ frontier Ω) :
    ‖normal Ω x‖ = 1 := by
  rcases hΩ.2.2.2 x hx with ⟨f, hf, U, hU, hcd⟩
  have h1 : ContDiffAt ℝ 1 f x := (hcd.contDiffAt hU).of_le hr
  rw [defines_normal_eq hf h1]
  exact hf.2.1

theorem defines_normal_eq_div_norm_eventually {r : ℕ∞ω} {Ω : Set (E d)} {x : E d} {f : E d → ℝ}
    {U : Set (E d)} (hΩ : IsOpen Ω) (hf : Defines Ω x f) (hU : U ∈ 𝓝 x)
    (hcd : ContDiffOn ℝ r f U) (hr : 1 ≤ r) :
    ∀ᶠ y in 𝓝 x, gradient f y ≠ 0 ∧
      (y ∈ frontier Ω → f y = 0 ∧ normal Ω y = (‖gradient f y‖)⁻¹ • gradient f y) := by
  have hf1 : ContDiffOn ℝ 1 f U := hcd.of_le hr
  have hgc : ContinuousAt (gradient f) x :=
    (contDiffAt_gradient_of_contDiffOn hU hf1 (m := 0) (by simp)).continuousAt
  have hgnz : gradient f x ≠ 0 := by
    intro h0; have := hf.2.1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hgnz_ev : ∀ᶠ y in 𝓝 x, gradient f y ≠ 0 := hgc.eventually_ne hgnz
  have hmem_int : ∀ᶠ y in 𝓝 x, y ∈ interior U :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)
  have hdef_ev : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, (z ∈ Ω ↔ 0 < f z) :=
    hf.2.2.eventually_nhds
  filter_upwards [hgnz_ev, hmem_int, hdef_ev] with y hny hyU hydef
  refine ⟨hny, fun hyfr => ?_⟩
  have hfU : U ∈ 𝓝 y := mem_of_superset (isOpen_interior.mem_nhds hyU) interior_subset
  have hfy_cd : ContDiffAt ℝ 1 f y := hf1.contDiffAt hfU
  have hfy0 : f y = 0 := by
    have hcont : ContinuousAt f y := hfy_cd.continuousAt
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneg : ∀ᶠ z in 𝓝 y, f z < 0 := hcont.eventually (Iio_mem_nhds hlt)
      have hdisj : ∀ᶠ z in 𝓝 y, z ∉ Ω := by
        filter_upwards [hneg, hydef] with z hzf hziff
        exact fun hzΩ => not_lt.mpr hzf.le (hziff.mp hzΩ)
      have : y ∉ closure Ω := by
        rw [mem_closure_iff_nhds]
        push Not
        exact ⟨{z | z ∉ Ω}, hdisj, by ext z; simp⟩
      exact this hyfr.1
    · have hpos : ∀ᶠ z in 𝓝 y, 0 < f z := hcont.eventually (Ioi_mem_nhds hgt)
      have hsub : ∀ᶠ z in 𝓝 y, z ∈ Ω := by
        filter_upwards [hpos, hydef] with z hzf hziff
        exact hziff.mpr hzf
      have hyΩ : y ∈ Ω := hsub.self_of_nhds
      have : y ∈ interior Ω := by rwa [hΩ.interior_eq]
      exact hyfr.2 this
  set c := ‖gradient f y‖
  have hc : 0 < c := norm_pos_iff.mpr hny
  set g : E d → ℝ := fun z => c⁻¹ * f z
  have hg_cd : ContDiffAt ℝ 1 g y := contDiffAt_const.mul hfy_cd
  have hg_grad : gradient g y = c⁻¹ • gradient f y := by
    have h1 : HasFDerivAt f (InnerProductSpace.toDual ℝ (E d) (gradient f y)) y :=
      (hfy_cd.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
    have h2 : HasFDerivAt g (c⁻¹ • InnerProductSpace.toDual ℝ (E d) (gradient f y)) y :=
      h1.const_mul c⁻¹
    have h3 : HasGradientAt g (c⁻¹ • gradient f y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa [map_smul] using h2
    exact h3.gradient
  have hg_def : Defines Ω y g := by
    refine ⟨by simp [g, hfy0], ?_, ?_⟩
    · rw [hg_grad, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
    · filter_upwards [hydef] with z hz
      rw [hz]
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc)).symm
  exact ⟨hfy0, by rw [defines_normal_eq hg_def hg_cd, hg_grad]⟩

theorem normal_contDiffAt_extension {m r : ℕ∞ω} {Ω : Set (E d)} {x : E d}
    (hΩ : Domain r Ω) (hm : m + 1 ≤ r) (hx : x ∈ frontier Ω) :
    ∃ ν : E d → E d, ContDiffAt ℝ m ν x ∧ ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → normal Ω y = ν y := by
  have hr1 : 1 ≤ r := le_trans (by simp) hm
  rcases hΩ.2.2.2 x hx with ⟨f, hf, U, hU, hcd⟩
  refine ⟨fun y => (‖gradient f y‖)⁻¹ • gradient f y, ?_, ?_⟩
  · have hgc : ContDiffAt ℝ m (gradient f) x := contDiffAt_gradient_of_contDiffOn hU hcd hm
    have hgnz : gradient f x ≠ 0 := by
      intro h0; have := hf.2.1; rw [h0, norm_zero] at this; exact zero_ne_one this
    have hnorm : ContDiffAt ℝ m (fun y => ‖gradient f y‖) x := hgc.norm ℝ hgnz
    have hinv : ContDiffAt ℝ m (fun y => (‖gradient f y‖)⁻¹) x := hnorm.inv (norm_ne_zero_iff.mpr hgnz)
    exact hinv.smul hgc
  · filter_upwards [defines_normal_eq_div_norm_eventually hΩ.1 hf hU hcd hr1] with y hy hfr
    exact (hy.2 hfr).2

/-! ## Helper for 2×2 lower-triangular `ContinuousLinearEquiv` -/

def shearCLE {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (L : X →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) : (X × ℝ) ≃L[ℝ] (X × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1, L p.1 + c * p.2)
      invFun := fun q => (q.1, c⁻¹ * (q.2 - L q.1))
      left_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp; field_simp; ring)
      right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp; field_simp; ring)
      map_add' := fun p q => Prod.ext rfl (by dsimp; rw [map_add]; ring)
      map_smul' := fun s p => Prod.ext rfl (by dsimp; rw [map_smul, smul_eq_mul]; ring) }

/-! ## Orthonormal frames, local height graphs, and local section charts -/

/-- An orthonormal frame in `E d` with `n` as the distinguished unit normal and
`hor : E (d - 1) →ₗᵢ[ℝ] E d` spanning `nᗮ`. -/
structure OrthoFrame (d : ℕ) where
  n : E d
  hor : E (d - 1) →ₗᵢ[ℝ] E d
  norm_n : ‖n‖ = 1
  orth : ∀ X : E (d - 1), ⟪n, hor X⟫ = 0
  decomp : ∀ v : E d, ∃ X : E (d - 1), v = hor X + ⟪n, v⟫ • n

namespace OrthoFrame

def proj (F : OrthoFrame d) : E d →L[ℝ] E (d - 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i : Fin (d - 1) =>
        ⟪F.hor (EuclideanSpace.single i (1 : ℝ)), v⟫
      map_add' := fun u v => by ext i; simp [inner_add_right]
      map_smul' := fun c v => by ext i; simp [inner_smul_right] }

theorem proj_hor (F : OrthoFrame d) (X : E (d - 1)) : F.proj (F.hor X) = X := by
  ext i
  change ⟪F.hor (EuclideanSpace.single i (1 : ℝ)), F.hor X⟫ = X.ofLp i
  rw [F.hor.inner_map_map, EuclideanSpace.inner_single_left]
  simp

theorem proj_n (F : OrthoFrame d) : F.proj F.n = 0 := by
  ext i
  change ⟪F.hor (EuclideanSpace.single i (1 : ℝ)), F.n⟫ = 0
  rw [real_inner_comm]
  exact F.orth _

theorem proj_add_normal (F : OrthoFrame d) (X : E (d - 1)) (z : ℝ) :
    F.proj (F.hor X + z • F.n) = X := by
  rw [map_add, map_smul, F.proj_hor, F.proj_n, smul_zero, add_zero]

theorem inner_n_hor_add (F : OrthoFrame d) (X : E (d - 1)) (z : ℝ) :
    ⟪F.n, F.hor X + z • F.n⟫ = z := by
  rw [inner_add_right, F.orth, zero_add, inner_smul_right, real_inner_self_eq_norm_sq, F.norm_n,
    one_pow, mul_one]

theorem reconstruct (F : OrthoFrame d) (v : E d) :
    F.hor (F.proj v) + ⟪F.n, v⟫ • F.n = v := by
  rcases F.decomp v with ⟨X, hX⟩
  have h1 : F.proj v = X := by rw [hX, F.proj_add_normal]
  rw [h1, ← hX]

theorem norm_sq_eq (F : OrthoFrame d) (v : E d) :
    ‖v‖ ^ 2 = ‖F.proj v‖ ^ 2 + ⟪F.n, v⟫ ^ 2 := by
  conv_lhs => rw [← F.reconstruct v]
  have h0 : ⟪F.hor (F.proj v), F.n⟫ = 0 := by rw [real_inner_comm]; exact F.orth _
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    F.hor.inner_map_map, real_inner_self_eq_norm_sq, inner_smul_right, inner_smul_left,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, F.norm_n,
    F.orth, h0]
  ring

theorem exists_of_unit (hd : 1 ≤ d) {n : E d} (hn : ‖n‖ = 1) :
    ∃ F : OrthoFrame d, F.n = n := by
  let K : Submodule ℝ (E d) := ℝ ∙ n
  have hdimK : Module.finrank ℝ K = 1 :=
    finrank_span_singleton (fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn)
  have hdim_sum : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = d := by
    have := Submodule.finrank_add_finrank_orthogonal K
    simpa [finrank_euclideanSpace_fin] using this
  have hdim_orth : Module.finrank ℝ Kᗮ = d - 1 := by omega
  let b : OrthonormalBasis (Fin (d - 1)) ℝ Kᗮ :=
    (stdOrthonormalBasis ℝ Kᗮ).reindex (Fintype.equivFinOfCardEq (by simp [hdim_orth]))
  let hor : E (d - 1) →ₗᵢ[ℝ] E d :=
    Kᗮ.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨⟨n, hor, hn, ?_, ?_⟩, rfl⟩
  · intro X
    have hmem : hor X ∈ Kᗮ := (b.repr.symm X).2
    have hnK : n ∈ K := Submodule.mem_span_singleton_self n
    exact hmem n hnK
  · intro v
    have hmem : v - ⟪n, v⟫ • n ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self, mul_zero]
    refine ⟨b.repr ⟨v - ⟪n, v⟫ • n, hmem⟩, ?_⟩
    have hsub : hor (b.repr ⟨v - ⟪n, v⟫ • n, hmem⟩) = v - ⟪n, v⟫ • n := by
      change (b.repr.symm (b.repr ⟨v - ⟪n, v⟫ • n, hmem⟩) : E d) = v - ⟪n, v⟫ • n
      simp
    rw [hsub, sub_add_cancel]

end OrthoFrame

/-- Split `E (2 * d - 2)` into two `E (d - 1)` halves via linear maps. -/
def pairToE (hd : 2 ≤ d) : (E (d - 1) × E (d - 1)) ≃L[ℝ] E (2 * d - 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 fun i : Fin (2 * d - 2) =>
        if h : i.val < d - 1 then p.1.ofLp ⟨i.val, h⟩
        else p.2.ofLp ⟨i.val - (d - 1), by omega⟩
      invFun := fun y =>
        (WithLp.toLp 2 fun i : Fin (d - 1) => y.ofLp ⟨i.val, by omega⟩,
         WithLp.toLp 2 fun i : Fin (d - 1) => y.ofLp ⟨i.val + (d - 1), by omega⟩)
      left_inv := fun ⟨x, y⟩ => by
        ext i
        · simp [i.isLt]
        · have h1 : ¬ (i.val + (d - 1) < d - 1) := by omega
          simp [h1]
      right_inv := fun y => by
        ext i
        by_cases h : i.val < d - 1
        · simp [h]
        · have h2 : i.val - (d - 1) + (d - 1) = i.val := by omega
          simp [h, h2]
      map_add' := fun p q => by
        ext i
        by_cases h : i.val < d - 1 <;> simp [h]
      map_smul' := fun c p => by
        ext i
        by_cases h : i.val < d - 1 <;> simp [h] }

/-! ## Local height graph of `frontier Ω` (with `ContDiffOn ℝ r` on an open ball!) -/

theorem exists_local_height_graph {r : ℕ∞ω} {Ω : Set (E d)} {x₀ : E d}
    (hΩ : Domain r Ω) (hr : 1 ≤ r) (hx₀ : x₀ ∈ frontier Ω)
    (F : OrthoFrame d) (hFn : F.n = normal Ω x₀) :
    ∃ h : E (d - 1) → ℝ, ∃ ε > 0, ∃ η > 0,
      ContDiffOn ℝ r h (Metric.ball 0 ε) ∧ h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧
      (∀ X : E (d - 1), ‖X‖ < ε → |h X| < η) ∧
      (∀ X : E (d - 1), ∀ z : ℝ, ‖X‖ < ε → |z| < η →
        ((x₀ + F.hor X + z • F.n) ∈ Ω ↔ h X < z) ∧
        ((x₀ + F.hor X + z • F.n) ∈ frontier Ω ↔ z = h X)) := by
  rcases hΩ.2.2.2 x₀ hx₀ with ⟨f, hf, U, hU, hcd⟩
  have hcdAt : ContDiffAt ℝ r f x₀ := hcd.contDiffAt hU
  have hf1 : ContDiffAt ℝ 1 f x₀ := hcdAt.of_le hr
  have hgrad : gradient f x₀ = F.n := by rw [hFn, defines_normal_eq hf hf1]
  let p0 : E (d - 1) × ℝ := (0, 0)
  let φ : E (d - 1) × ℝ → E d := fun p => x₀ + F.hor p.1 + p.2 • F.n
  let G : E (d - 1) × ℝ → E (d - 1) × ℝ := fun p => (p.1, f (φ p))
  have hφ_cd : ContDiff ℝ r φ :=
    (contDiff_const.add (F.hor.toContinuousLinearMap.contDiff.comp contDiff_fst)).add
      (contDiff_snd.smul contDiff_const)
  have hφ0 : φ p0 = x₀ := by simp [φ, p0]
  have hG_cd : ContDiffAt ℝ r G p0 :=
    contDiffAt_fst.prodMk ((hφ0 ▸ hcdAt).comp p0 hφ_cd.contDiffAt)
  have hG0 : G p0 = p0 := by simp [G, p0, hφ0, hf.1]
  have hφ_fderiv_at : ∀ q : E (d - 1) × ℝ, HasFDerivAt φ
      ((F.hor.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (E (d - 1)) ℝ)) +
        (ContinuousLinearMap.snd ℝ (E (d - 1)) ℝ).smulRight F.n) q := fun q => by
    have h1 := (hasFDerivAt_const x₀ q).fun_add
      (F.hor.toContinuousLinearMap.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).smul_const F.n
    simpa [φ, zero_add] using h1.fun_add h2
  have hf_fderiv : HasFDerivAt (fun p => f (φ p))
      (ContinuousLinearMap.snd ℝ (E (d - 1)) ℝ) p0 := by
    have h1 := (hφ0 ▸ (hf1.differentiableAt (by simp)).hasGradientAt.hasFDerivAt).comp p0 (hφ_fderiv_at p0)
    have hlin : (InnerProductSpace.toDual ℝ (E d) (gradient f (φ p0))).comp
        ((F.hor.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (E (d - 1)) ℝ)) +
          (ContinuousLinearMap.snd ℝ (E (d - 1)) ℝ).smulRight F.n) =
        ContinuousLinearMap.snd ℝ (E (d - 1)) ℝ := by
      ext x
      · simp [hφ0, hgrad, F.orth]
      · simp [hφ0, hgrad, F.norm_n]
    rw [hlin] at h1
    exact h1
  have hG_fderiv : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ (E (d - 1) × ℝ) :
      (E (d - 1) × ℝ) →L[ℝ] (E (d - 1) × ℝ)) p0 := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p0)).prodMk hf_fderiv
    have hlin : (ContinuousLinearMap.fst ℝ (E (d - 1)) ℝ).prod
        (ContinuousLinearMap.snd ℝ (E (d - 1)) ℝ) =
        (ContinuousLinearEquiv.refl ℝ (E (d - 1) × ℝ) : (E (d - 1) × ℝ) →L[ℝ] (E (d - 1) × ℝ)) := by
      ext x <;> simp
    rw [hlin] at h1
    exact h1
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0] at hr; exact not_le_of_gt (by simp : (0 : ℕ∞ω) < 1) hr
  have hG_strict : HasStrictFDerivAt G
      (ContinuousLinearEquiv.refl ℝ (E (d - 1) × ℝ) : (E (d - 1) × ℝ) →L[ℝ] (E (d - 1) × ℝ)) p0 :=
    hG_cd.hasStrictFDerivAt hG_fderiv hr_ne
  let eG := hG_cd.toOpenPartialHomeomorph G hG_fderiv hr_ne
  let Ginv := hG_cd.localInverse hG_fderiv hr_ne
  have hGinv_fderiv : HasStrictFDerivAt Ginv
      (ContinuousLinearEquiv.refl ℝ (E (d - 1) × ℝ) : (E (d - 1) × ℝ) →L[ℝ] (E (d - 1) × ℝ)) p0 := by
    have := hG_strict.to_localInverse
    rwa [hG0] at this
  let h : E (d - 1) → ℝ := fun X => (Ginv (X, 0)).2
  have hh0 : h 0 = 0 := by
    have h1 : Ginv (G p0) = p0 := hG_cd.localInverse_apply_image hG_fderiv hr_ne
    rw [hG0] at h1
    simp [h, p0, h1]
  have hh_fderiv : fderiv ℝ h 0 = 0 := by
    have h1 : HasFDerivAt (fun X : E (d - 1) => (X, (0 : ℝ)))
        (ContinuousLinearMap.inl ℝ (E (d - 1)) ℝ) 0 :=
      (hasFDerivAt_id (0 : E (d - 1))).prodMk (hasFDerivAt_const (0 : ℝ) (0 : E (d - 1)))
    have hG0' : Ginv (0, 0) = p0 := by
      have := hG_cd.localInverse_apply_image hG_fderiv hr_ne
      rwa [hG0] at this
    have h2 := (hG0' ▸ hasFDerivAt_snd (𝕜 := ℝ) (p := p0)).comp (0 : E (d - 1))
      (hGinv_fderiv.hasFDerivAt.comp (0 : E (d - 1)) h1)
    have hlin : (ContinuousLinearMap.snd ℝ (E (d - 1)) ℝ).comp
        (((ContinuousLinearEquiv.refl ℝ (E (d - 1) × ℝ) :
          (E (d - 1) × ℝ) →L[ℝ] (E (d - 1) × ℝ))).comp
          (ContinuousLinearMap.inl ℝ (E (d - 1)) ℝ)) = 0 := by
      ext X; simp
    rw [hlin] at h2
    exact h2.fderiv
  have hright_inv : ∀ᶠ p in 𝓝 p0, G (Ginv p) = p := by
    have := hG_strict.eventually_right_inverse
    rwa [hG0] at this
  have hright_X : ∀ᶠ X in 𝓝 (0 : E (d - 1)), G (Ginv (X, 0)) = (X, 0) :=
    ((continuous_id.prodMk continuous_const).tendsto 0).eventually hright_inv
  have hfz_zero : ∀ᶠ X in 𝓝 (0 : E (d - 1)), f (φ (X, h X)) = 0 := by
    filter_upwards [hright_X] with X hX
    have h1 : (Ginv (X, 0)).1 = X := congrArg Prod.fst hX
    have h2 : f (φ (Ginv (X, 0))) = 0 := congrArg Prod.snd hX
    have hpair : Ginv (X, 0) = (X, h X) := Prod.ext h1 rfl
    rwa [hpair] at h2
  have hgrad_cont : ContinuousAt (gradient f) x₀ :=
    (contDiffAt_gradient_of_contDiffOn hU (hcd.of_le hr) (m := 0) (by simp)).continuousAt
  have hdz_pos : ∀ᶠ p in 𝓝 p0,
      0 < ⟪gradient f (φ p), F.n⟫ ∧ ContDiffAt ℝ r f (φ p) ∧ (φ p ∈ Ω ↔ 0 < f (φ p)) := by
    have h1 : ∀ᶠ y in 𝓝 x₀, 0 < ⟪gradient f y, F.n⟫ := by
      have hc : ContinuousAt (fun y => ⟪gradient f y, F.n⟫) x₀ :=
        hgrad_cont.inner continuousAt_const
      have h0 : 0 < ⟪gradient f x₀, F.n⟫ := by
        rw [hgrad, real_inner_self_eq_norm_sq, F.norm_n]; norm_num
      exact hc.eventually (Ioi_mem_nhds h0)
    have h2 : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ r f y := by
      filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)] with y hy
      exact hcd.contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)
    have htend : Tendsto φ (𝓝 p0) (𝓝 x₀) := by
      have := hφ_cd.continuous.tendsto p0
      rwa [hφ0] at this
    exact htend.eventually (h1.and (h2.and hf.2.2))
  have hGinv_cd_ev : ∀ᶠ q in 𝓝 p0, ContDiffAt ℝ r Ginv q := by
    have htarget : eG.target ∈ 𝓝 p0 := by
      have := eG.open_target.mem_nhds (hG_cd.image_mem_toOpenPartialHomeomorph_target hG_fderiv hr_ne)
      rwa [hG0] at this
    have hGinv_tend : Tendsto Ginv (𝓝 p0) (𝓝 p0) := by
      have h1 : Ginv p0 = p0 := by
        have := hG_cd.localInverse_apply_image hG_fderiv hr_ne
        rwa [hG0] at this
      have := hGinv_fderiv.continuousAt.tendsto
      rwa [h1] at this
    filter_upwards [htarget, hGinv_tend.eventually hdz_pos] with q hqt hqgood
    have hq_cd_f : ContDiffAt ℝ r f (φ (eG.symm q)) := hqgood.2.1
    have hq_cd_G : ContDiffAt ℝ r G (eG.symm q) :=
      contDiffAt_fst.prodMk (hq_cd_f.comp (eG.symm q) hφ_cd.contDiffAt)
    set p := eG.symm q
    set g := gradient f (φ p)
    set cg := ⟪g, F.n⟫
    have hcg : cg ≠ 0 := hqgood.1.ne'
    let Lg : E (d - 1) →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (E d) g).comp F.hor.toContinuousLinearMap
    let Eq := shearCLE Lg hcg
    have hq_fd : HasFDerivAt G (Eq : (E (d - 1) × ℝ) →L[ℝ] (E (d - 1) × ℝ)) p := by
      have hfd1 := ((hq_cd_f.of_le hr).differentiableAt (by simp)).hasGradientAt.hasFDerivAt
      have hfd2 := hfd1.comp p (hφ_fderiv_at p)
      have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk hfd2
      have hlin : (ContinuousLinearMap.fst ℝ (E (d - 1)) ℝ).prod
          ((InnerProductSpace.toDual ℝ (E d) g).comp
            ((F.hor.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (E (d - 1)) ℝ)) +
              (ContinuousLinearMap.snd ℝ (E (d - 1)) ℝ).smulRight F.n)) =
          (Eq : (E (d - 1) × ℝ) →L[ℝ] (E (d - 1) × ℝ)) := by
        apply ContinuousLinearMap.ext
        rintro ⟨X, t⟩
        apply Prod.ext
        · rfl
        · change ⟪g, F.hor X + t • F.n⟫ = ⟪g, F.hor X⟫ + ⟪g, F.n⟫ * t
          rw [inner_add_right, inner_smul_right]; ring
      rw [hlin] at hprod
      exact hprod
    exact eG.contDiffAt_symm hqt hq_fd hq_cd_G
  have hh_cd_ev : ∀ᶠ X in 𝓝 (0 : E (d - 1)), ContDiffAt ℝ r h X := by
    have htend : Tendsto (fun X : E (d - 1) => (X, (0 : ℝ))) (𝓝 0) (𝓝 p0) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [htend.eventually hGinv_cd_ev] with X hX
    exact contDiffAt_snd.comp X (hX.comp X (contDiffAt_id.prodMk contDiffAt_const))
  rw [Metric.eventually_nhds_iff] at hdz_pos hfz_zero hh_cd_ev
  rcases hdz_pos with ⟨δ₁, hδ₁, hdz_ball⟩
  rcases hfz_zero with ⟨δ₂, hδ₂, hfz_ball⟩
  rcases hh_cd_ev with ⟨δ₄, hδ₄, hh_cd_ball⟩
  have hh_cont : ContinuousAt h 0 := (hh_cd_ball (by simp [hδ₄])).continuousAt
  have hh_small : ∀ᶠ X in 𝓝 (0 : E (d - 1)), |h X| < δ₁ / 2 := by
    have : |h 0| < δ₁ / 2 := by rw [hh0, abs_zero]; linarith
    exact (continuous_abs.continuousAt.comp (by simpa [hh0] using hh_cont)).eventually (Iio_mem_nhds this)
  rw [Metric.eventually_nhds_iff] at hh_small
  rcases hh_small with ⟨δ₃, hδ₃, hh_ball⟩
  let ε := min (min (min (δ₁ / 2) δ₂) δ₃) δ₄
  let η := δ₁ / 2
  have hε : 0 < ε := lt_min (lt_min (lt_min (by linarith) hδ₂) hδ₃) hδ₄
  have hη : 0 < η := by positivity
  refine ⟨h, ε, hε, η, hη, ?_, hh0, hh_fderiv, ?_, ?_⟩
  · intro X hX
    have hX4 : dist X 0 < δ₄ := lt_of_lt_of_le (Metric.mem_ball.mp hX) (min_le_right _ _)
    exact (hh_cd_ball hX4).contDiffWithinAt
  · intro X hX
    exact hh_ball (by
      simpa [dist_zero_right] using
        lt_of_lt_of_le hX (le_trans (min_le_left _ _) (min_le_right _ _)))
  · intro X z hX hz
    have hXδ₁ : ‖X‖ < δ₁ / 2 :=
      lt_of_lt_of_le hX (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hXδ₂ : ‖X‖ < δ₂ :=
      lt_of_lt_of_le hX (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hXδ₃ : ‖X‖ < δ₃ :=
      lt_of_lt_of_le hX (le_trans (min_le_left _ _) (min_le_right _ _))
    have hhXη : |h X| < η := hh_ball (by simpa [dist_zero_right] using hXδ₃)
    have hball_pt : ∀ t : ℝ, |t| < η → dist (X, t) p0 < δ₁ := by
      intro t ht
      change max (dist X 0) (dist t 0) < δ₁
      rw [dist_zero_right, dist_zero_right, Real.norm_eq_abs]
      exact max_lt (by linarith) (by dsimp [η] at ht; linarith)
    have hmono : StrictMonoOn (fun t : ℝ => f (φ (X, t))) (Ioo (-η) η) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo (-η) η)
      · intro t ht
        have hp := hdz_ball (hball_pt t (abs_lt.mpr ht))
        have hdiff : DifferentiableAt ℝ f (φ (X, t)) := (hp.2.1.of_le hr).differentiableAt (by simp)
        have hline : HasDerivAt (fun s : ℝ => φ (X, s)) F.n t := by
          have h1 : HasDerivAt (fun s : ℝ => s • F.n) ((1 : ℝ) • F.n) t :=
            (hasDerivAt_id t).smul_const F.n
          rw [one_smul] at h1
          exact h1.const_add (x₀ + F.hor X)
        exact (hdiff.hasFDerivAt.comp_hasDerivAt t hline).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        have hp := hdz_ball (hball_pt t (abs_lt.mpr ht))
        have hdiff : DifferentiableAt ℝ f (φ (X, t)) := (hp.2.1.of_le hr).differentiableAt (by simp)
        have hline : HasDerivAt (fun s : ℝ => φ (X, s)) F.n t := by
          have h1 : HasDerivAt (fun s : ℝ => s • F.n) ((1 : ℝ) • F.n) t :=
            (hasDerivAt_id t).smul_const F.n
          rw [one_smul] at h1
          exact h1.const_add (x₀ + F.hor X)
        have hd_eq : HasDerivAt (fun s : ℝ => f (φ (X, s))) ⟪gradient f (φ (X, t)), F.n⟫ t := by
          have h2 := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
          simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply] at h2
          exact h2
        rw [hd_eq.deriv]
        exact hp.1
    have hf_hX : f (φ (X, h X)) = 0 := hfz_ball (by simpa [dist_zero_right] using hXδ₂)
    have h_mem : h X ∈ Ioo (-η) η := abs_lt.mp hhXη
    have hz_mem : z ∈ Ioo (-η) η := abs_lt.mp hz
    have hpos_iff : 0 < f (φ (X, z)) ↔ h X < z := by
      rw [← hf_hX]
      exact hmono.lt_iff_lt h_mem hz_mem
    have hΩ_iff : φ (X, z) ∈ Ω ↔ h X < z :=
      (hdz_ball (hball_pt z hz)).2.2.trans hpos_iff
    refine ⟨hΩ_iff, ?_⟩
    constructor
    · intro hfr
      have h1 : ¬ (h X < z) := fun hlt => hfr.2 (hΩ.1.interior_eq.symm ▸ hΩ_iff.mpr hlt)
      have h2 : ¬ (z < h X) := by
        intro hlt
        have hneg : f (φ (X, z)) < 0 := by
          rw [← hf_hX]; exact hmono hz_mem h_mem hlt
        have hfcont : ContinuousAt f (φ (X, z)) :=
          (hdz_ball (hball_pt z hz)).2.1.continuousAt
        have hnev : ∀ᶠ y in 𝓝 (φ (X, z)), y ∉ Ω := by
          have hφ_open : ∀ᶠ y in 𝓝 (φ (X, z)), f y < 0 := hfcont.eventually (Iio_mem_nhds hneg)
          have hφ_def : ∀ᶠ y in 𝓝 (φ (X, z)), (y ∈ Ω ↔ 0 < f y) := by
            have hinv_cont : Continuous (fun y : E d => (F.proj (y - x₀), ⟪F.n, y - x₀⟫)) :=
              (F.proj.continuous.comp (continuous_id.sub continuous_const)).prodMk
                (continuous_const.inner (continuous_id.sub continuous_const))
            have hopen : IsOpen {y : E d | dist (F.proj (y - x₀), ⟪F.n, y - x₀⟫) p0 < δ₁} :=
              isOpen_lt (hinv_cont.dist continuous_const) continuous_const
            have hmem : φ (X, z) ∈ {y : E d | dist (F.proj (y - x₀), ⟪F.n, y - x₀⟫) p0 < δ₁} := by
              change dist (F.proj (x₀ + F.hor X + z • F.n - x₀), ⟪F.n, x₀ + F.hor X + z • F.n - x₀⟫) p0 < δ₁
              have hsub : x₀ + F.hor X + z • F.n - x₀ = F.hor X + z • F.n := by abel
              rw [hsub, F.proj_add_normal, F.inner_n_hor_add]
              exact hball_pt z hz
            filter_upwards [hopen.mem_nhds hmem] with y hy
            have hy_eq : φ (F.proj (y - x₀), ⟪F.n, y - x₀⟫) = y := by
              simp only [φ]
              have := F.reconstruct (y - x₀)
              calc x₀ + F.hor (F.proj (y - x₀)) + ⟪F.n, y - x₀⟫ • F.n
                  = x₀ + (F.hor (F.proj (y - x₀)) + ⟪F.n, y - x₀⟫ • F.n) := by abel
                _ = x₀ + (y - x₀) := by rw [this]
                _ = y := by abel
            have := (hdz_ball hy).2.2
            rwa [hy_eq] at this
          filter_upwards [hφ_open, hφ_def] with y hy1 hy2
          exact fun hyΩ => not_lt.mpr hy1.le (hy2.mp hyΩ)
        have : φ (X, z) ∉ closure Ω := by
          rw [mem_closure_iff_nhds]; push Not
          exact ⟨{y | y ∉ Ω}, hnev, by ext y; simp⟩
        exact this hfr.1
      linarith
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [mem_closure_iff_nhds]
        intro V hV
        have hcont_t : ContinuousAt (fun t : ℝ => φ (X, t)) (h X) :=
          (hφ_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
        have hev : ∀ᶠ t in 𝓝 (h X), φ (X, t) ∈ V ∧ t ∈ Ioo (-η) η :=
          (hcont_t.eventually hV).and (isOpen_Ioo.mem_nhds h_mem)
        rw [Metric.eventually_nhds_iff] at hev
        rcases hev with ⟨r₀, hr₀, hr₀_ball⟩
        let t₁ := h X + r₀ / 2
        have ht₁ : dist t₁ (h X) < r₀ := by
          rw [Real.dist_eq, show t₁ - h X = r₀ / 2 by dsimp [t₁]; ring,
            abs_of_pos (by positivity)]
          linarith
        have ⟨hV1, hI1⟩ := hr₀_ball ht₁
        have ht₁_gt : h X < t₁ := by dsimp [t₁]; linarith
        have hΩ1 : φ (X, t₁) ∈ Ω := by
          have := (hdz_ball (hball_pt t₁ (abs_lt.mpr hI1))).2.2
          rw [this, ← hf_hX]
          exact hmono h_mem hI1 ht₁_gt
        exact ⟨φ (X, t₁), hV1, hΩ1⟩
      · rw [hΩ.1.interior_eq]
        intro hmem
        exact lt_irrefl (h X) (hΩ_iff.mp hmem)

/-! ## Local section `Chart r Ω U p` around any `z₀ ∈ sectionSpace Ω` -/

theorem exists_local_chart_of_frame (hd : 2 ≤ d) {r : ℕ∞ω} {Ω : Set (E d)} {z₀ : State d}
    (hΩ : Domain r Ω) (hr : 1 ≤ r) (hz₀ : z₀ ∈ sectionSpace Ω)
    (F : OrthoFrame d) (hFn : F.n = normal Ω (pos z₀)) :
    ∃ (h : E (d - 1) → ℝ) (U : Set (E (2 * d - 2))) (p : E (2 * d - 2) → State d),
      ContDiffAt ℝ r h 0 ∧ h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧
      Chart r Ω U p ∧
      (pairToE hd (0, F.proj (vel z₀))) ∈ U ∧
      p (pairToE hd (0, F.proj (vel z₀))) = z₀ ∧
      (∀ y : E (2 * d - 2),
        let X := ((pairToE hd).symm y).1
        let W := ((pairToE hd).symm y).2
        p y = state (pos z₀ + F.hor X + h X • F.n)
          (F.hor W + Real.sqrt (1 - ‖W‖ ^ 2) • F.n)) := by
  set x₀ := pos z₀
  set v₀ := vel z₀
  set W₀ := F.proj v₀
  rcases exists_local_height_graph hΩ hr hz₀.1 F hFn with
    ⟨h, ε, hε, η, hη, hh_cdOn, hh0, hh_fd, hh_bd, hgraph⟩
  have hh_cd : ContDiffAt ℝ r h 0 := hh_cdOn.contDiffAt (Metric.ball_mem_nhds 0 hε)
  rcases normal_contDiffAt_extension hΩ (m := 0) (by simpa using hr) hz₀.1 with
    ⟨ν, hν_cd, hν_eq⟩
  have hv₀_n : 0 < ⟪F.n, v₀⟫ := by rw [hFn]; exact hz₀.2.2
  have hW₀_sq : ‖W₀‖ ^ 2 + ⟪F.n, v₀⟫ ^ 2 = 1 := by
    have := F.norm_sq_eq v₀; rw [hz₀.2.1, one_pow] at this; linarith
  have hW₀_lt : ‖W₀‖ < 1 := by nlinarith [norm_nonneg W₀]
  have hsqrt₀ : Real.sqrt (1 - ‖W₀‖ ^ 2) = ⟪F.n, v₀⟫ := by
    rw [show 1 - ‖W₀‖ ^ 2 = ⟪F.n, v₀⟫ ^ 2 by linarith, Real.sqrt_sq hv₀_n.le]
  let p : E (2 * d - 2) → State d := fun y =>
    let X := ((pairToE hd).symm y).1
    let W := ((pairToE hd).symm y).2
    state (x₀ + F.hor X + h X • F.n) (F.hor W + Real.sqrt (1 - ‖W‖ ^ 2) • F.n)
  let a : State d → E (2 * d - 2) := fun z =>
    pairToE hd (F.proj (pos z - x₀), F.proj (vel z))
  let y₀ : E (2 * d - 2) := pairToE hd (0, W₀)
  have hp0 : p y₀ = z₀ := by
    apply state_ext
    · simp [p, y₀, hh0, x₀]
    · simp only [p, y₀, vel_state, ContinuousLinearEquiv.symm_apply_apply, hsqrt₀]
      exact F.reconstruct v₀
  have ha_cd : ContDiff ℝ r a :=
    (pairToE hd).toContinuousLinearMap.contDiff.comp
      ((F.proj.contDiff.comp (contDiff_pos.sub contDiff_const)).prodMk
        (F.proj.contDiff.comp contDiff_vel))
  have ha_left : ∀ y : E (2 * d - 2), a (p y) = y := by
    intro y
    simp only [a, p, pos_state, vel_state]
    have hsub : x₀ + F.hor ((pairToE hd).symm y).1 + h ((pairToE hd).symm y).1 • F.n - x₀ =
        F.hor ((pairToE hd).symm y).1 + h ((pairToE hd).symm y).1 • F.n := by abel
    rw [hsub, F.proj_add_normal, F.proj_add_normal]
    exact (pairToE hd).apply_symm_apply y
  have hpos_cont : ContinuousAt (fun X : E (d - 1) => x₀ + F.hor X + h X • F.n) 0 :=
    (continuousAt_const.add (F.hor.continuous.continuousAt)).add
      (hh_cd.continuousAt.smul continuousAt_const)
  have hpos0 : x₀ + F.hor 0 + h 0 • F.n = x₀ := by simp [hh0]
  have hν_at_x0 : ν x₀ = F.n := by rw [← hν_eq.self_of_nhds hz₀.1, hFn]
  have hvel_cont : ContinuousAt (fun W : E (d - 1) => F.hor W + Real.sqrt (1 - ‖W‖ ^ 2) • F.n) W₀ :=
    F.hor.continuous.continuousAt.add
      ((Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.sub (continuousAt_id.norm.pow 2))).smul continuousAt_const)
  have hvel0 : F.hor W₀ + Real.sqrt (1 - ‖W₀‖ ^ 2) • F.n = v₀ := by
    rw [hsqrt₀]; exact F.reconstruct v₀
  have hν_inner_pos : ∀ᶠ y in 𝓝 y₀,
      ‖((pairToE hd).symm y).1‖ < ε ∧
      ‖((pairToE hd).symm y).2‖ < 1 ∧
      (pos (p y) ∈ frontier Ω → normal Ω (pos (p y)) = ν (pos (p y))) ∧
      0 < ⟪ν (pos (p y)), vel (p y)⟫ := by
    have hfst : Tendsto (fun y => ((pairToE hd).symm y).1) (𝓝 y₀) (𝓝 0) := by
      have := (continuous_fst.comp (pairToE hd).symm.continuous).tendsto y₀
      simpa only [Function.comp_def, y₀, ContinuousLinearEquiv.symm_apply_apply] using this
    have hsnd : Tendsto (fun y => ((pairToE hd).symm y).2) (𝓝 y₀) (𝓝 W₀) := by
      have := (continuous_snd.comp (pairToE hd).symm.continuous).tendsto y₀
      simpa only [Function.comp_def, y₀, ContinuousLinearEquiv.symm_apply_apply] using this
    have hp_pos_tend : Tendsto (fun y => pos (p y)) (𝓝 y₀) (𝓝 x₀) := by
      have h1 := hpos_cont.tendsto.comp hfst
      rw [hpos0] at h1
      exact h1
    have hp_vel_tend : Tendsto (fun y => vel (p y)) (𝓝 y₀) (𝓝 v₀) := by
      have h1 := hvel_cont.tendsto.comp hsnd
      rw [hvel0] at h1
      exact h1
    have hν_tend : Tendsto (fun y => ν (pos (p y))) (𝓝 y₀) (𝓝 F.n) := by
      have := hν_cd.continuousAt.tendsto.comp hp_pos_tend
      rwa [hν_at_x0] at this
    have h2 : ∀ᶠ y in 𝓝 y₀, ‖((pairToE hd).symm y).1‖ < ε := by
      have h0 : ‖(0 : E (d - 1))‖ < ε := by simpa using hε
      exact hfst.eventually (continuous_norm.continuousAt.eventually (Iio_mem_nhds h0))
    have h3 : ∀ᶠ y in 𝓝 y₀, ‖((pairToE hd).symm y).2‖ < 1 :=
      hsnd.eventually ((continuous_norm.tendsto W₀).eventually (Iio_mem_nhds hW₀_lt))
    have h4 : ∀ᶠ y in 𝓝 y₀, pos (p y) ∈ frontier Ω → normal Ω (pos (p y)) = ν (pos (p y)) :=
      hp_pos_tend.eventually hν_eq
    have h5 : ∀ᶠ y in 𝓝 y₀, 0 < ⟪ν (pos (p y)), vel (p y)⟫ :=
      (hν_tend.inner hp_vel_tend).eventually (Ioi_mem_nhds hv₀_n)
    exact h2.and (h3.and (h4.and h5))
  rw [Metric.eventually_nhds_iff] at hν_inner_pos
  rcases hν_inner_pos with ⟨ρ, hρ, hρ_ball⟩
  let U : Set (E (2 * d - 2)) := Metric.ball y₀ ρ
  let V : Set (State d) := {z | a z ∈ U ∧ |⟪F.n, pos z - x₀⟫| < η ∧ 0 < ⟪F.n, vel z⟫}
  refine ⟨h, U, p, hh_cd, hh0, hh_fd, ?_, Metric.mem_ball_self hρ, hp0, fun _ => rfl⟩
  refine ⟨⟨Metric.isOpen_ball, ?_, a, fun y _ => ha_left y, fun y _ =>
    ⟨univ, univ_mem, ha_cd.contDiffOn⟩⟩, V, ?_, ?_⟩
  · intro y hy
    have hgood := hρ_ball hy
    have hX_cd : ContDiffAt ℝ r (fun w => ((pairToE hd).symm w).1) y :=
      contDiffAt_fst.comp y (pairToE hd).symm.toContinuousLinearMap.contDiff.contDiffAt
    have hW_cd : ContDiffAt ℝ r (fun w => ((pairToE hd).symm w).2) y :=
      contDiffAt_snd.comp y (pairToE hd).symm.toContinuousLinearMap.contDiff.contDiffAt
    have hh_at : ContDiffAt ℝ r h ((pairToE hd).symm y).1 :=
      hh_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hgood.1))
    have hh_comp : ContDiffAt ℝ r (fun w => h ((pairToE hd).symm w).1) y :=
      hh_at.comp y hX_cd
    have hpos_cd : ContDiffAt ℝ r (fun w => pos (p w)) y :=
      (contDiffAt_const.add (F.hor.toContinuousLinearMap.contDiff.contDiffAt.comp y hX_cd)).add
        (hh_comp.smul contDiffAt_const)
    have hrad_pos : 1 - ‖((pairToE hd).symm y).2‖ ^ 2 ≠ 0 := by
      have hlt : ‖((pairToE hd).symm y).2‖ < 1 := hgood.2.1
      nlinarith [norm_nonneg ((pairToE hd).symm y).2]
    have hnormsq_cd : ContDiffAt ℝ r (fun w => 1 - ‖((pairToE hd).symm w).2‖ ^ 2) y := by
      have hinner : ContDiffAt ℝ r (fun w => ⟪((pairToE hd).symm w).2, ((pairToE hd).symm w).2⟫) y :=
        hW_cd.inner ℝ hW_cd
      have heq : (fun w => 1 - ‖((pairToE hd).symm w).2‖ ^ 2) =
          (fun w => 1 - ⟪((pairToE hd).symm w).2, ((pairToE hd).symm w).2⟫) := by
        ext w; rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact contDiffAt_const.sub hinner
    have hsqrt_cd : ContDiffAt ℝ r (fun w => Real.sqrt (1 - ‖((pairToE hd).symm w).2‖ ^ 2)) y :=
      ContDiffAt.sqrt hnormsq_cd hrad_pos
    have hvel_cd : ContDiffAt ℝ r (fun w => vel (p w)) y :=
      (F.hor.toContinuousLinearMap.contDiff.contDiffAt.comp y hW_cd).add
        (hsqrt_cd.smul contDiffAt_const)
    exact (contDiffAt_state hpos_cd hvel_cd).contDiffWithinAt
  · have h1 : IsOpen {z : State d | a z ∈ U} := Metric.isOpen_ball.preimage ha_cd.continuous
    have h2 : IsOpen {z : State d | |⟪F.n, pos z - x₀⟫| < η} :=
      isOpen_lt (continuous_abs.comp (continuous_const.inner (continuous_pos.sub continuous_const)))
        continuous_const
    have h3 : IsOpen {z : State d | 0 < ⟪F.n, vel z⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_vel)
    exact h1.inter (h2.inter h3)
  · ext z
    constructor
    · rintro ⟨y, hyU, rfl⟩
      have hgood := hρ_ball hyU
      set X := ((pairToE hd).symm y).1
      set W := ((pairToE hd).symm y).2
      have hXε : ‖X‖ < ε := hgood.1
      have hW1 : ‖W‖ < 1 := hgood.2.1
      have hhXη : |h X| < η := hh_bd X hXε
      have hfr : pos (p y) ∈ frontier Ω := (hgraph X (h X) hXε hhXη).2.mpr rfl
      have hrad_pos : 0 < 1 - ‖W‖ ^ 2 := by nlinarith [norm_nonneg W]
      have hvel_norm : ‖vel (p y)‖ = 1 := by
        have hsq := F.norm_sq_eq (vel (p y))
        simp only [p, vel_state, F.proj_add_normal, F.inner_n_hor_add] at hsq
        change ‖vel (p y)‖ ^ 2 = ‖W‖ ^ 2 + Real.sqrt (1 - ‖W‖ ^ 2) ^ 2 at hsq
        rw [Real.sq_sqrt hrad_pos.le] at hsq
        have h1 : ‖vel (p y)‖ ^ 2 = 1 := by linarith
        nlinarith [norm_nonneg (vel (p y))]
      have hvel_inward : 0 < ⟪normal Ω (pos (p y)), vel (p y)⟫ := by
        rw [hgood.2.2.1 hfr]; exact hgood.2.2.2
      refine ⟨⟨hfr, hvel_norm, hvel_inward⟩, ?_, ?_, ?_⟩
      · rwa [ha_left]
      · have hsub : pos (p y) - x₀ = F.hor X + h X • F.n := by simp [p]; abel
        rw [hsub, F.inner_n_hor_add]; exact hhXη
      · simp only [p, vel_state, F.inner_n_hor_add]
        exact Real.sqrt_pos.mpr hrad_pos
    · rintro ⟨hzs, haU, hηz, hvn⟩
      refine ⟨a z, haU, ?_⟩
      have hgood := hρ_ball haU
      set X := F.proj (pos z - x₀)
      set W := F.proj (vel z)
      have ha_symm : (pairToE hd).symm (a z) = (X, W) := (pairToE hd).symm_apply_apply (X, W)
      have hXε : ‖X‖ < ε := by simpa [ha_symm] using hgood.1
      have hpos_decomp : pos z = x₀ + F.hor X + ⟪F.n, pos z - x₀⟫ • F.n := by
        have hrec := F.reconstruct (pos z - x₀)
        calc pos z = x₀ + (pos z - x₀) := by abel
          _ = x₀ + (F.hor X + ⟪F.n, pos z - x₀⟫ • F.n) := by conv_lhs => rw [← hrec]
          _ = x₀ + F.hor X + ⟪F.n, pos z - x₀⟫ • F.n := by abel
      have hz_eq_h : ⟪F.n, pos z - x₀⟫ = h X := by
        have hfr : (x₀ + F.hor X + ⟪F.n, pos z - x₀⟫ • F.n) ∈ frontier Ω := by
          rw [← hpos_decomp]; exact hzs.1
        exact (hgraph X ⟪F.n, pos z - x₀⟫ hXε hηz).2.mp hfr
      have hvn_eq : ⟪F.n, vel z⟫ = Real.sqrt (1 - ‖W‖ ^ 2) := by
        have hsq := F.norm_sq_eq (vel z)
        rw [hzs.2.1, one_pow] at hsq
        have h1 : 1 - ‖W‖ ^ 2 = ⟪F.n, vel z⟫ ^ 2 := by linarith
        rw [h1, Real.sqrt_sq hvn.le]
      apply state_ext
      · simp only [p, pos_state, ha_symm, ← hz_eq_h, ← hpos_decomp]
      · simp only [p, vel_state, ha_symm, ← hvn_eq]
        exact F.reconstruct (vel z)

theorem exists_local_chart (hd : 2 ≤ d) {r : ℕ∞ω} {Ω : Set (E d)} {z₀ : State d}
    (hΩ : Domain r Ω) (hr : 1 ≤ r) (hz₀ : z₀ ∈ sectionSpace Ω) :
    ∃ U p x, Chart r Ω U p ∧ x ∈ U ∧ p x = z₀ := by
  have hn : ‖normal Ω (pos z₀)‖ = 1 := norm_normal_eq_one hΩ hr hz₀.1
  rcases OrthoFrame.exists_of_unit (by omega) hn with ⟨F, hFn⟩
  rcases exists_local_chart_of_frame hd hΩ hr hz₀ F hFn with
    ⟨_, U, p, _, _, _, hChart, hxU, hpx, _⟩
  exact ⟨U, p, _, hChart, hxU, hpx⟩

/-! ## Local smoothness of `flight`, `impact`, `B Ω`, and `(B Ω)^[q]` -/

theorem B_mem_sectionSpace {r : ℕ∞ω} {Ω : Set (E d)} {z : State d}
    (hΩ : Domain r Ω) (hr : 1 ≤ r) (hz : z ∈ sectionSpace Ω) (ht : Transverse Ω z) :
    B Ω z ∈ sectionSpace Ω := by
  have hfr : impact Ω z ∈ frontier Ω := ht.1.1.2
  have hn : ‖normal Ω (impact Ω z)‖ = 1 := norm_normal_eq_one hΩ hr hfr
  refine ⟨hfr, ?_, ?_⟩
  · simp only [B, vel_state, norm_reflect hn, hz.2.1]
  · simp only [B, pos_state, vel_state, inner_normal_reflect hn]
    linarith [ht.2]

theorem B_contDiffAt_extension {m r : ℕ∞ω} {Ω : Set (E d)} {z₀ : State d}
    (hΩ : Domain r Ω) (hm : m + 1 ≤ r) (hz₀ : z₀ ∈ sectionSpace Ω) (ht₀ : Transverse Ω z₀) :
    ∃ (τ : State d → ℝ) (Φ : State d → State d),
      ContDiffAt ℝ r τ z₀ ∧ ContDiffAt ℝ m Φ z₀ ∧
      τ z₀ = flight Ω z₀ ∧ Φ z₀ = B Ω z₀ ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ sectionSpace Ω →
        Transverse Ω z ∧ flight Ω z = τ z ∧ B Ω z = Φ z ∧ B Ω z ∈ sectionSpace Ω := by
  have hr1 : 1 ≤ r := le_trans (by simp) hm
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0] at hr1; exact not_le_of_gt (by simp : (0 : ℕ∞ω) < 1) hr1
  set t₀ := flight Ω z₀
  set x₀ := pos z₀
  set v₀ := vel z₀
  set x₁ := impact Ω z₀
  have ht₀_pos : 0 < t₀ := ht₀.1.1.1
  have hx₁_fr : x₁ ∈ frontier Ω := ht₀.1.1.2
  rcases hΩ.2.2.2 x₀ hz₀.1 with ⟨f₀, hf₀, U₀, hU₀, hcd₀⟩
  rcases hΩ.2.2.2 x₁ hx₁_fr with ⟨f₁, hf₁, U₁, hU₁, hcd₁⟩
  rcases normal_contDiffAt_extension hΩ hm hx₁_fr with ⟨ν₁, hν₁_cd, hν₁_eq⟩
  have hgrad₀ : gradient f₀ x₀ = normal Ω x₀ := (defines_normal_eq hf₀ ((hcd₀.contDiffAt hU₀).of_le hr1)).symm
  have hgrad₁ : gradient f₁ x₁ = normal Ω x₁ := (defines_normal_eq hf₁ ((hcd₁.contDiffAt hU₁).of_le hr1)).symm
  let p0 : State d × ℝ := (z₀, t₀)
  let rmap : State d × ℝ → E d := fun p => ray p.1 p.2
  let H : State d × ℝ → State d × ℝ := fun p => (p.1, f₁ (ray p.1 p.2))
  have hrmap_cd : ContDiff ℝ r rmap :=
    (contDiff_pos.comp contDiff_fst).add (contDiff_snd.smul (contDiff_vel.comp contDiff_fst))
  have hrmap0 : ray z₀ t₀ = x₁ := rfl
  have hH_cd : ContDiffAt ℝ r H p0 :=
    contDiffAt_fst.prodMk ((hrmap0 ▸ hcd₁.contDiffAt hU₁).comp p0 hrmap_cd.contDiffAt)
  have hH0 : H p0 = (z₀, 0) := by simp [H, p0, hrmap0, hf₁.1]
  let L_pos : State d →L[ℝ] E d := posCLM d + t₀ • velCLM d
  have hrmap_fd : HasFDerivAt rmap
      (L_pos.comp (ContinuousLinearMap.fst ℝ (State d) ℝ) +
        (ContinuousLinearMap.snd ℝ (State d) ℝ).smulRight v₀) p0 := by
    have h1 := (posCLM d).hasFDerivAt.comp p0 (hasFDerivAt_fst (𝕜 := ℝ) (p := p0))
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p0)).fun_smul
      ((velCLM d).hasFDerivAt.comp p0 (hasFDerivAt_fst (𝕜 := ℝ) (p := p0)))
    have hsum := h1.fun_add h2
    have hlin : (posCLM d).comp (ContinuousLinearMap.fst ℝ (State d) ℝ) +
        (p0.2 • ((velCLM d).comp (ContinuousLinearMap.fst ℝ (State d) ℝ)) +
          (ContinuousLinearMap.snd ℝ (State d) ℝ).smulRight ((velCLM d ∘ Prod.fst) p0)) =
        L_pos.comp (ContinuousLinearMap.fst ℝ (State d) ℝ) +
          (ContinuousLinearMap.snd ℝ (State d) ℝ).smulRight v₀ := by
      apply ContinuousLinearMap.ext
      rintro ⟨dz, dt⟩
      change pos dz + (t₀ • vel dz + dt • v₀) = (pos dz + t₀ • vel dz) + dt • v₀
      abel
    rw [hlin] at hsum
    exact hsum
  let c : ℝ := ⟪normal Ω x₁, v₀⟫
  have hc_neg : c < 0 := ht₀.2
  have hc_ne : c ≠ 0 := hc_neg.ne
  let L₁ : State d →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (E d) (normal Ω x₁)).comp L_pos
  let E_H := shearCLE L₁ hc_ne
  have hH_fd : HasFDerivAt H (E_H : (State d × ℝ) →L[ℝ] (State d × ℝ)) p0 := by
    have hf1_fd : HasFDerivAt (fun p => f₁ (rmap p))
        (L₁.comp (ContinuousLinearMap.fst ℝ (State d) ℝ) +
          c • ContinuousLinearMap.snd ℝ (State d) ℝ) p0 := by
      have h1 := (hrmap0 ▸ ((hcd₁.contDiffAt hU₁).of_le hr1).differentiableAt (by simp)).hasGradientAt.hasFDerivAt
      have h2 := h1.comp p0 hrmap_fd
      have hlin : (InnerProductSpace.toDual ℝ (E d) (gradient f₁ (rmap p0))).comp
          (L_pos.comp (ContinuousLinearMap.fst ℝ (State d) ℝ) +
            (ContinuousLinearMap.snd ℝ (State d) ℝ).smulRight v₀) =
          L₁.comp (ContinuousLinearMap.fst ℝ (State d) ℝ) +
            c • ContinuousLinearMap.snd ℝ (State d) ℝ := by
        apply ContinuousLinearMap.ext
        rintro ⟨dz, dt⟩
        change ⟪gradient f₁ x₁, L_pos dz + dt • v₀⟫ = ⟪normal Ω x₁, L_pos dz⟫ + c * dt
        rw [hgrad₁, inner_add_right, inner_smul_right]; ring
      rw [hlin] at h2
      exact h2
    have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (p := p0)).prodMk hf1_fd
    have hlin : (ContinuousLinearMap.fst ℝ (State d) ℝ).prod
        (L₁.comp (ContinuousLinearMap.fst ℝ (State d) ℝ) +
          c • ContinuousLinearMap.snd ℝ (State d) ℝ) =
        (E_H : (State d × ℝ) →L[ℝ] (State d × ℝ)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dz, dt⟩
      rfl
    rw [hlin] at hprod
    exact hprod
  have hH_strict := hH_cd.hasStrictFDerivAt hH_fd hr_ne
  let Hinv := hH_cd.localInverse hH_fd hr_ne
  have hHinv_cd : ContDiffAt ℝ r Hinv (z₀, 0) := by
    have := hH_cd.to_localInverse hH_fd hr_ne
    rwa [hH0] at this
  let τ : State d → ℝ := fun z => (Hinv (z, 0)).2
  have hτ_cd : ContDiffAt ℝ r τ z₀ :=
    contDiffAt_snd.comp z₀ (hHinv_cd.comp z₀ (contDiffAt_id.prodMk contDiffAt_const))
  have hτ0 : τ z₀ = t₀ := by
    have h1 : Hinv (H p0) = p0 := hH_cd.localInverse_apply_image hH_fd hr_ne
    rw [hH0] at h1
    exact congrArg Prod.snd h1
  have hτ_zero : ∀ᶠ z in 𝓝 z₀, f₁ (ray z (τ z)) = 0 := by
    have hri : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ)), H (Hinv q) = q := by
      have := hH_strict.eventually_right_inverse
      rwa [hH0] at this
    have hz_ri : ∀ᶠ z in 𝓝 z₀, H (Hinv (z, 0)) = (z, 0) :=
      ((continuous_id.prodMk continuous_const).tendsto z₀).eventually hri
    filter_upwards [hz_ri] with z hz
    have h1 : (Hinv (z, 0)).1 = z := congrArg Prod.fst hz
    have h2 : f₁ (ray (Hinv (z, 0)).1 (Hinv (z, 0)).2) = 0 := congrArg Prod.snd hz
    rwa [h1] at h2
  let Φ : State d → State d := fun z =>
    state (ray z (τ z)) (reflect (ν₁ (ray z (τ z))) (vel z))
  have hrayτ_cd : ContDiffAt ℝ r (fun z => ray z (τ z)) z₀ :=
    contDiff_pos.contDiffAt.add (hτ_cd.smul contDiff_vel.contDiffAt)
  have hrayτ0 : ray z₀ (τ z₀) = x₁ := by simp [ray, hτ0, x₁, impact, t₀]
  have hν₁_comp : ContDiffAt ℝ m (fun z => ν₁ (ray z (τ z))) z₀ :=
    (hrayτ0 ▸ hν₁_cd).comp z₀ (hrayτ_cd.of_le (le_trans le_self_add hm))
  have hΦ_cd : ContDiffAt ℝ m Φ z₀ := by
    have href : ContDiffAt ℝ m (fun z => reflect (ν₁ (ray z (τ z))) (vel z)) z₀ :=
      contDiff_vel.contDiffAt.sub
        ((contDiffAt_const.mul (hν₁_comp.inner ℝ contDiff_vel.contDiffAt)).smul hν₁_comp)
    exact contDiffAt_state (hrayτ_cd.of_le (le_trans le_self_add hm)) href
  have hΦ0 : Φ z₀ = B Ω z₀ := by
    have hν1_x1 : ν₁ x₁ = normal Ω x₁ := (hν₁_eq.self_of_nhds hx₁_fr).symm
    simp [Φ, hrayτ0, hν1_x1, B, x₁]
  have hf₀_ev : ∀ᶠ p : State d × ℝ in 𝓝 (z₀, (0 : ℝ)),
      0 < ⟪gradient f₀ (ray p.1 p.2), vel p.1⟫ ∧ DifferentiableAt ℝ f₀ (ray p.1 p.2) ∧
      (ray p.1 p.2 ∈ Ω ↔ 0 < f₀ (ray p.1 p.2)) := by
    have hgc₀ : ContinuousAt (gradient f₀) x₀ :=
      (contDiffAt_gradient_of_contDiffOn hU₀ (hcd₀.of_le hr1) (m := 0) (by simp)).continuousAt
    have hrmap_0 : ray z₀ 0 = x₀ := by simp [ray, x₀]
    have htend : Tendsto rmap (𝓝 (z₀, (0 : ℝ))) (𝓝 x₀) := by
      have := hrmap_cd.continuous.tendsto (z₀, 0); rwa [show rmap (z₀, 0) = x₀ from hrmap_0] at this
    have hpos_ev : ∀ᶠ p : State d × ℝ in 𝓝 (z₀, (0 : ℝ)), 0 < ⟪gradient f₀ (ray p.1 p.2), vel p.1⟫ := by
      have hc : ContinuousAt (fun p : State d × ℝ => ⟪gradient f₀ (rmap p), vel p.1⟫) (z₀, 0) :=
        ((show rmap (z₀, 0) = x₀ from hrmap_0) ▸ hgc₀).comp hrmap_cd.continuous.continuousAt |>.inner
          (continuous_vel.comp continuous_fst).continuousAt
      have h0 : 0 < ⟪gradient f₀ (rmap (z₀, 0)), vel z₀⟫ := by
        change 0 < ⟪gradient f₀ (ray z₀ 0), vel z₀⟫
        rw [hrmap_0, hgrad₀]; exact hz₀.2.2
      exact hc.eventually (Ioi_mem_nhds h0)
    have hdiff_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f₀ y := by
      filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU₀)] with y hy
      exact ((hcd₀.of_le hr1).contDiffAt
        (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)).differentiableAt (by simp)
    exact hpos_ev.and (htend.eventually (hdiff_ev.and hf₀.2.2))
  have hf₁_ev : ∀ᶠ p : State d × ℝ in 𝓝 p0,
      ⟪gradient f₁ (ray p.1 p.2), vel p.1⟫ < 0 ∧ DifferentiableAt ℝ f₁ (ray p.1 p.2) ∧
      (ray p.1 p.2 ∈ Ω ↔ 0 < f₁ (ray p.1 p.2)) ∧
      (ray p.1 p.2 ∈ frontier Ω → normal Ω (ray p.1 p.2) = (‖gradient f₁ (ray p.1 p.2)‖)⁻¹ • gradient f₁ (ray p.1 p.2)) ∧
      gradient f₁ (ray p.1 p.2) ≠ 0 := by
    have hgc₁ : ContinuousAt (gradient f₁) x₁ :=
      (contDiffAt_gradient_of_contDiffOn hU₁ (hcd₁.of_le hr1) (m := 0) (by simp)).continuousAt
    have htend : Tendsto rmap (𝓝 p0) (𝓝 x₁) := by
      have := hrmap_cd.continuous.tendsto p0; rwa [show rmap p0 = x₁ from hrmap0] at this
    have hneg_ev : ∀ᶠ p : State d × ℝ in 𝓝 p0, ⟪gradient f₁ (ray p.1 p.2), vel p.1⟫ < 0 := by
      have hc : ContinuousAt (fun p : State d × ℝ => ⟪gradient f₁ (rmap p), vel p.1⟫) p0 :=
        ((show rmap p0 = x₁ from hrmap0) ▸ hgc₁).comp hrmap_cd.continuous.continuousAt |>.inner
          (continuous_vel.comp continuous_fst).continuousAt
      have h0 : ⟪gradient f₁ (rmap p0), vel z₀⟫ < 0 := by
        change ⟪gradient f₁ (ray z₀ t₀), vel z₀⟫ < 0
        rw [hrmap0, hgrad₁]; exact ht₀.2
      exact hc.eventually (Iio_mem_nhds h0)
    have hdiff_ev : ∀ᶠ y in 𝓝 x₁, DifferentiableAt ℝ f₁ y := by
      filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU₁)] with y hy
      exact ((hcd₁.of_le hr1).contDiffAt
        (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)).differentiableAt (by simp)
    have hnorm_ev := defines_normal_eq_div_norm_eventually hΩ.1 hf₁ hU₁ hcd₁ hr1
    have hcomb : ∀ᶠ y in 𝓝 x₁, DifferentiableAt ℝ f₁ y ∧ (y ∈ Ω ↔ 0 < f₁ y) ∧
        (y ∈ frontier Ω → normal Ω y = (‖gradient f₁ y‖)⁻¹ • gradient f₁ y) ∧
        gradient f₁ y ≠ 0 := by
      filter_upwards [hdiff_ev, hf₁.2.2, hnorm_ev] with y h1 h2 h3
      exact ⟨h1, h2, fun hfr => (h3.2 hfr).2, h3.1⟩
    exact hneg_ev.and (htend.eventually hcomb)
  rw [Metric.eventually_nhds_iff] at hf₀_ev hf₁_ev
  rcases hf₀_ev with ⟨δ₀, hδ₀, hf₀_ball⟩
  rcases hf₁_ev with ⟨δ₁, hδ₁, hf₁_ball⟩
  let s₀ := min (δ₀ / 2) (t₀ / 3)
  let s₁ := min (δ₁ / 2) (t₀ / 3)
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hs₁ : 0 < s₁ := lt_min (by positivity) (by positivity)
  have hmid_ev : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ Icc s₀ (t₀ - s₁), ray z t ∈ Ω := by
    have hmid_mem : ∀ t ∈ Icc s₀ (t₀ - s₁), ∀ᶠ p : State d × ℝ in 𝓝 (z₀, t), ray p.1 p.2 ∈ Ω := by
      intro t ht
      have ht_ioo : t ∈ Ioo 0 t₀ := ⟨lt_of_lt_of_le hs₀ ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
      exact (hrmap_cd.continuous.tendsto (z₀, t)).eventually (hΩ.1.mem_nhds (ht₀.1.2 t ht_ioo))
    exact (isCompact_Icc (a := s₀) (b := t₀ - s₁)).eventually_forall_of_forall_eventually
      (P := fun z t => ray z t ∈ Ω) hmid_mem
  have hτ_close : ∀ᶠ z in 𝓝 z₀, |τ z - t₀| < s₁ := by
    have hc : ContinuousAt (fun z => |τ z - t₀|) z₀ :=
      continuous_abs.continuousAt.comp (hτ_cd.continuousAt.sub continuousAt_const)
    have h0 : |τ z₀ - t₀| < s₁ := by rw [hτ0, sub_self, abs_zero]; exact hs₁
    exact hc.eventually (Iio_mem_nhds h0)
  have hf₀_pos_zero : ∀ᶠ z in 𝓝 z₀, pos z ∈ frontier Ω → f₀ (pos z) = 0 := by
    have h1 := defines_normal_eq_div_norm_eventually hΩ.1 hf₀ hU₀ hcd₀ hr1
    exact (continuous_pos.tendsto z₀).eventually (h1.mono fun y hy hfr => (hy.2 hfr).1)
  have hν₁_ev_z : ∀ᶠ z in 𝓝 z₀, ray z (τ z) ∈ frontier Ω → normal Ω (ray z (τ z)) = ν₁ (ray z (τ z)) := by
    have htend : Tendsto (fun z => ray z (τ z)) (𝓝 z₀) (𝓝 x₁) := by
      have := hrayτ_cd.continuousAt.tendsto; rwa [hrayτ0] at this
    exact htend.eventually hν₁_eq
  have hz_ball : ∀ᶠ z in 𝓝 z₀, dist z z₀ < min δ₀ δ₁ :=
    Metric.ball_mem_nhds z₀ (lt_min hδ₀ hδ₁)
  refine ⟨τ, Φ, hτ_cd, hΦ_cd, hτ0, hΦ0, ?_⟩
  filter_upwards [hz_ball, hτ_zero, hτ_close, hmid_ev, hf₀_pos_zero, hν₁_ev_z] with
    z hzdist htz htc hmid hf0z hν1z hzs
  have hzδ₀ : dist z z₀ < δ₀ := lt_of_lt_of_le hzdist (min_le_left _ _)
  have hzδ₁ : dist z z₀ < δ₁ := lt_of_lt_of_le hzdist (min_le_right _ _)
  have hτ_pos : 0 < τ z := by
    have h1 := abs_lt.mp htc
    have h2 : s₁ ≤ t₀ / 3 := min_le_right _ _
    linarith
  have hp1_of : ∀ t ∈ Icc (t₀ - s₁) (t₀ + s₁), dist (z, t) p0 < δ₁ := by
    intro t ht
    change max (dist z z₀) (dist t t₀) < δ₁
    rw [Real.dist_eq]
    have hle : |t - t₀| ≤ s₁ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs1_lt : s₁ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact max_lt hzδ₁ (lt_of_le_of_lt hle hs1_lt)
  have hseg0 : ∀ t ∈ Ioc 0 s₀, ray z t ∈ Ω := by
    have hmono : StrictMonoOn (fun t : ℝ => f₀ (ray z t)) (Icc 0 s₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 s₀)
      · intro t ht
        have hp : dist (z, t) (z₀, (0 : ℝ)) < δ₀ := by
          rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact max_lt hzδ₀ (lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
        have hline : HasDerivAt (fun s : ℝ => ray z s) (vel z) t := by
          have h1 := (hasDerivAt_id t).smul_const (vel z)
          rw [one_smul] at h1; exact h1.const_add (pos z)
        exact ((hf₀_ball hp).2.1.hasFDerivAt.comp_hasDerivAt t hline).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hp : dist (z, t) (z₀, (0 : ℝ)) < δ₀ := by
          rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
          exact max_lt hzδ₀ (lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (by linarith)))
        have hline : HasDerivAt (fun s : ℝ => ray z s) (vel z) t := by
          have h1 := (hasDerivAt_id t).smul_const (vel z)
          rw [one_smul] at h1; exact h1.const_add (pos z)
        have hd_eq : HasDerivAt (fun s : ℝ => f₀ (ray z s)) ⟪gradient f₀ (ray z t), vel z⟫ t := by
          have h2 := (hf₀_ball hp).2.1.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
          simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply] at h2
          exact h2
        rw [hd_eq.deriv]
        exact (hf₀_ball hp).1
    intro t ht
    have hp : dist (z, t) (z₀, (0 : ℝ)) < δ₀ := by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      exact max_lt hzδ₀ (lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    rw [(hf₀_ball hp).2.2]
    have h0 : f₀ (ray z 0) = 0 := by simp [ray, hf0z hzs.1]
    rw [← h0]
    exact hmono (left_mem_Icc.mpr hs₀.le) ⟨ht.1.le, ht.2⟩ ht.1
  have hanti : StrictAntiOn (fun t : ℝ => f₁ (ray z t)) (Icc (t₀ - s₁) (t₀ + s₁)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (t₀ - s₁) (t₀ + s₁))
    · intro t ht
      have hp := hp1_of t ht
      have hline : HasDerivAt (fun s : ℝ => ray z s) (vel z) t := by
        have h1 := (hasDerivAt_id t).smul_const (vel z)
        rw [one_smul] at h1; exact h1.const_add (pos z)
      exact ((hf₁_ball hp).2.1.hasFDerivAt.comp_hasDerivAt t hline).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hp := hp1_of t ⟨ht.1.le, ht.2.le⟩
      have hline : HasDerivAt (fun s : ℝ => ray z s) (vel z) t := by
        have h1 := (hasDerivAt_id t).smul_const (vel z)
        rw [one_smul] at h1; exact h1.const_add (pos z)
      have hd_eq : HasDerivAt (fun s : ℝ => f₁ (ray z s)) ⟪gradient f₁ (ray z t), vel z⟫ t := by
        have h2 := (hf₁_ball hp).2.1.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
        simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply] at h2
        exact h2
      rw [hd_eq.deriv]
      exact (hf₁_ball hp).1
  have hτ_mem : τ z ∈ Ioo (t₀ - s₁) (t₀ + s₁) := by
    have := abs_lt.mp htc; exact ⟨by linarith, by linarith⟩
  have hseg1 : ∀ t ∈ Ico (t₀ - s₁) (τ z), ray z t ∈ Ω := by
    intro t ht
    have ht_icc : t ∈ Icc (t₀ - s₁) (t₀ + s₁) := ⟨ht.1, le_trans ht.2.le hτ_mem.2.le⟩
    have hp := hp1_of t ht_icc
    rw [(hf₁_ball hp).2.2.1, ← htz]
    exact hanti ht_icc ⟨hτ_mem.1.le, hτ_mem.2.le⟩ ht.2
  have hall_open : ∀ t ∈ Ioo 0 (τ z), ray z t ∈ Ω := by
    intro t ht
    by_cases h1 : t ≤ s₀
    · exact hseg0 t ⟨ht.1, h1⟩
    · by_cases h2 : t ≤ t₀ - s₁
      · exact hmid t ⟨le_of_not_ge h1, h2⟩
      · exact hseg1 t ⟨le_of_not_ge h2, ht.2⟩
  have hτ_fr : ray z (τ z) ∈ frontier Ω := by
    have hp := hp1_of (τ z) ⟨hτ_mem.1.le, hτ_mem.2.le⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closure_iff_nhds]
      intro V hV
      have hcont : ContinuousAt (fun t : ℝ => ray z t) (τ z) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hev' : ∀ᶠ t in 𝓝 (τ z), ray z t ∈ V ∧ 0 < t :=
        (hcont.eventually hV).and (Ioi_mem_nhds hτ_pos)
      rw [Metric.eventually_nhds_iff] at hev'
      rcases hev' with ⟨r₀, hr₀, hr₀_ball⟩
      let t₁ := τ z - min (r₀ / 2) (τ z / 2)
      have ht₁_dist : dist t₁ (τ z) < r₀ := by
        rw [Real.dist_eq, show t₁ - τ z = -(min (r₀ / 2) (τ z / 2)) by dsimp [t₁]; ring,
          abs_neg, abs_of_pos (lt_min (by positivity) (by positivity))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have ht₁_lt : t₁ < τ z := by
        have : 0 < min (r₀ / 2) (τ z / 2) := lt_min (by positivity) (by positivity)
        dsimp [t₁]; linarith
      have ⟨hV1, hpos1⟩ := hr₀_ball ht₁_dist
      exact ⟨ray z t₁, hV1, hall_open t₁ ⟨hpos1, ht₁_lt⟩⟩
    · rw [hΩ.1.interior_eq]
      intro hmem
      have hpos := (hf₁_ball hp).2.2.1.mp hmem
      linarith [htz]
  have hfl_eq : flight Ω z = τ z := by
    apply le_antisymm
    · exact csInf_le (⟨0, fun t ht => ht.1.le⟩ : BddBelow (hitTimes Ω z)) (⟨hτ_pos, hτ_fr⟩ : τ z ∈ hitTimes Ω z)
    · apply le_csInf (⟨τ z, hτ_pos, hτ_fr⟩ : (hitTimes Ω z).Nonempty)
      intro t ht
      by_contra hlt
      push Not at hlt
      have hΩt : ray z t ∈ Ω := hall_open t ⟨ht.1, hlt⟩
      exact ht.2.2 (hΩ.1.interior_eq.symm ▸ hΩt)
  have htr : Transverse Ω z := by
    refine ⟨⟨by rw [hfl_eq]; exact ⟨hτ_pos, hτ_fr⟩, by rwa [hfl_eq]⟩, ?_⟩
    have himp : impact Ω z = ray z (τ z) := by simp [impact, hfl_eq]
    rw [himp]
    have hp := hp1_of (τ z) ⟨hτ_mem.1.le, hτ_mem.2.le⟩
    have hnorm := (hf₁_ball hp).2.2.2.1 hτ_fr
    have hgnz := (hf₁_ball hp).2.2.2.2
    rw [hnorm, inner_smul_left, RCLike.conj_to_real]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hgnz)) (hf₁_ball hp).1
  have hB_eq : B Ω z = Φ z := by
    have himp : impact Ω z = ray z (τ z) := by simp [impact, hfl_eq]
    simp only [B, Φ, himp, hν1z hτ_fr]
  exact ⟨htr, hfl_eq, hB_eq, B_mem_sectionSpace hΩ hr1 hzs htr⟩

theorem B_iterate_contDiffAt_extension {m r : ℕ∞ω} {Ω : Set (E d)} {q : ℕ} {z₀ : State d}
    (hΩ : Domain r Ω) (hm : m + 1 ≤ r) (hreg : Regular Ω q z₀) :
    ∃ Φ : State d → State d, ContDiffAt ℝ m Φ z₀ ∧ Φ z₀ = (B Ω)^[q] z₀ ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ sectionSpace Ω →
        Regular Ω q z ∧ (B Ω)^[q] z = Φ z ∧ (B Ω)^[q] z ∈ sectionSpace Ω := by
  have hr1 : 1 ≤ r := le_trans (by simp) hm
  induction q generalizing z₀ with
  | zero =>
    refine ⟨id, contDiffAt_id, rfl, Eventually.of_forall fun z hzs => ?_⟩
    exact ⟨⟨hzs, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, rfl, hzs⟩
  | succ k ih =>
    have htr0 : Transverse Ω z₀ := by
      simpa using hreg.2 0 (Nat.zero_lt_succ k)
    rcases B_contDiffAt_extension hΩ hm hreg.1 htr0 with
      ⟨_, Φ₁, _, hΦ₁_cd, _, hΦ₁0, hΦ₁_ev⟩
    have hreg1 : Regular Ω k (B Ω z₀) := by
      refine ⟨B_mem_sectionSpace hΩ hr1 hreg.1 htr0, fun i hi => ?_⟩
      have := hreg.2 (i + 1) (Nat.succ_lt_succ hi)
      rwa [Function.iterate_succ_apply] at this
    rcases ih hreg1 with ⟨Φk, hΦk_cd, hΦk0, hΦk_ev⟩
    refine ⟨Φk ∘ Φ₁, (hΦ₁0.symm ▸ hΦk_cd).comp z₀ hΦ₁_cd, ?_, ?_⟩
    · simp [Function.comp_apply, hΦ₁0, hΦk0, Function.iterate_succ_apply]
    · have hpull : ∀ᶠ z in 𝓝 z₀, Φ₁ z ∈ sectionSpace Ω →
          Regular Ω k (Φ₁ z) ∧ (B Ω)^[k] (Φ₁ z) = Φk (Φ₁ z) ∧ (B Ω)^[k] (Φ₁ z) ∈ sectionSpace Ω := by
        have htend : Tendsto Φ₁ (𝓝 z₀) (𝓝 (B Ω z₀)) := by
          have := hΦ₁_cd.continuousAt.tendsto; rwa [hΦ₁0] at this
        exact htend.eventually hΦk_ev
      filter_upwards [hΦ₁_ev, hpull] with z h1 h2 hzs
      rcases h1 hzs with ⟨htr, _, hBeq, hBs⟩
      rw [← hBeq] at h2
      rcases h2 hBs with ⟨hregk, hkeq, hks⟩
      refine ⟨⟨hzs, fun i hi => ?_⟩, ?_, ?_⟩
      · cases i with
        | zero => simpa using htr
        | succ j =>
          rw [Function.iterate_succ_apply]
          exact hregk.2 j (Nat.lt_of_succ_lt_succ hi)
      · rw [Function.iterate_succ_apply, hkeq, hBeq]; rfl
      · rwa [Function.iterate_succ_apply]

end Ivrii.AppendixA
