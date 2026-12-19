module

public import TwoTermWeylLawLean.BranchContinuation
public import TwoTermWeylLawLean.SublevelSlicing
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal Classical

namespace Weyl
namespace Analytic

open Tubes

/-! ## Section 15.1: Convex analytic chords and comparable incidences -/

private lemma domain_compact_frontier {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    IsCompact (frontier Ω) :=
  hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ n : ℕ, ContDiffAt ℝ ∞ (iteratedDeriv n f) x := by
  intro n
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

private lemma iteratedDeriv_add (n m : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv (n + m) f = iteratedDeriv n (iteratedDeriv m f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,iteratedDeriv_succ,iteratedDeriv_succ,ih]

private lemma frontier_nonempty_of_domain {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    (frontier Ω).Nonempty := by
  obtain ⟨x,hx⟩ := hΩ.2.1
  obtain ⟨p,hp⟩ := Collar.exterior_nonempty hΩ
  let γ : ℝ → V d := fun t => x + t • (p - x)
  have h0 : 0 < sd Ω (γ 0) := by simpa [γ] using (sd_positive hΩ.2.2.1 ⟨p,hp⟩).mpr hx
  have h1 : sd Ω (γ 1) ≤ 0 := by
    simp only [γ,one_smul,add_sub_cancel]; unfold sd
    rw [infDist_zero_of_mem hp,zero_sub]; exact neg_nonpos.mpr infDist_nonneg
  have hcont : Continuous (fun t : ℝ => sd Ω (γ t)) :=
    (Collar.sd_cont Ω).comp (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨t,_,ht0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn ⟨h1,h0.le⟩
  exact ⟨γ t,(sd_eq_zero_iff hΩ).mp ht0⟩

/-- Supporting hyperplane inequality on `closure Ω` for a smooth convex domain. -/
theorem convex_support_le {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {y x : V d} (hy : y ∈ frontier Ω) (hx : x ∈ closure Ω) :
    ⟪x - y, normal Ω y⟫ ≤ 0 := by
  have hcl : Convex ℝ (closure Ω) := hconv.closure
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ closure Ω := fun t ht => by
    have heq : y + t • (x - y) = (1 - t) • y + t • x := by module
    rw [heq]
    exact hcl hy.1 hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hsd_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ sd Ω (y + t • (x - y)) := fun t ht => by
    unfold sd
    have h0 : infDist (y + t • (x - y)) Ω = 0 :=
      (Metric.mem_closure_iff_infDist_zero hΩ.2.1).mp (hmem t ht)
    rw [h0,sub_zero]; exact infDist_nonneg
  have hγd : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (x - y)
    rw [one_smul] at h1; exact h1.const_add y
  have hfd : HasDerivAt (fun t : ℝ => sd Ω (y + t • (x - y))) (⟪x - y, gradient (sd Ω) y⟫) 0 := by
    have hs := (hΩ.2.2.2.2 y hy).differentiableAt (by simp)
    have h1 := (show HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) y) (y + (0 : ℝ) • (x - y)) by
      simpa using hs.hasFDerivAt).comp_hasDerivAt 0 hγd
    rwa [real_inner_comm,inner_gradient_left]
  have hge0 : 0 ≤ ⟪x - y, gradient (sd Ω) y⟫ := by
    by_contra hlt
    push Not at hlt
    have htend : Tendsto (fun t : ℝ => t⁻¹ * (sd Ω (y + t • (x - y)) - sd Ω y))
        (𝓝[>] 0) (𝓝 ⟪x - y, gradient (sd Ω) y⟫) := by
      have h1 : Tendsto (slope (fun t : ℝ => sd Ω (y + t • (x - y))) 0) (𝓝[>] 0)
          (𝓝 ⟪x - y, gradient (sd Ω) y⟫) :=
        (hasDerivAt_iff_tendsto_slope.mp hfd).mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
      exact h1.congr fun t => by simp [slope_def_field,div_eq_inv_mul]
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (sd Ω (y + t • (x - y)) - sd Ω y) < 0 :=
      htend.eventually (gt_mem_nhds hlt)
    have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t,htI,htneg⟩ := (hI.and hev).exists
    have hnn := hsd_nn t ⟨htI.1.le,htI.2.le⟩
    rw [sd_boundary hy,sub_zero] at htneg
    have : 0 ≤ t⁻¹ * sd Ω (y + t • (x - y)) := mul_nonneg (inv_nonneg.mpr htI.1.le) hnn
    linarith
  rw [normal,inner_neg_right]; linarith

/-- Strict supporting hyperplane inequality on the open interior `Ω`. -/
theorem convex_support_lt {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {y x : V d} (hy : y ∈ frontier Ω) (hx : x ∈ Ω) :
    ⟪x - y, normal Ω y⟫ < 0 := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hΩ.2.2.1 x hx
  have hmem : x + (r / 2) • normal Ω y ∈ Ω := by
    apply hball
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by linarith),normal_norm hΩ hy,mul_one]
    linarith
  have hle := convex_support_le hΩ hconv hy (subset_closure hmem)
  have hsp : ⟪x + (r / 2) • normal Ω y - y, normal Ω y⟫ = ⟪x - y, normal Ω y⟫ + r / 2 := by
    rw [show x + (r / 2) • normal Ω y - y = (x - y) + (r / 2) • normal Ω y by module,
      inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,normal_norm hΩ hy,
      one_pow,mul_one]
  linarith

/-- For a bounded convex domain, `x ↦ infDist x Ω` is convex on `V d`. -/
theorem convex_infDist {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω) :
    ConvexOn ℝ univ (fun x : V d => infDist x Ω) := by
  refine ⟨convex_univ,fun x₁ _ x₂ _ a b ha hb hab => ?_⟩
  have hkc : IsCompact (closure Ω) := hΩ.2.2.2.1.isCompact_closure
  have hne : (closure Ω).Nonempty := hΩ.2.1.closure
  obtain ⟨p₁,hp₁,hd₁⟩ := hkc.exists_infDist_eq_dist hne x₁
  obtain ⟨p₂,hp₂,hd₂⟩ := hkc.exists_infDist_eq_dist hne x₂
  have hp : a • p₁ + b • p₂ ∈ closure Ω := hconv.closure hp₁ hp₂ ha hb hab
  have hle : infDist (a • x₁ + b • x₂) Ω ≤ dist (a • x₁ + b • x₂) (a • p₁ + b • p₂) := by
    rw [← infDist_closure]; exact infDist_le_dist_of_mem hp
  have h1 : infDist x₁ Ω = dist x₁ p₁ := by rw [← infDist_closure]; exact hd₁
  have h2 : infDist x₂ Ω = dist x₂ p₂ := by rw [← infDist_closure]; exact hd₂
  dsimp only
  rw [h1,h2]
  refine hle.trans ?_
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  have hsub : (a • x₁ + b • x₂) - (a • p₁ + b • p₂) = a • (x₁ - p₁) + b • (x₂ - p₂) := by module
  rw [hsub]
  calc ‖a • (x₁ - p₁) + b • (x₂ - p₂)‖
      ≤ ‖a • (x₁ - p₁)‖ + ‖b • (x₂ - p₂)‖ := norm_add_le _ _
    _ = a * ‖x₁ - p₁‖ + b * ‖x₂ - p₂‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    _ = a • ‖x₁ - p₁‖ + b • ‖x₂ - p₂‖ := by simp [smul_eq_mul]

/-- Along any tangent line `y + t • v`, the height `-sd Ω (y + t • v)` equals `infDist` and is convex. -/
theorem tangent_height_convex {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {y v : V d} (hy : y ∈ frontier Ω) (hv : ⟪v, normal Ω y⟫ = 0) :
    (∀ t : ℝ, y + t • v ∉ Ω) ∧
    (∀ t : ℝ, -sd Ω (y + t • v) = infDist (y + t • v) Ω) ∧
    ConvexOn ℝ univ (fun t : ℝ => -sd Ω (y + t • v)) := by
  have hout : ∀ t : ℝ, y + t • v ∉ Ω := fun t ht => by
    have hlt := convex_support_lt hΩ hconv hy ht
    rw [add_sub_cancel_left,real_inner_smul_left,hv,mul_zero] at hlt
    exact lt_irrefl 0 hlt
  have heq : ∀ t : ℝ, -sd Ω (y + t • v) = infDist (y + t • v) Ω := fun t => by
    unfold sd
    rw [infDist_zero_of_mem (hout t),zero_sub,neg_neg]
  refine ⟨hout,heq,?_⟩
  have hfun : (fun t : ℝ => -sd Ω (y + t • v)) = fun t : ℝ => infDist (y + t • v) Ω := funext heq
  rw [hfun]
  have hc := convex_infDist hΩ hconv
  refine ⟨convex_univ,fun t₁ _ t₂ _ a b ha hb hab => ?_⟩
  have hcomb : y + (a • t₁ + b • t₂) • v = a • (y + t₁ • v) + b • (y + t₂ • v) := by
    simp only [smul_eq_mul]
    calc y + (a * t₁ + b * t₂) • v = (a + b) • y + (a * t₁ + b * t₂) • v := by rw [hab,one_smul]
      _ = a • (y + t₁ • v) + b • (y + t₂ • v) := by module
  dsimp only
  rw [hcomb]
  exact hc.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Existence and uniqueness of the exit chord length for every inward state `(y, u)`. -/
theorem convex_chord_exists_unique {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {y u : V d} (hy : y ∈ frontier Ω) (hu : ‖u‖ = 1) (hin : ⟪u, normal Ω y⟫ < 0) :
    ∃! ℓ : ℝ, 0 < ℓ ∧ y + ℓ • u ∈ frontier Ω ∧
      (∀ t ∈ Ioo (0 : ℝ) ℓ, y + t • u ∈ Ω) ∧
      (∀ t > ℓ, y + t • u ∉ closure Ω) ∧
      0 < ⟪u, normal Ω (y + ℓ • u)⟫ := by
  -- First, for small `t > 0`, `y + t • u ∈ Ω`
  have hγd : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const u
    rw [one_smul] at h1; exact h1.const_add y
  have hfd : HasDerivAt (fun t : ℝ => sd Ω (y + t • u)) (-⟪u, normal Ω y⟫) 0 := by
    have hs := (hΩ.2.2.2.2 y hy).differentiableAt (by simp)
    have h1 := (show HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) y) (y + (0 : ℝ) • u) by
      simpa using hs.hasFDerivAt).comp_hasDerivAt 0 hγd
    rwa [normal,inner_neg_right,neg_neg,real_inner_comm,inner_gradient_left]
  have hpos_near : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, y + t • u ∈ Ω := by
    have htend : Tendsto (fun t : ℝ => t⁻¹ * (sd Ω (y + t • u) - sd Ω y))
        (𝓝[>] 0) (𝓝 (-⟪u, normal Ω y⟫)) := by
      have h1 : Tendsto (slope (fun t : ℝ => sd Ω (y + t • u)) 0) (𝓝[>] 0)
          (𝓝 (-⟪u, normal Ω y⟫)) :=
        (hasDerivAt_iff_tendsto_slope.mp hfd).mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
      exact h1.congr fun t => by simp [slope_def_field,div_eq_inv_mul]
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * (sd Ω (y + t • u) - sd Ω y) :=
      htend.eventually (lt_mem_nhds (by linarith))
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    refine ⟨δ,hδ,fun t ht => ?_⟩
    have h1 := hball (by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2) ht.1
    rw [sd_boundary hy,sub_zero] at h1
    have hsd_pos : 0 < sd Ω (y + t • u) := by
      have := mul_pos ht.1 h1
      rwa [mul_inv_cancel_left₀ ht.1.ne'] at this
    exact (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mp hsd_pos
  obtain ⟨δ,hδ,hδ_in⟩ := hpos_near
  let S : Set ℝ := {t : ℝ | 0 < t ∧ y + t • u ∈ Ω}
  have hSne : S.Nonempty := ⟨δ / 2,by linarith,hδ_in (δ / 2) ⟨by linarith,by linarith⟩⟩
  have hSbdd : BddAbove S := by
    obtain ⟨R,hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
    refine ⟨R + ‖y‖,fun t ⟨ht,hmem⟩ => ?_⟩
    have h1 : ‖y + t • u‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hmem
    have h2 : t = ‖t • u‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,hu,mul_one]
    have h3 : ‖t • u‖ ≤ ‖y + t • u‖ + ‖y‖ := by
      simpa using norm_sub_le (y + t • u) y
    linarith
  let ℓ : ℝ := sSup S
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by linarith : (0 : ℝ) < δ / 2)
    (le_csSup hSbdd ⟨by linarith,hδ_in (δ / 2) ⟨by linarith,by linarith⟩⟩)
  have hopen_in : ∀ t ∈ Ioo (0 : ℝ) ℓ, y + t • u ∈ Ω := by
    intro t ht
    obtain ⟨t₂,ht₂S,htt₂⟩ := exists_lt_of_lt_csSup hSne ht.2
    let t₁ : ℝ := min (t / 2) (δ / 2)
    have ht₁_pos : 0 < t₁ := lt_min (by linarith [ht.1]) (by linarith)
    have ht₁_lt : t₁ < t := lt_of_le_of_lt (min_le_left _ _) (by linarith [ht.1])
    have ht₁_in : y + t₁ • u ∈ Ω := hδ_in t₁ ⟨ht₁_pos,lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    have hlen : 0 < t₂ - t₁ := by linarith
    let a : ℝ := (t₂ - t) / (t₂ - t₁)
    let b : ℝ := (t - t₁) / (t₂ - t₁)
    have hcomb : y + t • u = a • (y + t₁ • u) + b • (y + t₂ • u) := by
      have hab : a + b = 1 := by dsimp only [a,b]; field_simp [hlen.ne']; ring
      have hat : a * t₁ + b * t₂ = t := by dsimp only [a,b]; field_simp [hlen.ne']; ring
      calc y + t • u = (a + b) • y + (a * t₁ + b * t₂) • u := by rw [hab,one_smul,hat]
        _ = a • (y + t₁ • u) + b • (y + t₂ • u) := by module
    rw [hcomb]
    exact hconv ht₁_in ht₂S.2 (div_nonneg (by linarith) hlen.le) (div_nonneg (by linarith) hlen.le)
      (by dsimp only [a,b]; field_simp [hlen.ne']; ring)
  have hℓ_cl : y + ℓ • u ∈ closure Ω := by
    have htend : Tendsto (fun n : ℕ => y + (ℓ * (n + 1 : ℝ) / (n + 2 : ℝ)) • u) atTop (𝓝 (y + ℓ • u)) := by
      have hs : Tendsto (fun n : ℕ => ℓ * (n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 ℓ) := by
        have heq : (fun n : ℕ => ℓ * (n + 1 : ℝ) / (n + 2 : ℝ)) = fun n : ℕ => ℓ - ℓ / (n + 2 : ℝ) :=
          funext fun n => by field_simp [show (n + 2 : ℝ) ≠ 0 by positivity]; ring
        rw [heq]
        have h0 : Tendsto (fun n : ℕ => ℓ / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      exact tendsto_const_nhds.add (hs.smul_const u)
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun n => hopen_in _ ?_)
    have h2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    exact ⟨by positivity,(div_lt_iff₀ h2).mpr (by nlinarith)⟩
  have hℓ_notO : y + ℓ • u ∉ Ω := by
    intro hmem
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hΩ.2.2.1 _ hmem
    have hmem' : y + (ℓ + r / 2) • u ∈ Ω := by
      apply hball
      rw [mem_ball,dist_eq_norm,show y + (ℓ + r / 2) • u - (y + ℓ • u) = (r / 2) • u by module,
        norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),hu,mul_one]
      linarith
    have hle : ℓ + r / 2 ≤ ℓ := le_csSup hSbdd ⟨by linarith,hmem'⟩
    linarith
  have hℓ_fr : y + ℓ • u ∈ frontier Ω := ⟨hℓ_cl,by rwa [hΩ.2.2.1.interior_eq]⟩
  have htr_out : 0 < ⟪u, normal Ω (y + ℓ • u)⟫ := by
    have hmid : y + (ℓ / 2) • u ∈ Ω := hopen_in (ℓ / 2) ⟨by linarith,by linarith⟩
    have hlt := convex_support_lt hΩ hconv hℓ_fr hmid
    have hsub : (y + (ℓ / 2) • u) - (y + ℓ • u) = (-(ℓ / 2)) • u := by module
    rw [hsub,real_inner_smul_left] at hlt
    nlinarith
  have hout_after : ∀ t > ℓ, y + t • u ∉ closure Ω := by
    intro t ht hcl
    have hle := convex_support_le hΩ hconv hℓ_fr hcl
    have hsub : (y + t • u) - (y + ℓ • u) = (t - ℓ) • u := by module
    rw [hsub,real_inner_smul_left] at hle
    have : 0 < (t - ℓ) * ⟪u, normal Ω (y + ℓ • u)⟫ := mul_pos (sub_pos.mpr ht) htr_out
    linarith
  refine ⟨ℓ,⟨hℓ_pos,hℓ_fr,hopen_in,hout_after,htr_out⟩,fun ℓ' hℓ' => ?_⟩
  rcases lt_trichotomy ℓ' ℓ with hlt | rfl | hgt
  · exact (hℓ'.2.1.2 (by rw [hΩ.2.2.1.interior_eq]; exact hopen_in ℓ' ⟨hℓ'.1,hlt⟩)).elim
  · rfl
  · exact (hout_after ℓ' hgt hℓ'.2.1.1).elim

/-- The chord length `ℓ(y, u)` from a boundary point `y` in an inward unit direction `u`. -/
def chordLen {d : ℕ} (Ω : Set (V d)) (y u : V d) : ℝ :=
  if h : ∃ ℓ : ℝ, 0 < ℓ ∧ y + ℓ • u ∈ frontier Ω ∧
      (∀ t ∈ Ioo (0 : ℝ) ℓ, y + t • u ∈ Ω) ∧
      (∀ t > ℓ, y + t • u ∉ closure Ω) ∧
      0 < ⟪u, normal Ω (y + ℓ • u)⟫
  then h.choose else 0

theorem chordLen_spec {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {y u : V d} (hy : y ∈ frontier Ω) (hu : ‖u‖ = 1) (hin : ⟪u, normal Ω y⟫ < 0) :
    let ℓ := chordLen Ω y u
    0 < ℓ ∧ y + ℓ • u ∈ frontier Ω ∧
      (∀ t ∈ Ioo (0 : ℝ) ℓ, y + t • u ∈ Ω) ∧
      (∀ t > ℓ, y + t • u ∉ closure Ω) ∧
      0 < ⟪u, normal Ω (y + ℓ • u)⟫ := by
  have hex := (convex_chord_exists_unique hΩ hconv hy hu hin).exists
  dsimp only [chordLen]
  split_ifs with h
  · exact h.choose_spec
  · exact (h hex).elim

theorem chordLen_eq_of_hit {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {y u : V d} (hy : y ∈ frontier Ω) (hu : ‖u‖ = 1) (hin : ⟪u, normal Ω y⟫ < 0)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hfr : y + ℓ • u ∈ frontier Ω) :
    chordLen Ω y u = ℓ := by
  have hsp := chordLen_spec hΩ hconv hy hu hin
  rcases lt_trichotomy ℓ (chordLen Ω y u) with hlt | rfl | hgt
  · exact (hfr.2 (by rw [hΩ.2.2.1.interior_eq]; exact hsp.2.2.1 ℓ ⟨hℓ,hlt⟩)).elim
  · rfl
  · exact (hsp.2.2.2.1 ℓ hgt hfr.1).elim

/-- The billiard map `B(y, u) = (y', reflect (normal Ω y') u)` on inward boundary states. -/
def billiardNext {d : ℕ} (Ω : Set (V d)) (w : V d × V d) : V d × V d :=
  let y' := w.1 + chordLen Ω w.1 w.2 • w.2
  (y', reflect (normal Ω y') w.2)

theorem regular_chordLen {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {z : State d} {o : Orbit d} (ho : Regular Ω z o) (i : ℤ) :
    chordLen Ω (o.y i) (o.u i) = o.t (i + 1) - o.t i ∧
    billiardNext Ω (o.y i, o.u i) = (o.y (i + 1), o.u (i + 1)) := by
  have hy : o.y i ∈ frontier Ω := ho.hit i
  have hu : ‖o.u i‖ = 1 := ho.speed i
  have hin : ⟪o.u i, normal Ω (o.y i)⟫ < 0 := by
    have hpos : 0 < Charge.alpha Ω o i := ho.incidence i
    rw [real_inner_comm,Charge.reflected_cosine ho i]
    linarith
  have hpos : 0 < o.t (i + 1) - o.t i := sub_pos.mpr (ho.mono (by omega))
  have hhit : o.y i + (o.t (i + 1) - o.t i) • o.u i = o.y (i + 1) := ho.endpt i
  have hcl : chordLen Ω (o.y i) (o.u i) = o.t (i + 1) - o.t i :=
    chordLen_eq_of_hit hΩ hconv hy hu hin hpos (hhit.symm ▸ ho.hit (i + 1))
  refine ⟨hcl,?_⟩
  dsimp only [billiardNext]
  rw [hcl,hhit]
  have hturn := ho.turn (i + 1)
  rw [add_sub_cancel_right] at hturn
  exact Prod.ext rfl hturn.symm

/-! ## Analytic no-segment lemma and uniform contact order `k₀` -/

/-- No tangent line to a bounded real-analytic convex domain has infinite contact order or meets `closure Ω` elsewhere. -/
theorem analytic_no_tangent_segment {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    {y v : V d} (hy : y ∈ frontier Ω) (hv1 : ‖v‖ = 1) (hvt : ⟪v, normal Ω y⟫ = 0) :
    (∃ k : ℕ, 2 ≤ k ∧ iteratedDeriv k (fun t : ℝ => -sd Ω (y + t • v)) 0 ≠ 0) ∧
    (∀ t : ℝ, 0 < t → y + t • v ∉ closure Ω) := by
  let h : ℝ → ℝ := fun t => -sd Ω (y + t • v)
  have h_an : ∀ t : ℝ, y + t • v ∈ frontier Ω → AnalyticAt ℝ h t := fun t ht => by
    have hline : AnalyticAt ℝ (fun s : ℝ => y + s • v) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact ((hana (y + t • v) ht).comp_of_eq hline rfl).neg
  have h_no_inf : ¬ (∀ᶠ t in 𝓝 (0 : ℝ), h t = 0) := by
    intro hev
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hev
    let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Icc 0 s, y + t • v ∈ frontier Ω}
    have hδ_mem : δ / 2 ∈ S := by
      refine ⟨by linarith,fun t ht => (sd_eq_zero_iff hΩ).mp ?_⟩
      have h0 : h t = 0 := hball (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; linarith [ht.2])
      dsimp only [h] at h0; linarith
    have hSbdd : BddAbove S := by
      obtain ⟨R,hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
      refine ⟨R + ‖y‖,fun s ⟨hs,hfr⟩ => ?_⟩
      have hcl : closure Ω ⊆ closedBall (0 : V d) R := closure_minimal hR isClosed_closedBall
      have h1 : ‖y + s • v‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hcl (hfr s ⟨hs,le_rfl⟩).1
      have h2 : s = ‖s • v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,hv1,mul_one]
      have h3 : ‖s • v‖ ≤ ‖y + s • v‖ + ‖y‖ := by
        simpa using norm_sub_le (y + s • v) y
      linarith
    let T : ℝ := sSup S
    have hT_pos : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < δ / 2) (le_csSup hSbdd hδ_mem)
    have hT_mem : ∀ t ∈ Icc (0 : ℝ) T, y + t • v ∈ frontier Ω := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hseq : Tendsto (fun n : ℕ => y + (T * (n + 1 : ℝ) / (n + 2 : ℝ)) • v) atTop (𝓝 (y + T • v)) := by
          have hs : Tendsto (fun n : ℕ => T * (n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 T) := by
            have heq : (fun n : ℕ => T * (n + 1 : ℝ) / (n + 2 : ℝ)) = fun n : ℕ => T - T / (n + 2 : ℝ) :=
              funext fun n => by field_simp [show (n + 2 : ℝ) ≠ 0 by positivity]; ring
            rw [heq]
            have h0 : Tendsto (fun n : ℕ => T / (n + 2 : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub h0
          exact tendsto_const_nhds.add (hs.smul_const v)
        refine isClosed_frontier.mem_of_tendsto hseq (Eventually.of_forall fun n => ?_)
        have hlt_n : T * (n + 1 : ℝ) / (n + 2 : ℝ) < T := by
          have h2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
          exact (div_lt_iff₀ h2).mpr (by nlinarith)
        obtain ⟨s,hsS,hns⟩ := exists_lt_of_lt_csSup ⟨δ / 2,hδ_mem⟩ hlt_n
        exact hsS.2 _ ⟨by positivity,hns.le⟩
      · obtain ⟨s,hsS,hts⟩ := exists_lt_of_lt_csSup ⟨δ / 2,hδ_mem⟩ hlt
        exact hsS.2 t ⟨ht.1,hts.le⟩
    have hT_fr : y + T • v ∈ frontier Ω := hT_mem T ⟨hT_pos.le,le_rfl⟩
    have h_evT : ∀ᶠ t in 𝓝 T, h t = 0 := by
      rcases (h_an T hT_fr).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exact h0
      · exfalso
        have hleft : ∀ᶠ t in 𝓝[≠] T, t ∈ Ioo 0 T → h t = 0 := Eventually.of_forall fun t ht => by
          dsimp only [h]; rw [sd_boundary (hT_mem t ⟨ht.1.le,ht.2.le⟩),neg_zero]
        have hI : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT_pos
        have hne' : ∀ᶠ t in 𝓝[<] T, h t ≠ 0 :=
          Filter.Eventually.filter_mono (nhdsWithin_mono T fun _ hx => ne_of_lt hx) hne
        obtain ⟨t,htI,htne⟩ := (hI.and hne').exists
        have ht0 : h t = 0 := by dsimp only [h]; rw [sd_boundary (hT_mem t ⟨htI.1.le,htI.2.le⟩),neg_zero]
        exact htne ht0
    obtain ⟨ε,hε,hballT⟩ := Metric.eventually_nhds_iff.mp h_evT
    have hT_ext : T + ε / 2 ∈ S := by
      refine ⟨by linarith,fun t ht => ?_⟩
      by_cases hle : t ≤ T
      · exact hT_mem t ⟨ht.1,hle⟩
      · refine (sd_eq_zero_iff hΩ).mp ?_
        have h0 : h t = 0 := hballT (by rw [Real.dist_eq,abs_of_pos (by linarith)]; linarith [ht.2])
        dsimp only [h] at h0; linarith
    have hle : T + ε / 2 ≤ T := le_csSup hSbdd hT_ext
    linarith
  have h_deriv_ne : ∃ k : ℕ, 2 ≤ k ∧ iteratedDeriv k h 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : h 0 = 0 := by dsimp only [h]; simp [sd_boundary hy]
    have h1 : deriv h 0 = 0 := by
      have hγd : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
        have ha := (hasDerivAt_id (0 : ℝ)).smul_const v
        rw [one_smul] at ha; exact ha.const_add y
      have hsd := (hΩ.2.2.2.2 y hy).differentiableAt (by simp)
      have hfd : HasDerivAt h ⟪v, normal Ω y⟫ 0 := by
        have h2 := ((show HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) y) (y + (0 : ℝ) • v) by
          simpa using hsd.hasFDerivAt).comp_hasDerivAt 0 hγd).neg
        rwa [← inner_gradient_left,real_inner_comm,← inner_neg_right] at h2
      rw [hfd.deriv,hvt]
    have hall' : ∀ k : ℕ, iteratedDeriv k h 0 = 0 := fun k => by
      match k with
      | 0 => simpa using h0
      | 1 => simpa [iteratedDeriv_one] using h1
      | n + 2 => exact hall (n + 2) (by omega)
    have han0 : AnalyticAt ℝ h 0 := h_an 0 (by simpa using hy)
    have hord : analyticOrderAt h 0 = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han0).mpr fun k _ => hall' k
    exact h_no_inf (analyticOrderAt_eq_top.mp hord)
  refine ⟨h_deriv_ne,fun t ht hcl => ?_⟩
  have hseg_cl : ∀ s ∈ Icc (0 : ℝ) t, y + s • v ∈ closure Ω := fun s hs => by
    have heq : y + s • v = (1 - s / t) • y + (s / t) • (y + t • v) := by
      have htne : t ≠ 0 := ht.ne'
      calc y + s • v = (1 - s / t + s / t) • y + (s / t * t) • v := by
            rw [sub_add_cancel,one_smul,div_mul_cancel₀ s htne]
        _ = (1 - s / t) • y + (s / t) • (y + t • v) := by module
    rw [heq]
    exact hconv.closure hy.1 hcl (sub_nonneg.mpr ((div_le_one ht).mpr hs.2))
      (div_nonneg hs.1 ht.le) (by ring)
  have hout := (tangent_height_convex hΩ hconv hy hvt).1
  have hseg_zero : ∀ s ∈ Icc (0 : ℝ) t, h s = 0 := fun s hs => by
    have hfr : y + s • v ∈ frontier Ω := ⟨hseg_cl s hs,by rw [hΩ.2.2.1.interior_eq]; exact hout s⟩
    dsimp only [h]; rw [sd_boundary hfr,neg_zero]
  have han0 : AnalyticAt ℝ h 0 := h_an 0 (by simpa using hy)
  rcases han0.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact h_no_inf h0
  · have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 t := Ioo_mem_nhdsGT ht
    have hne' : ∀ᶠ s in 𝓝[>] (0 : ℝ), h s ≠ 0 :=
      Filter.Eventually.filter_mono (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx) hne
    obtain ⟨s,hsI,hsne⟩ := (hI.and hne').exists
    exact hsne (hseg_zero s ⟨hsI.1.le,hsI.2.le⟩)

private lemma local_contact_open {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    {y v : V d} (hy : y ∈ frontier Ω) (hv1 : ‖v‖ = 1) (hvt : ⟪v, normal Ω y⟫ = 0) :
    ∃ (U : Set (V d × V d)) (k : ℕ) (c : ℝ),
      IsOpen U ∧ (y, v) ∈ U ∧ 2 ≤ k ∧ 0 < c ∧
      ∀ q ∈ U, q.1 ∈ frontier Ω → c ≤ |iteratedDeriv k (fun t : ℝ => -sd Ω (q.1 + t • q.2)) 0| := by
  have hder_eq : ∀ (k : ℕ) (y' v' : V d), y' ∈ frontier Ω →
      iteratedDeriv k (fun t : ℝ => -sd Ω (y' + t • v')) 0 =
        -iteratedFDeriv ℝ k (sd Ω) y' (fun _ => v') := by
    intro k y' v' hy'
    have h1 := Slicing.iteratedDeriv_line_eq (x := y') (e := v') k (fun x => -sd Ω x) 0
      (by simpa using (hΩ.2.2.2.2 y' hy').neg.of_le (m := (k : ℕ)) (WithTop.coe_le_coe.mpr le_top))
    have hneg : iteratedFDeriv ℝ k (fun x => -sd Ω x) y' = -iteratedFDeriv ℝ k (sd Ω) y' :=
      iteratedFDeriv_neg_apply
    simpa [hneg] using h1
  obtain ⟨k,hk2,hkne⟩ := (analytic_no_tangent_segment hΩ hconv hana hy hv1 hvt).1
  let c : ℝ := |iteratedDeriv k (fun t : ℝ => -sd Ω (y + t • v)) 0| / 2
  have hc0 : 0 < |iteratedDeriv k (fun t : ℝ => -sd Ω (y + t • v)) 0| := abs_pos.mpr hkne
  have hc : 0 < c := by dsimp only [c]; linarith
  have hcd : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy
  have hcont_ifd : ContinuousAt (fun x : V d => iteratedFDeriv ℝ k (sd Ω) x) y :=
    (hcd.iteratedFDeriv_right (m := 0) (i := k) (by simp)).continuousAt
  have hcont_eval : ContinuousAt (fun q : V d × V d => |iteratedFDeriv ℝ k (sd Ω) q.1 (fun _ => q.2)|) (y, v) := by
    have h1 : ContinuousAt (fun q : V d × V d => (iteratedFDeriv ℝ k (sd Ω) q.1, fun _ : Fin k => q.2)) (y, v) :=
      (hcont_ifd.comp continuousAt_fst).prodMk (continuousAt_pi.mpr fun _ => continuousAt_snd)
    have h2 : Continuous (fun pair : (V d [×k]→L[ℝ] ℝ) × (Fin k → V d) => |pair.1 pair.2|) :=
      continuous_abs.comp continuous_eval
    exact h2.continuousAt.comp h1
  have hval_p : c < |iteratedFDeriv ℝ k (sd Ω) y (fun _ => v)| := by
    have hpe := hder_eq k y v hy
    rw [hpe,abs_neg] at hc0
    dsimp only [c]; rw [hpe,abs_neg]; linarith
  have hev := hcont_eval.eventually (lt_mem_nhds hval_p)
  obtain ⟨U,hUsub,hUopen,hpU⟩ := _root_.mem_nhds_iff.mp hev
  refine ⟨U,k,c,hUopen,hpU,hk2,hc,fun q hq hqfr => ?_⟩
  rw [hder_eq k q.1 q.2 hqfr,abs_neg]
  exact (hUsub hq).le

/-- Uniform finite contact order `k₀ ≥ 2` and positive lower bound over the unit tangent bundle. -/
theorem uniform_contact_order {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    ∃ (k₀ : ℕ) (c₀ : ℝ), 2 ≤ k₀ ∧ 0 < c₀ ∧
      ∀ (y v : V d), y ∈ frontier Ω → ‖v‖ = 1 → ⟪v, normal Ω y⟫ = 0 →
        ∃ j ∈ Icc 2 k₀, c₀ ≤ |iteratedDeriv j (fun t : ℝ => -sd Ω (y + t • v)) 0| := by
  let UT : Set (V d × V d) := {p | p.1 ∈ frontier Ω ∧ ‖p.2‖ = 1 ∧ ⟪p.2, normal Ω p.1⟫ = 0}
  have hUT_compact : IsCompact UT := by
    have hcomp_prod : IsCompact (frontier Ω ×ˢ sphere (0 : V d) 1) :=
      (domain_compact_frontier hΩ).prod (isCompact_sphere 0 1)
    have hsub : UT ⊆ frontier Ω ×ˢ sphere (0 : V d) 1 := fun p hp =>
      ⟨hp.1,mem_sphere_zero_iff_norm.mpr hp.2.1⟩
    have hcl : IsClosed UT := by
      have h1 : IsClosed (frontier Ω ×ˢ sphere (0 : V d) 1) :=
        isClosed_frontier.prod isClosed_sphere
      have hcont : ContinuousOn (fun p : V d × V d => ⟪p.2, normal Ω p.1⟫)
          (frontier Ω ×ˢ sphere (0 : V d) 1) := fun p hp =>
        (continuousAt_snd.inner (𝕜 := ℝ) ((normal_continuous hΩ hp.1).comp continuousAt_fst)).continuousWithinAt
      have heq : UT = (frontier Ω ×ˢ sphere (0 : V d) 1) ∩
          (fun p : V d × V d => ⟪p.2, normal Ω p.1⟫) ⁻¹' {0} := by
        ext p; simp [UT,and_assoc]
      rw [heq]
      exact hcont.preimage_isClosed_of_isClosed h1 isClosed_singleton
    exact hcomp_prod.of_isClosed_subset hcl hsub
  choose Uf kf cf hUopen hpU hkf hcf hUbd using
    fun p : UT => local_contact_open hΩ hconv hana p.2.1 p.2.2.1 p.2.2.2
  obtain ⟨F,hFcov⟩ := hUT_compact.elim_finite_subcover (fun p : UT => Uf p) (fun p => hUopen p)
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hpU ⟨p,hp⟩⟩)
  by_cases hFne : F.Nonempty
  · let k₀ : ℕ := max 2 (F.sup kf)
    let c₀ : ℝ := F.inf' hFne cf
    have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff hFne).mpr fun p _ => hcf p
    refine ⟨k₀,c₀,le_max_left _ _,hc₀,fun y v hy hv1 hvt => ?_⟩
    have hmem : (y, v) ∈ ⋃ p ∈ F, Uf p := hFcov ⟨hy,hv1,hvt⟩
    obtain ⟨p,hpF,hpinU⟩ := mem_iUnion₂.mp hmem
    refine ⟨kf p,⟨hkf p,(Finset.le_sup hpF).trans (le_max_right _ _)⟩,?_⟩
    exact (Finset.inf'_le cf hpF).trans (hUbd p (y,v) hpinU hy)
  · refine ⟨2,1,le_rfl,zero_lt_one,fun y v hy hv1 hvt => ?_⟩
    have hmem : (y, v) ∈ ⋃ p ∈ F, Uf p := hFcov ⟨hy,hv1,hvt⟩
    obtain ⟨p,hpF,_⟩ := mem_iUnion₂.mp hmem
    exact (hFne ⟨p,hpF⟩).elim

/-! ## Compact polynomial integral lower bound and Taylor remainder -/

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun u => ∑ j ∈ s, f j u) volume a b := by
      have heqs : (fun u => ∑ j ∈ s, f j u) = ∑ j ∈ s, f j :=
        funext fun u => (Finset.sum_apply u s f).symm
      rw [heqs]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun u => ∑ j ∈ insert i s, f j u) = fun u => f i u + ∑ j ∈ s, f j u :=
      funext fun u => Finset.sum_insert hi
    rw [heq,intervalIntegral.integral_add hfi hfs,Finset.sum_insert hi,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [heq,Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Weighted integrals of nearly-nonnegative polynomials of fixed degree with max coefficient `1`. -/
private theorem nonneg_poly_integrals (m : ℕ) :
    ∃ (c δ : ℝ), 0 < c ∧ 0 < δ ∧
      ∀ a : Fin (m + 1) → ℝ, (∀ j, |a j| ≤ 1) → (∃ j, |a j| = 1) →
        (∀ u ∈ Icc (0 : ℝ) 1, -δ ≤ ∑ j : Fin (m + 1), a j * u ^ j.val) →
        c ≤ (∫ u in (0 : ℝ)..1, (1 - u) * ∑ j : Fin (m + 1), a j * u ^ j.val) ∧
        c ≤ (∫ u in (0 : ℝ)..1, u * ∑ j : Fin (m + 1), a j * u ^ j.val) := by
  let S : Set (Fin (m + 1) → ℝ) := {a | (∀ j, |a j| ≤ 1) ∧ ∃ j, |a j| = 1}
  have hS_compact : IsCompact S := by
    have hbox : IsCompact {a : Fin (m + 1) → ℝ | ∀ j, a j ∈ Icc (-1 : ℝ) 1} := by
      have heq : ({a : Fin (m + 1) → ℝ | ∀ j, a j ∈ Icc (-1 : ℝ) 1}) =
          Set.univ.pi fun _ : Fin (m + 1) => Icc (-1 : ℝ) 1 := by
        ext a; simp [Pi.le_def,forall_and]
      rw [heq]; exact isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : S ⊆ {a : Fin (m + 1) → ℝ | ∀ j, a j ∈ Icc (-1 : ℝ) 1} := fun a ha j =>
      abs_le.mp (ha.1 j)
    have hcl : IsClosed S := by
      have h1 : IsClosed {a : Fin (m + 1) → ℝ | ∀ j, |a j| ≤ 1} := by
        have heq : {a : Fin (m + 1) → ℝ | ∀ j, |a j| ≤ 1} = ⋂ j : Fin (m + 1), {a | |a j| ≤ 1} := by
          ext a; simp
        rw [heq]
        exact isClosed_iInter fun j => isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const
      have h2 : IsClosed {a : Fin (m + 1) → ℝ | ∃ j, |a j| = 1} := by
        have heq : {a : Fin (m + 1) → ℝ | ∃ j, |a j| = 1} =
            ⋃ j : Fin (m + 1), {a | |a j| = 1} := by ext a; simp
        rw [heq]
        exact isClosed_iUnion_of_finite fun j =>
          isClosed_eq (continuous_abs.comp (continuous_apply j)) continuous_const
      exact h1.inter h2
    exact hbox.of_isClosed_subset hcl hsub
  let I₁ : (Fin (m + 1) → ℝ) → ℝ := fun a =>
    ∫ u in (0 : ℝ)..1, (1 - u) * ∑ j : Fin (m + 1), a j * u ^ j.val
  let I₂ : (Fin (m + 1) → ℝ) → ℝ := fun a =>
    ∫ u in (0 : ℝ)..1, u * ∑ j : Fin (m + 1), a j * u ^ j.val
  have hI₁_eq : ∀ a, I₁ a = ∑ j : Fin (m + 1), a j * (1 / (j.val + 1 : ℝ) - 1 / (j.val + 2 : ℝ)) := by
    intro a
    dsimp only [I₁]
    have hfun : (fun u : ℝ => (1 - u) * ∑ j : Fin (m + 1), a j * u ^ j.val) =
        fun u : ℝ => ∑ j : Fin (m + 1), (a j * u ^ j.val - a j * u ^ (j.val + 1)) := by
      funext u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_succ]; ring
    rw [hfun,intervalIntegral_sum]
    swap
    · intro j _; exact ((continuous_const.mul (continuous_pow j.val)).sub
        (continuous_const.mul (continuous_pow (j.val + 1)))).intervalIntegrable 0 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_sub
      (f := fun u : ℝ => a j * u ^ j.val) (g := fun u : ℝ => a j * u ^ (j.val + 1))
      ((continuous_const.mul (continuous_pow j.val)).intervalIntegrable 0 1)
      ((continuous_const.mul (continuous_pow (j.val + 1))).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_pow,integral_pow]
    push_cast; ring
  have hI₂_eq : ∀ a, I₂ a = ∑ j : Fin (m + 1), a j / (j.val + 2 : ℝ) := by
    intro a
    dsimp only [I₂]
    have hfun : (fun u : ℝ => u * ∑ j : Fin (m + 1), a j * u ^ j.val) =
        fun u : ℝ => ∑ j : Fin (m + 1), a j * u ^ (j.val + 1) := by
      funext u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_succ]; ring
    rw [hfun,intervalIntegral_sum]
    swap
    · intro j _; exact (continuous_const.mul (continuous_pow (j.val + 1))).intervalIntegrable 0 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul,integral_pow]
    push_cast; ring
  have hI₁_cont : Continuous I₁ := by
    have : I₁ = fun a => ∑ j : Fin (m + 1), a j * (1 / (j.val + 1 : ℝ) - 1 / (j.val + 2 : ℝ)) :=
      funext hI₁_eq
    rw [this]; exact continuous_sum_finset _ fun j _ => (continuous_apply j).mul continuous_const
  have hI₂_cont : Continuous I₂ := by
    have : I₂ = fun a => ∑ j : Fin (m + 1), a j / (j.val + 2 : ℝ) := funext hI₂_eq
    rw [this]; exact continuous_sum_finset _ fun j _ => (continuous_apply j).div_const _
  -- Prove by contradiction using a sequence with `c = δ = 1 / (n + 1)`
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ a ∈ S,
      (∀ u ∈ Icc (0 : ℝ) 1, -((n + 1 : ℝ)⁻¹) ≤ ∑ j : Fin (m + 1), a j * u ^ j.val) ∧
      (I₁ a < (n + 1 : ℝ)⁻¹ ∨ I₂ a < (n + 1 : ℝ)⁻¹) := by
    intro n
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    obtain ⟨a,ha1,ha2,hnn,hlt⟩ := hno ((n + 1 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹) hpos hpos
    exact ⟨a,⟨ha1,ha2⟩,hnn,by by_contra h'; push Not at h'; exact (hlt h'.1).not_ge h'.2⟩
  choose seq hseqS hseq_nn hseq_lt using hseq
  obtain ⟨a,haS,φ,hφ_mono,hφ_tend⟩ := hS_compact.tendsto_subseq hseqS
  have ha_nn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ∑ j : Fin (m + 1), a j * u ^ j.val := by
    intro u hu
    have ht1 : Tendsto (fun n : ℕ => ∑ j : Fin (m + 1), seq (φ n) j * u ^ j.val) atTop
        (𝓝 (∑ j : Fin (m + 1), a j * u ^ j.val)) :=
      tendsto_sum_finset _ fun j _ => ((continuous_apply j).tendsto a |>.comp hφ_tend).mul tendsto_const_nhds
    have ht2 : Tendsto (fun n : ℕ => -((φ n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa using h0.neg
    exact le_of_tendsto_of_tendsto ht2 ht1 (Eventually.of_forall fun n => hseq_nn (φ n) u hu)
  have hI_le0 : I₁ a ≤ 0 ∨ I₂ a ≤ 0 := by
    have h0 : Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have h1 := hI₁_cont.continuousAt.tendsto.comp hφ_tend
    have h2 := hI₂_cont.continuousAt.tendsto.comp hφ_tend
    by_contra hpos
    push Not at hpos
    have hev1 : ∀ᶠ n in atTop, ((φ n : ℝ) + 1)⁻¹ < I₁ (seq (φ n)) :=
      (h1.sub h0).eventually (lt_mem_nhds (show (0 : ℝ) < I₁ a - 0 by linarith [hpos.1])) |>.mono
        fun n hn => by dsimp only [Function.comp_def] at hn; linarith
    have hev2 : ∀ᶠ n in atTop, ((φ n : ℝ) + 1)⁻¹ < I₂ (seq (φ n)) :=
      (h2.sub h0).eventually (lt_mem_nhds (show (0 : ℝ) < I₂ a - 0 by linarith [hpos.2])) |>.mono
        fun n hn => by dsimp only [Function.comp_def] at hn; linarith
    obtain ⟨n,hn1,hn2⟩ := (hev1.and hev2).exists
    rcases hseq_lt (φ n) with hlt1 | hlt2 <;> linarith
  -- Yet `P_a(u) = ∑ a_j u^j` is a nonzero nonnegative polynomial on `[0, 1]`, so `I₁ a > 0` and `I₂ a > 0`!
  let P : Polynomial ℝ := ∑ j : Fin (m + 1), Polynomial.C (a j) * Polynomial.X ^ j.val
  have hP_eval : ∀ u : ℝ, P.eval u = ∑ j : Fin (m + 1), a j * u ^ j.val := fun u => by
    dsimp only [P]
    change Polynomial.evalRingHom u _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hP_ne : P ≠ 0 := by
    obtain ⟨j₀,hj₀⟩ := haS.2
    intro h0
    have hc : P.coeff j₀.val = 0 := by rw [h0,Polynomial.coeff_zero]
    have hc' : P.coeff j₀.val = a j₀ := by
      dsimp only [P]
      change Polynomial.lcoeff ℝ j₀.val _ = _
      rw [map_sum,Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne
        rw [Polynomial.lcoeff_apply,Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · exact ((Fin.val_ne_of_ne hne).symm h).elim
        · rfl
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    rw [hc'] at hc; rw [hc,abs_zero] at hj₀; norm_num at hj₀
  have hex_pos : ∃ u₀ ∈ Ioo (0 : ℝ) 1, 0 < ∑ j : Fin (m + 1), a j * u₀ ^ j.val := by
    have hinf : (Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
    have hfin : (P.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    obtain ⟨u₀,hu₀I,hu₀nr⟩ := (hinf.sdiff hfin).nonempty
    have hne0 : P.eval u₀ ≠ 0 := fun h0 => hu₀nr (Finset.mem_coe.mpr
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h0)))
    rw [hP_eval] at hne0
    exact ⟨u₀,hu₀I,lt_of_le_of_ne (ha_nn u₀ ⟨hu₀I.1.le,hu₀I.2.le⟩) (Ne.symm hne0)⟩
  obtain ⟨u₀,hu₀I,hu₀pos⟩ := hex_pos
  have hcontP : Continuous (fun u : ℝ => ∑ j : Fin (m + 1), a j * u ^ j.val) :=
    continuous_sum_finset _ fun j _ => continuous_const.mul (continuous_pow j.val)
  have hpos_int : ∀ w : ℝ → ℝ, Continuous w → (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ w u) → 0 < w u₀ →
      0 < ∫ u in (0 : ℝ)..1, w u * ∑ j : Fin (m + 1), a j * u ^ j.val := by
    intro w hw hwnn hwu0
    have hprod_cont : Continuous (fun u : ℝ => w u * ∑ j : Fin (m + 1), a j * u ^ j.val) :=
      hw.mul hcontP
    have hprod_nn : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ w u * ∑ j : Fin (m + 1), a j * u ^ j.val :=
      fun u hu => mul_nonneg (hwnn u ⟨hu.1.le,hu.2⟩) (ha_nn u ⟨hu.1.le,hu.2⟩)
    exact intervalIntegral.integral_pos zero_lt_one hprod_cont.continuousOn hprod_nn
      ⟨u₀,⟨hu₀I.1.le,hu₀I.2.le⟩,mul_pos hwu0 hu₀pos⟩
  have hI₁_pos : 0 < I₁ a := hpos_int (fun u => 1 - u) (continuous_const.sub continuous_id)
    (fun u hu => sub_nonneg.mpr hu.2) (sub_pos.mpr hu₀I.2)
  have hI₂_pos : 0 < I₂ a := hpos_int id continuous_id (fun u hu => hu.1) hu₀I.1
  rcases hI_le0 with h | h <;> linarith

/-- Elementary Taylor polynomial error bound on `[0, s]` via iterated MVT. -/
private lemma taylor_poly_err {g : ℝ → ℝ} {s M : ℝ} (hM : 0 ≤ M) :
    ∀ m : ℕ, (∀ t ∈ Icc 0 s, ContDiffAt ℝ ∞ g t) →
      (∀ t ∈ Icc 0 s, |iteratedDeriv (m + 1) g t| ≤ M) →
      ∀ x ∈ Icc 0 s,
        |g x - ∑ j ∈ Finset.range (m + 1), iteratedDeriv j g 0 * x ^ j / (j.factorial : ℝ)| ≤
          M * x ^ (m + 1) := by
  intro m
  induction m generalizing g with
  | zero =>
    intro hcd hbd x hx
    rw [zero_add,Finset.range_one,Finset.sum_singleton]
    simp only [iteratedDeriv_zero,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,pow_one]
    have hdiff : ∀ t ∈ Icc (0 : ℝ) x, HasDerivWithinAt g (deriv g t) (Icc 0 x) t := fun t ht =>
      ((hcd t ⟨ht.1,ht.2.trans hx.2⟩).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
    have hle : ∀ t ∈ Icc (0 : ℝ) x, ‖deriv g t‖ ≤ M := fun t ht => by
      rw [Real.norm_eq_abs,← iteratedDeriv_one]; exact hbd t ⟨ht.1,ht.2.trans hx.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hle (convex_Icc 0 x)
      (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    simpa [Real.norm_eq_abs,dist_eq_norm,abs_of_nonneg hx.1] using hmvt
  | succ m ih =>
    intro hcd hbd x hx
    let R : ℝ → ℝ := fun t =>
      g t - ∑ j ∈ Finset.range (m + 2), iteratedDeriv j g 0 * t ^ j / (j.factorial : ℝ)
    have hR0 : R 0 = 0 := by
      dsimp only [R]
      rw [Finset.sum_range_succ']
      have hzero : ∀ j ∈ Finset.range (m + 1),
          iteratedDeriv (j + 1) g 0 * (0 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) = 0 := fun j _ => by
        rw [zero_pow (Nat.succ_ne_zero j),mul_zero,zero_div]
      rw [Finset.sum_eq_zero hzero,zero_add]
      simp
    have hR_deriv : ∀ t ∈ Icc (0 : ℝ) x,
        HasDerivWithinAt R (deriv g t -
          ∑ j ∈ Finset.range (m + 1), iteratedDeriv j (deriv g) 0 * t ^ j / (j.factorial : ℝ)) (Icc 0 x) t := by
      intro t ht
      have hg_d : HasDerivAt g (deriv g t) t :=
        ((hcd t ⟨ht.1,ht.2.trans hx.2⟩).differentiableAt (by simp)).hasDerivAt
      have hpoly_d : HasDerivAt
          (fun u : ℝ => ∑ j ∈ Finset.range (m + 2), iteratedDeriv j g 0 * u ^ j / (j.factorial : ℝ))
          (∑ j ∈ Finset.range (m + 1), iteratedDeriv j (deriv g) 0 * t ^ j / (j.factorial : ℝ)) t := by
        have hsum_eq : (fun u : ℝ => ∑ j ∈ Finset.range (m + 2),
            iteratedDeriv j g 0 * u ^ j / (j.factorial : ℝ)) =
            fun u : ℝ => (∑ j ∈ Finset.range (m + 1),
              iteratedDeriv (j + 1) g 0 * u ^ (j + 1) / ((j + 1).factorial : ℝ)) + g 0 :=
          funext fun u => by rw [Finset.sum_range_succ']; simp
        rw [hsum_eq]
        have hterm : ∀ j ∈ Finset.range (m + 1),
            HasDerivAt (fun u : ℝ => iteratedDeriv (j + 1) g 0 * u ^ (j + 1) / ((j + 1).factorial : ℝ))
              (iteratedDeriv j (deriv g) 0 * t ^ j / (j.factorial : ℝ)) t := fun j _ => by
          have h1 := ((hasDerivAt_pow (j + 1) t).const_mul (iteratedDeriv (j + 1) g 0)).div_const ((j + 1).factorial : ℝ)
          convert h1 using 1
          rw [iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
          have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
          field_simp [hne,hfac]
        simpa using (HasDerivAt.sum hterm).add_const (g 0)
      exact (hg_d.sub hpoly_d).hasDerivWithinAt
    have hcd' : ∀ t ∈ Icc 0 s, ContDiffAt ℝ ∞ (deriv g) t := fun t ht =>
      (hcd t ht).derivWithin (by simp)
    have hbd' : ∀ t ∈ Icc 0 s, |iteratedDeriv (m + 1) (deriv g) t| ≤ M := fun t ht => by
      rw [← iteratedDeriv_succ']; exact hbd t ht
    have hder_le : ∀ t ∈ Icc (0 : ℝ) x,
        ‖deriv g t - ∑ j ∈ Finset.range (m + 1), iteratedDeriv j (deriv g) 0 * t ^ j / (j.factorial : ℝ)‖ ≤
          M * x ^ (m + 1) := fun t ht => by
      rw [Real.norm_eq_abs]
      exact (ih hcd' hbd' t ⟨ht.1,ht.2.trans hx.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) hM)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hR_deriv hder_le (convex_Icc 0 x)
      (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    rw [hR0,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg hx.1] at hmvt
    calc |R x| ≤ M * x ^ (m + 1) * x := hmvt
      _ = M * x ^ (m + 2) := by rw [pow_succ]; ring

/-- Second-order Taylor integral identities for `h` with `h 0 = 0` and `deriv h 0 = 0`. -/
private lemma second_order_integral_ids {h : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hcd : ∀ t ∈ Icc 0 s, ContDiffAt ℝ ∞ h t) (h0 : h 0 = 0) (hd0 : deriv h 0 = 0) :
    h s = s ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * iteratedDeriv 2 h (s * u) ∧
    s * deriv h s - h s = s ^ 2 * ∫ u in (0 : ℝ)..1, u * iteratedDeriv 2 h (s * u) := by
  have hsu : ∀ u ∈ Icc (0 : ℝ) 1, s * u ∈ Icc 0 s := fun u hu =>
    ⟨mul_nonneg hs.le hu.1,by nlinarith [hu.2]⟩
  have hcd2 : ∀ t ∈ Icc 0 s, ContDiffAt ℝ ∞ (deriv h) t := fun t ht => (hcd t ht).derivWithin (by simp)
  have hcont2 : ContinuousOn (fun u : ℝ => iteratedDeriv 2 h (s * u)) (Icc 0 1) := by
    intro u hu
    have h1 : ContDiffAt ℝ ∞ (iteratedDeriv 2 h) (s * u) :=
      contDiffAt_iteratedDeriv (hcd _ (hsu u hu)) 2
    exact (h1.continuousAt.comp (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hint1 : IntervalIntegrable (fun u : ℝ => (1 - u) * iteratedDeriv 2 h (s * u)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub continuousOn_id).mul hcont2
  have hint2 : IntervalIntegrable (fun u : ℝ => u * iteratedDeriv 2 h (s * u)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_id.mul hcont2
  have hcomp1 : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => h (s * t)) (s * deriv h (s * u)) u := fun u hu => by
    have h1 := ((hcd _ (hsu u hu)).differentiableAt (by simp)).hasDerivAt.comp u
      ((hasDerivAt_id' u).const_mul s)
    simpa [Function.comp_def,mul_comm] using h1
  have hcomp2 : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => deriv h (s * t)) (s * iteratedDeriv 2 h (s * u)) u := fun u hu => by
    have h1 := ((hcd2 _ (hsu u hu)).differentiableAt (by simp)).hasDerivAt.comp u
      ((hasDerivAt_id' u).const_mul s)
    rw [← iteratedDeriv_one,← iteratedDeriv_succ] at h1
    simpa [Function.comp_def,mul_comm] using h1
  constructor
  · let F : ℝ → ℝ := fun u => h (s * u) + s * (1 - u) * deriv h (s * u)
    have hFd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (s ^ 2 * ((1 - u) * iteratedDeriv 2 h (s * u))) u := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      have hlin : HasDerivAt (fun t : ℝ => s * (1 - t)) (-s) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul s
      have hprod := hlin.mul (hcomp2 u hu)
      have htot := (hcomp1 u hu).add hprod
      convert htot using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hint1.const_mul (s ^ 2))
    rw [intervalIntegral.integral_const_mul] at hftc
    have hF1 : F 1 = h s := by simp [F]
    have hF0 : F 0 = 0 := by simp [F,h0,hd0]
    linarith
  · let F : ℝ → ℝ := fun u => s * u * deriv h (s * u) - h (s * u)
    have hFd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (s ^ 2 * (u * iteratedDeriv 2 h (s * u))) u := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      have hlin : HasDerivAt (fun t : ℝ => s * t) s u := by
        simpa using (hasDerivAt_id u).const_mul s
      have htot := (hlin.mul (hcomp2 u hu)).sub (hcomp1 u hu)
      convert htot using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hint2.const_mul (s ^ 2))
    rw [intervalIntegral.integral_const_mul] at hftc
    have hF1 : F 1 = s * deriv h s - h s := by simp [F]
    have hF0 : F 0 = 0 := by simp [F,h0]
    linarith

/-- Every point `x` lies within `|sd Ω x|` of `frontier Ω`. -/
theorem exists_frontier_dist_le_abs_sd {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (x : V d) :
    ∃ y ∈ frontier Ω, ‖x - y‖ ≤ |sd Ω x| := by
  by_cases hxfr : x ∈ frontier Ω
  · exact ⟨x,hxfr,by simp⟩
  by_cases hxO : x ∈ Ω
  · have hne_c : Ωᶜ.Nonempty := Collar.exterior_nonempty hΩ
    let K : Set (V d) := closedBall x (infDist x Ωᶜ + 1) ∩ Ωᶜ
    have hK_comp : IsCompact K :=
      (isCompact_closedBall x _).inter_right hΩ.2.2.1.isClosed_compl
    have hK_ne : K.Nonempty := by
      obtain ⟨p,hp,hd⟩ := (Metric.infDist_lt_iff hne_c).mp (lt_add_one (infDist x Ωᶜ))
      exact ⟨p,mem_closedBall.mpr (by rw [dist_comm]; exact hd.le),hp⟩
    obtain ⟨p,hpK,hp_min⟩ := hK_comp.exists_isMinOn hK_ne (continuous_const.dist continuous_id).continuousOn
    have hdist_eq : dist x p = infDist x Ωᶜ := by
      refine le_antisymm ?_ (infDist_le_dist_of_mem hpK.2)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨q,hq,hdq⟩ := (Metric.infDist_lt_iff hne_c).mp (lt_add_of_pos_right _ (lt_min hε zero_lt_one))
      by_cases hqK : q ∈ K
      · exact (hp_min hqK).trans (le_trans (le_of_lt hdq) (by linarith [min_le_left ε 1]))
      · exfalso
        apply hqK
        refine ⟨mem_closedBall.mpr ?_,hq⟩
        rw [dist_comm]; exact hdq.le.trans (by linarith [min_le_right ε 1])
    -- By IVT on `t ↦ sd Ω (x + t • (p - x))` on `[0, 1]`, find `t ∈ [0, 1]` with `sd Ω = 0`
    let γ : ℝ → V d := fun t => x + t • (p - x)
    have hsd_cont : Continuous (fun t : ℝ => sd Ω (γ t)) :=
      (Collar.sd_cont Ω).comp (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : 0 < sd Ω (γ 0) := by
      simpa [γ] using (sd_positive hΩ.2.2.1 hne_c).mpr hxO
    have h1 : sd Ω (γ 1) ≤ 0 := by
      have hp_notO : p ∉ Ω := hpK.2
      simp only [γ,one_smul,add_sub_cancel]
      unfold sd; rw [infDist_zero_of_mem hp_notO,zero_sub]; exact neg_nonpos.mpr infDist_nonneg
    have hmem_ivt : (0 : ℝ) ∈ Icc (sd Ω (γ 1)) (sd Ω (γ 0)) := ⟨h1,h0.le⟩
    obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc' zero_le_one hsd_cont.continuousOn hmem_ivt
    refine ⟨γ t,(sd_eq_zero_iff hΩ).mp ht0,?_⟩
    have hsub : x - γ t = (-t) • (p - x) := by dsimp only [γ]; module
    rw [hsub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht.1,norm_sub_rev,← dist_eq_norm,
      hdist_eq,sd_inside hxO,abs_of_nonneg infDist_nonneg]
    exact mul_le_of_le_one_left infDist_nonneg ht.2
  · have hkc : IsCompact (closure Ω) := hΩ.2.2.2.1.isCompact_closure
    obtain ⟨p,hp,hd⟩ := hkc.exists_infDist_eq_dist hΩ.2.1.closure x
    let γ : ℝ → V d := fun t => x + t • (p - x)
    have hsd_cont : Continuous (fun t : ℝ => sd Ω (γ t)) :=
      (Collar.sd_cont Ω).comp (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : sd Ω (γ 0) ≤ 0 := by
      simp only [γ,zero_smul,add_zero]; unfold sd
      rw [infDist_zero_of_mem hxO,zero_sub]; exact neg_nonpos.mpr infDist_nonneg
    have h1 : 0 ≤ sd Ω (γ 1) := by
      simp only [γ,one_smul,add_sub_cancel]; unfold sd
      rw [(Metric.mem_closure_iff_infDist_zero hΩ.2.1).mp hp,sub_zero]; exact infDist_nonneg
    obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc zero_le_one hsd_cont.continuousOn ⟨h0,h1⟩
    refine ⟨γ t,(sd_eq_zero_iff hΩ).mp ht0,?_⟩
    have hsub : x - γ t = (-t) • (p - x) := by dsimp only [γ]; module
    have habs_sd : |sd Ω x| = infDist x Ω := by
      unfold sd; rw [infDist_zero_of_mem hxO,zero_sub,abs_neg,abs_of_nonneg infDist_nonneg]
    rw [hsub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht.1,norm_sub_rev,← dist_eq_norm,
      ← hd,infDist_closure,habs_sd]
    exact mul_le_of_le_one_left infDist_nonneg ht.2

private lemma local_collar_deriv_bound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) (K : ℕ) {y : V d} (hy : y ∈ frontier Ω) :
    ∃ (ry My : ℝ), 0 < ry ∧ 1 ≤ My ∧
      ∀ x ∈ ball y ry, ContDiffAt ℝ ∞ (sd Ω) x ∧
        ‖fderiv ℝ (gradient (sd Ω)) x‖ ≤ My ∧
        ‖gradient (sd Ω) x‖ ≠ 0 ∧
        ∀ k ≤ K, ‖iteratedFDeriv ℝ k (sd Ω) x‖ ≤ My := by
  have han := hana y hy
  have hev_an : ∀ᶠ x in 𝓝 y, AnalyticAt ℝ (sd Ω) x := han.eventually_analyticAt
  have hcd : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy
  have hg_cd : ContDiffAt ℝ ∞ (gradient (sd Ω)) y :=
    (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp y (hcd.fderiv_right (by simp))
  have hfg_cont : ContinuousAt (fun x => ‖fderiv ℝ (gradient (sd Ω)) x‖) y :=
    (hg_cd.fderiv_right (m := 0) (by simp)).continuousAt.norm
  have hg_norm : ‖gradient (sd Ω) y‖ = 1 := by
    have := normal_norm hΩ hy; rwa [normal,norm_neg] at this
  have hg_ne_ev : ∀ᶠ x in 𝓝 y, ‖gradient (sd Ω) x‖ ≠ 0 :=
    (hg_cd.continuousAt.norm.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < ‖gradient (sd Ω) y‖))).mono
      fun _ h => h.ne'
  have hifd_ev : ∀ᶠ x in 𝓝 y, ∀ k ≤ K,
      ‖iteratedFDeriv ℝ k (sd Ω) x‖ ≤ ‖iteratedFDeriv ℝ k (sd Ω) y‖ + 1 := by
    have hall : ∀ k ∈ (Finset.range (K + 1) : Set ℕ),
        ∀ᶠ x in 𝓝 y, ‖iteratedFDeriv ℝ k (sd Ω) x‖ < ‖iteratedFDeriv ℝ k (sd Ω) y‖ + 1 := fun k _ =>
      ((hcd.iteratedFDeriv_right (m := 0) (i := k) (by simp)).continuousAt.norm).eventually
        (gt_mem_nhds (lt_add_one _))
    exact ((Finset.range (K + 1)).finite_toSet.eventually_all.mpr hall).mono fun x hx k hk =>
      (hx k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).le
  let My : ℝ := max 1 (max (‖fderiv ℝ (gradient (sd Ω)) y‖ + 1)
    ((Finset.range (K + 1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos K)⟩
      fun k => ‖iteratedFDeriv ℝ k (sd Ω) y‖ + 1))
  have hfg_ev : ∀ᶠ x in 𝓝 y, ‖fderiv ℝ (gradient (sd Ω)) x‖ ≤ My :=
    (hfg_cont.eventually (gt_mem_nhds (lt_add_one _))).mono fun x hx =>
      hx.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hall_ev : ∀ᶠ x in 𝓝 y, ContDiffAt ℝ ∞ (sd Ω) x ∧
      ‖fderiv ℝ (gradient (sd Ω)) x‖ ≤ My ∧ ‖gradient (sd Ω) x‖ ≠ 0 ∧
      ∀ k ≤ K, ‖iteratedFDeriv ℝ k (sd Ω) x‖ ≤ My := by
    filter_upwards [hev_an,hfg_ev,hg_ne_ev,hifd_ev] with x h1 h2 h3 h4
    refine ⟨h1.contDiffAt,h2,h3,fun k hk => ?_⟩
    exact (h4 k hk).trans ((Finset.le_sup' (f := fun k => ‖iteratedFDeriv ℝ k (sd Ω) y‖ + 1)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨ry,hry,hball⟩ := Metric.eventually_nhds_iff.mp hall_ev
  exact ⟨ry,My,hry,le_max_left _ _,fun x hx => hball hx⟩

/-- Uniform bounds on derivatives of `sd Ω` up to order `K` on a two-sided collar `{|sd Ω x| ≤ r_c}`. -/
theorem uniform_collar_deriv_bound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) (K : ℕ) :
    ∃ (r_c M_c : ℝ), 0 < r_c ∧ 1 ≤ M_c ∧
      (∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧
        ‖fderiv ℝ (gradient (sd Ω)) x‖ ≤ M_c ∧
        (∀ y : V d, |sd Ω y| ≤ r_c → ‖gradient (sd Ω) x‖ ≠ 0) ∧
        ∀ (k : ℕ), k ≤ K → ∀ v : V d, ‖v‖ = 1 →
          |iteratedDeriv k (fun t : ℝ => -sd Ω (x + t • v)) 0| ≤ M_c) := by
  have hcomp : IsCompact (frontier Ω) := domain_compact_frontier hΩ
  choose rf Mf hrf hMf hball using fun y : frontier Ω => local_collar_deriv_bound hΩ hana K y.2
  obtain ⟨F,hFcov⟩ := hcomp.elim_finite_subcover (fun y : frontier Ω => ball y.1 (rf y / 2))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (by linarith [hrf ⟨y,hy⟩])⟩)
  have hFne : F.Nonempty := by
    obtain ⟨y,hy⟩ := frontier_nonempty_of_domain hΩ
    obtain ⟨p,hpF,_⟩ := mem_iUnion₂.mp (hFcov hy)
    exact ⟨p,hpF⟩
  let r_c : ℝ := (F.inf' hFne fun p => rf p) / 3
  let M_c : ℝ := F.sup' hFne Mf
  have hr_c : 0 < r_c := by
    dsimp only [r_c]
    have h1 : 0 < F.inf' hFne fun p => rf p := (Finset.lt_inf'_iff hFne).mpr fun p _ => hrf p
    linarith
  have hM_c : 1 ≤ M_c := by
    obtain ⟨p,hpF⟩ := hFne
    exact (hMf p).trans (Finset.le_sup' Mf hpF)
  refine ⟨r_c,M_c,hr_c,hM_c,fun x hx => ?_⟩
  obtain ⟨y₀,hy₀,hxy₀⟩ := exists_frontier_dist_le_abs_sd hΩ x
  obtain ⟨p,hpF,hy₀_in⟩ := mem_iUnion₂.mp (hFcov hy₀)
  have hx_in : x ∈ ball p.1 (rf p) := by
    rw [mem_ball] at hy₀_in ⊢
    have hrc_le : r_c ≤ rf p / 3 := div_le_div_of_nonneg_right (Finset.inf'_le (fun q => rf q) hpF) (by norm_num)
    have h1 : dist x y₀ ≤ rf p / 3 := by rw [dist_eq_norm]; linarith
    calc dist x p.1 ≤ dist x y₀ + dist y₀ p.1 := dist_triangle x y₀ p.1
      _ < rf p / 3 + rf p / 2 := add_lt_add_of_le_of_lt h1 hy₀_in
      _ < rf p := by linarith [hrf p]
  obtain ⟨hcd,hfg,hgne,hifd⟩ := hball p x hx_in
  have hMp : Mf p ≤ M_c := Finset.le_sup' Mf hpF
  refine ⟨hcd,hfg.trans hMp,fun _ _ => hgne,fun k hk v hv1 => ?_⟩
  have h1 := Slicing.iteratedDeriv_line_eq (x := x) (e := v) k (fun z => -sd Ω z) 0
    (by simpa using hcd.neg.of_le (m := (k : ℕ)) (WithTop.coe_le_coe.mpr le_top))
  have hneg : iteratedFDeriv ℝ k (fun z => -sd Ω z) x = -iteratedFDeriv ℝ k (sd Ω) x :=
    iteratedFDeriv_neg_apply
  simp only [zero_smul,add_zero] at h1
  rw [h1,hneg,neg_apply,abs_neg,← Real.norm_eq_abs]
  calc ‖iteratedFDeriv ℝ k (sd Ω) x (fun _ => v)‖
      ≤ ‖iteratedFDeriv ℝ k (sd Ω) x‖ * ∏ _i : Fin k, ‖v‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ k (sd Ω) x‖ := by simp [hv1]
    _ ≤ Mf p := hifd k hk
    _ ≤ M_c := hMp

/-- Second derivative of a convex smooth 1D function is nonnegative. -/
private lemma convexOn_second_deriv_nonneg {h : ℝ → ℝ} (hc : ConvexOn ℝ univ h)
    {a b : ℝ} (hcd : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ h t) {t : ℝ} (ht : t ∈ Ioo a b) :
    0 ≤ iteratedDeriv 2 h t := by
  have hmono : ∀ x y : ℝ, x ∈ Ioo a b → y ∈ Ioo a b → x < y → deriv h x ≤ deriv h y := by
    intro x y hx hy hxy
    have hdx : HasDerivAt h (deriv h x) x := ((hcd x ⟨hx.1.le,hx.2.le⟩).differentiableAt (by simp)).hasDerivAt
    have hdy : HasDerivAt h (deriv h y) y := ((hcd y ⟨hy.1.le,hy.2.le⟩).differentiableAt (by simp)).hasDerivAt
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have h1 : (y - x) * deriv h x ≤ h y - h x := by
      have hsec : ∀ r ∈ Ioo (0 : ℝ) 1, (h (x + r * (y - x)) - h x) / r ≤ h y - h x := fun r hr => by
        have hcomb : x + r * (y - x) = (1 - r) • x + r • y := by simp [smul_eq_mul]; ring
        have hle := hc.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr hr.2.le) hr.1.le (by ring)
        rw [← hcomb,smul_eq_mul,smul_eq_mul] at hle
        rw [div_le_iff₀ hr.1]; linarith
      have htend : Tendsto (fun r : ℝ => (h (x + r * (y - x)) - h x) / r) (𝓝[>] 0)
          (𝓝 ((y - x) * deriv h x)) := by
        have hcomp : HasDerivAt (fun r : ℝ => h (x + r * (y - x))) ((y - x) * deriv h x) 0 := by
          have hl : HasDerivAt (fun r : ℝ => x + r * (y - x)) (y - x) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (y - x)).const_add x
          have h2 := (show HasDerivAt h (deriv h x) (x + (0 : ℝ) * (y - x)) by simpa using hdx).comp 0 hl
          simpa [Function.comp_def,mul_comm] using h2
        have h3 : Tendsto (slope (fun r : ℝ => h (x + r * (y - x))) 0) (𝓝[>] 0)
            (𝓝 ((y - x) * deriv h x)) :=
          (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 fun _ hr => ne_of_gt hr)
        exact h3.congr fun r => by simp [slope_def_field]
      exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hsec)
    have h2 : h y - h x ≤ (y - x) * deriv h y := by
      have hsec : ∀ r ∈ Ioo (0 : ℝ) 1, h y - h x ≤ (h y - h (y - r * (y - x))) / r := fun r hr => by
        have hcomb : y - r * (y - x) = r • x + (1 - r) • y := by simp [smul_eq_mul]; ring
        have hle := hc.2 (mem_univ x) (mem_univ y) hr.1.le (sub_nonneg.mpr hr.2.le) (by ring)
        rw [← hcomb,smul_eq_mul,smul_eq_mul] at hle
        rw [le_div_iff₀ hr.1]; linarith
      have htend : Tendsto (fun r : ℝ => (h y - h (y - r * (y - x))) / r) (𝓝[>] 0)
          (𝓝 ((y - x) * deriv h y)) := by
        have hcomp : HasDerivAt (fun r : ℝ => -h (y - r * (y - x))) ((y - x) * deriv h y) 0 := by
          have hl : HasDerivAt (fun r : ℝ => y - r * (y - x)) (-(y - x)) 0 := by
            have hsub := (hasDerivAt_const (0 : ℝ) y).sub ((hasDerivAt_id' (0 : ℝ)).mul_const (y - x))
            convert hsub using 1; ring
          have h2 := ((show HasDerivAt h (deriv h y) (y - (0 : ℝ) * (y - x)) by simpa using hdy).comp 0 hl).neg
          have h2' : HasDerivAt (fun r : ℝ => -h (y - r * (y - x))) (-(deriv h y * -(y - x))) 0 := h2
          convert h2' using 1; ring
        have h3 : Tendsto (slope (fun r : ℝ => -h (y - r * (y - x))) 0) (𝓝[>] 0)
            (𝓝 ((y - x) * deriv h y)) :=
          (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 fun _ hr => ne_of_gt hr)
        exact h3.congr fun r => by simp only [slope_def_field,zero_mul,sub_zero]; ring
      exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hsec)
    nlinarith
  have hd2 : HasDerivAt (deriv h) (iteratedDeriv 2 h t) t := by
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact (((hcd t ⟨ht.1.le,ht.2.le⟩).derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have htend : Tendsto (slope (deriv h) t) (𝓝[>] t) (𝓝 (iteratedDeriv 2 h t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left (nhdsWithin_mono t fun _ hs => ne_of_gt hs)
  have hge : ∀ᶠ s in 𝓝[>] t, 0 ≤ slope (deriv h) t s := by
    have hI : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t b := Ioo_mem_nhdsGT ht.2
    refine hI.mono fun s hs => ?_
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono t s ht ⟨ht.1.trans hs.1,hs.2⟩ hs.1)) (sub_nonneg.mpr hs.1.le)
  exact ge_of_tendsto htend hge

/-- Large chords (`ℓ ≥ δ₀`) have incidences uniformly bounded below by a positive constant. -/
theorem large_chord_incidence_lower {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ c_big > 0, ∀ (y u : V d), y ∈ frontier Ω → ‖u‖ = 1 → ⟪u, normal Ω y⟫ < 0 →
      δ₀ ≤ chordLen Ω y u →
      c_big ≤ -⟪u, normal Ω y⟫ ∧ c_big ≤ ⟪u, normal Ω (y + chordLen Ω y u • u)⟫ := by
  let K : Set (V d × V d) := {p | p.1 ∈ frontier Ω ∧ p.2 ∈ frontier Ω ∧ δ₀ ≤ ‖p.2 - p.1‖}
  have hK_comp : IsCompact K := by
    have hprod : IsCompact (frontier Ω ×ˢ frontier Ω) :=
      (domain_compact_frontier hΩ).prod (domain_compact_frontier hΩ)
    have hcl : IsClosed K := by
      have h1 : IsClosed (frontier Ω ×ˢ frontier Ω) := isClosed_frontier.prod isClosed_frontier
      have h2 : IsClosed {p : V d × V d | δ₀ ≤ ‖p.2 - p.1‖} :=
        isClosed_le continuous_const (continuous_snd.sub continuous_fst).norm
      have heq : K = (frontier Ω ×ˢ frontier Ω) ∩ {p | δ₀ ≤ ‖p.2 - p.1‖} := by
        ext p; simp [K,and_assoc]
      rw [heq]; exact h1.inter h2
    exact hprod.of_isClosed_subset hcl fun p hp => ⟨hp.1,hp.2.1⟩
  let uOf : V d × V d → V d := fun p => ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)
  let φ : V d × V d → ℝ := fun p => min (-⟪uOf p, normal Ω p.1⟫) ⟪uOf p, normal Ω p.2⟫
  have hφ_cont : ContinuousOn φ K := by
    intro p hp
    have hne : ‖p.2 - p.1‖ ≠ 0 := by linarith [hp.2.2]
    have hu_c : ContinuousAt uOf p :=
      ((continuousAt_snd.sub continuousAt_fst).norm.inv₀ hne).smul (continuousAt_snd.sub continuousAt_fst)
    have hn1 : ContinuousAt (fun q : V d × V d => normal Ω q.1) p :=
      (normal_continuous hΩ hp.1).comp continuousAt_fst
    have hn2 : ContinuousAt (fun q : V d × V d => normal Ω q.2) p :=
      (normal_continuous hΩ hp.2.1).comp continuousAt_snd
    have hmin : ContinuousAt φ p := (hu_c.inner (𝕜 := ℝ) hn1).neg.min (hu_c.inner (𝕜 := ℝ) hn2)
    exact hmin.continuousWithinAt
  have hφ_pos : ∀ p ∈ K, 0 < φ p := by
    intro p hp
    have hnorm_pos : 0 < ‖p.2 - p.1‖ := lt_of_lt_of_le hδ₀ hp.2.2
    have hu1 : ‖uOf p‖ = 1 := by
      dsimp only [uOf]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnorm_pos),inv_mul_cancel₀ hnorm_pos.ne']
    have hp2_eq : p.2 = p.1 + ‖p.2 - p.1‖ • uOf p := by
      dsimp only [uOf]; rw [smul_smul,mul_inv_cancel₀ hnorm_pos.ne',one_smul]; module
    have h1_nn : 0 ≤ -⟪uOf p, normal Ω p.1⟫ := by
      have hle := convex_support_le hΩ hconv hp.1 hp.2.1.1
      have : ⟪uOf p, normal Ω p.1⟫ = ‖p.2 - p.1‖⁻¹ * ⟪p.2 - p.1, normal Ω p.1⟫ := by
        dsimp only [uOf]; rw [real_inner_smul_left]
      rw [this]; nlinarith [inv_pos.mpr hnorm_pos]
    have h1_pos : 0 < -⟪uOf p, normal Ω p.1⟫ := by
      refine lt_of_le_of_ne h1_nn fun h0 => ?_
      have hvt : ⟪uOf p, normal Ω p.1⟫ = 0 := by linarith
      exact (analytic_no_tangent_segment hΩ hconv hana hp.1 hu1 hvt).2 ‖p.2 - p.1‖ hnorm_pos
        (hp2_eq ▸ hp.2.1.1)
    have h2_nn : 0 ≤ ⟪uOf p, normal Ω p.2⟫ := by
      have hle := convex_support_le hΩ hconv hp.2.1 hp.1.1
      have : ⟪uOf p, normal Ω p.2⟫ = -(‖p.2 - p.1‖⁻¹ * ⟪p.1 - p.2, normal Ω p.2⟫) := by
        dsimp only [uOf]
        rw [real_inner_smul_left,show p.2 - p.1 = -(p.1 - p.2) by module,inner_neg_left]; ring
      rw [this]; nlinarith [inv_pos.mpr hnorm_pos]
    have h2_pos : 0 < ⟪uOf p, normal Ω p.2⟫ := by
      refine lt_of_le_of_ne h2_nn fun h0 => ?_
      have hvt : ⟪-uOf p, normal Ω p.2⟫ = 0 := by rw [inner_neg_left]; linarith
      have hp1_eq : p.1 = p.2 + ‖p.2 - p.1‖ • (-uOf p) := by
        dsimp only [uOf]; rw [smul_neg,smul_smul,mul_inv_cancel₀ hnorm_pos.ne',one_smul]; module
      exact (analytic_no_tangent_segment hΩ hconv hana hp.2.1 (by rw [norm_neg]; exact hu1) hvt).2
        ‖p.2 - p.1‖ hnorm_pos (hp1_eq ▸ hp.1.1)
    exact lt_min h1_pos h2_pos
  by_cases hKne : K.Nonempty
  · obtain ⟨p₀,hp₀K,hp₀_min⟩ := hK_comp.exists_isMinOn hKne hφ_cont
    refine ⟨φ p₀,hφ_pos p₀ hp₀K,fun y u hy hu hin hℓ => ?_⟩
    have hsp := chordLen_spec hΩ hconv hy hu hin
    let y' := y + chordLen Ω y u • u
    have hnorm_eq : ‖y' - y‖ = chordLen Ω y u := by
      dsimp only [y']; rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hsp.1,hu,mul_one]
    have hpK : (y, y') ∈ K := ⟨hy,hsp.2.1,hnorm_eq.symm ▸ hℓ⟩
    have huOf : uOf (y, y') = u := by
      dsimp only [uOf]; rw [hnorm_eq]
      dsimp only [y']; rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hsp.1.ne',one_smul]
    have hle : φ p₀ ≤ φ (y, y') := hp₀_min hpK
    dsimp only [φ] at hle; rw [huOf] at hle
    exact ⟨hle.trans (min_le_left _ _),hle.trans (min_le_right _ _)⟩
  · refine ⟨1,zero_lt_one,fun y u hy hu hin hℓ => ?_⟩
    have hsp := chordLen_spec hΩ hconv hy hu hin
    let y' := y + chordLen Ω y u • u
    have hnorm_eq : ‖y' - y‖ = chordLen Ω y u := by
      dsimp only [y']; rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hsp.1,hu,mul_one]
    exact (hKne ⟨(y, y'),hy,hsp.2.1,hnorm_eq.symm ▸ hℓ⟩).elim

/-- Small-chord gradient Lipschitz bound and height/slope comparison against `ℓ * α` and `ℓ * α'`. -/
private lemma small_chord_height_and_slope {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {r_c M_c : ℝ} (hM_c : 1 ≤ M_c)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧ ‖fderiv ℝ (gradient (sd Ω)) x‖ ≤ M_c)
    {y u y' v : V d} {α ℓ α' s : ℝ}
    (hy : y ∈ frontier Ω) (hy' : y' ∈ frontier Ω) (hu : ‖u‖ = 1) (hv1 : ‖v‖ = 1)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hℓ_pos : 0 < ℓ) (hs_pos : 0 < s) (hs_le : s ≤ ℓ)
    (hℓ_rc : ℓ ≤ r_c / 4) (hℓ_Mc : ℓ ≤ 1 / (4 * M_c))
    (hy'_eq : y' = y + ℓ • u) (hα'_eq : α' = ⟪u, normal Ω y'⟫)
    (hy'_decomp : y' = (y + s • v) - (ℓ * α) • normal Ω y) :
    let h : ℝ → ℝ := fun t => -sd Ω (y + t • v)
    |h s - ℓ * α| ≤ 2 * M_c * ℓ * (ℓ * α) ∧
    ℓ * α ≤ 2 * h s ∧
    |ℓ * α' - (s * deriv h s - h s)| ≤ (8 * M_c) * ℓ * h s := by
  have hgrad_lip : ∀ x₁ x₂ : V d, ‖x₁ - y‖ ≤ 2 * ℓ → ‖x₂ - y‖ ≤ 2 * ℓ →
      ‖gradient (sd Ω) x₂ - gradient (sd Ω) x₁‖ ≤ M_c * ‖x₂ - x₁‖ := by
    intro x₁ x₂ hx₁ hx₂
    let γ : ℝ → V d := fun t => x₁ + t • (x₂ - x₁)
    have hseg_sd : ∀ t ∈ Icc (0 : ℝ) 1, |sd Ω (γ t)| ≤ r_c := fun t ht => by
      refine (abs_sd_le_dist_frontier hΩ hy).trans ?_
      have hcomb : γ t - y = (1 - t) • (x₁ - y) + t • (x₂ - y) := by dsimp only [γ]; module
      rw [hcomb]
      calc ‖(1 - t) • (x₁ - y) + t • (x₂ - y)‖
          ≤ ‖(1 - t) • (x₁ - y)‖ + ‖t • (x₂ - y)‖ := norm_add_le _ _
        _ = (1 - t) * ‖x₁ - y‖ + t * ‖x₂ - y‖ := by
            rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
        _ ≤ (1 - t) * (2 * ℓ) + t * (2 * ℓ) :=
            add_le_add (mul_le_mul_of_nonneg_left hx₁ (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left hx₂ ht.1)
        _ = 2 * ℓ := by ring
        _ ≤ r_c := by linarith
    have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ => gradient (sd Ω) (γ τ))
          (fderiv ℝ (gradient (sd Ω)) (γ t) (x₂ - x₁)) (Icc 0 1) t := fun t ht => by
      have hs := (hcol (γ t) (hseg_sd t ht)).1
      have hgs : ContDiffAt ℝ ∞ (gradient (sd Ω)) (γ t) :=
        (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp (γ t) (hs.fderiv_right (by simp))
      have hγd : HasDerivAt γ (x₂ - x₁) t := by
        have h1 := (hasDerivAt_id t).smul_const (x₂ - x₁); rw [one_smul] at h1; exact h1.const_add x₁
      exact ((hgs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγd).hasDerivWithinAt
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (gradient (sd Ω)) (γ t) (x₂ - x₁)‖ ≤ M_c * ‖x₂ - x₁‖ :=
      fun t ht => ((fderiv ℝ (gradient (sd Ω)) (γ t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hcol (γ t) (hseg_sd t ht)).2 (norm_nonneg _))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd (convex_Icc 0 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [γ] using hmvt
  let h : ℝ → ℝ := fun t => -sd Ω (y + t • v)
  have hds_eq : deriv h s = -⟪v, gradient (sd Ω) (y + s • v)⟫ := by
    have hsd_s : |sd Ω (y + s • v)| ≤ r_c := by
      refine (abs_sd_le_dist_frontier hΩ hy).trans ?_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs_pos,hv1,mul_one]; linarith
    have hγd : HasDerivAt (fun t : ℝ => y + t • v) v s := by
      have ha := (hasDerivAt_id s).smul_const v; rw [one_smul] at ha; exact ha.const_add y
    have hfd : HasDerivAt h (-⟪v, gradient (sd Ω) (y + s • v)⟫) s := by
      have h1 := (((hcol _ hsd_s).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hγd).neg
      rwa [← inner_gradient_left,real_inner_comm] at h1
    exact hfd.deriv
  have hhs_cmp : |h s - ℓ * α| ≤ 2 * M_c * ℓ * (ℓ * α) ∧ ℓ * α ≤ 2 * h s := by
    let ψ : ℝ → ℝ := fun τ => sd Ω ((y + s • v) - τ • normal Ω y)
    have hψ0 : ψ 0 = -h s := by simp [ψ,h]
    have hψ1 : ψ (ℓ * α) = 0 := by dsimp only [ψ]; rw [← hy'_decomp,sd_boundary hy']
    have hseg_ψ : ∀ τ ∈ Icc (0 : ℝ) (ℓ * α), ‖((y + s • v) - τ • normal Ω y) - y‖ ≤ 2 * ℓ := fun τ hτ => by
      rw [show (y + s • v) - τ • normal Ω y - y = s • v - τ • normal Ω y by module]
      calc ‖s • v - τ • normal Ω y‖ ≤ ‖s • v‖ + ‖τ • normal Ω y‖ := norm_sub_le _ _
        _ = s + τ := by
            rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs_pos,
              abs_of_nonneg hτ.1,hv1,normal_norm hΩ hy,mul_one,mul_one]
        _ ≤ ℓ + ℓ * 1 := add_le_add hs_le (hτ.2.trans (mul_le_mul_of_nonneg_left hα_le1 hℓ_pos.le))
        _ = 2 * ℓ := by ring
    have hψ_diff : ∀ τ ∈ Icc (0 : ℝ) (ℓ * α),
        HasDerivAt ψ (-⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ • normal Ω y)⟫) τ := fun τ hτ => by
      have hsd_τ : |sd Ω ((y + s • v) - τ • normal Ω y)| ≤ r_c :=
        (abs_sd_le_dist_frontier hΩ hy).trans ((hseg_ψ τ hτ).trans (by linarith))
      have hγd : HasDerivAt (fun t : ℝ => (y + s • v) - t • normal Ω y) (-normal Ω y) τ := by
        have h1 : HasDerivAt (fun t : ℝ => t • normal Ω y) (normal Ω y) τ := by
          have ha := (hasDerivAt_id' τ).smul_const (normal Ω y)
          rwa [one_smul] at ha
        have h2 := (hasDerivAt_const τ (y + s • v)).sub h1
        convert h2 using 1; simp
      have h2 := ((hcol _ hsd_τ).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hγd
      rwa [map_neg,← inner_gradient_left,real_inner_comm] at h2
    have hψ_cont : ContinuousOn ψ (Icc 0 (ℓ * α)) := fun τ hτ =>
      (hψ_diff τ hτ).continuousAt.continuousWithinAt
    have hψ_d : DifferentiableOn ℝ ψ (Ioo 0 (ℓ * α)) := fun τ hτ =>
      (hψ_diff τ ⟨hτ.1.le,hτ.2.le⟩).differentiableAt.differentiableWithinAt
    obtain ⟨τ₀,hτ₀,hmvt⟩ := exists_deriv_eq_slope ψ (mul_pos hℓ_pos hα_pos) hψ_cont hψ_d
    rw [hψ1,hψ0,sub_neg_eq_add,zero_add,sub_zero] at hmvt
    have hτ₀_in : τ₀ ∈ Icc (0 : ℝ) (ℓ * α) := ⟨hτ₀.1.le,hτ₀.2.le⟩
    have hder_eq : deriv ψ τ₀ = -⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y)⟫ :=
      (hψ_diff τ₀ hτ₀_in).deriv
    have hhs_eq : h s = (ℓ * α) * (-⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y)⟫) := by
      rw [← hder_eq,hmvt,mul_div_cancel₀ _ (mul_pos hℓ_pos hα_pos).ne']
    have hdiff_n : |-⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y)⟫ - 1| ≤ M_c * (2 * ℓ) := by
      have hny1 : -⟪normal Ω y, gradient (sd Ω) y⟫ = 1 := by
        rw [show gradient (sd Ω) y = -normal Ω y by simp [normal],inner_neg_right,neg_neg,
          real_inner_self_eq_norm_sq,normal_norm hΩ hy,one_pow]
      rw [← hny1,show -⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y)⟫ -
          (-⟪normal Ω y, gradient (sd Ω) y⟫) =
          -⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y) - gradient (sd Ω) y⟫ by
            rw [inner_sub_right]; ring,abs_neg]
      calc |⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y) - gradient (sd Ω) y⟫|
          ≤ ‖normal Ω y‖ * ‖gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y) - gradient (sd Ω) y‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ 1 * (M_c * ‖((y + s • v) - τ₀ • normal Ω y) - y‖) := by
            rw [normal_norm hΩ hy]; gcongr
            exact hgrad_lip y _ (by simp; linarith) (hseg_ψ τ₀ hτ₀_in)
        _ ≤ M_c * (2 * ℓ) := by rw [one_mul]; gcongr; exact hseg_ψ τ₀ hτ₀_in
    have h2Mc : M_c * (2 * ℓ) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hℓ_Mc (by positivity : 0 ≤ 2 * M_c)
      have hMc_ne : M_c ≠ 0 := by linarith
      have hrhs : 2 * M_c * (1 / (4 * M_c)) = 1 / 2 := by field_simp [hMc_ne]; ring
      linarith
    have hfactor_ge : 1 / 2 ≤ -⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y)⟫ := by
      linarith [(abs_le.mp hdiff_n).1]
    refine ⟨?_,by nlinarith [mul_pos hℓ_pos hα_pos]⟩
    rw [hhs_eq,show (ℓ * α) * (-⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y)⟫) - ℓ * α =
        (ℓ * α) * (-⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y)⟫ - 1) by ring,
      abs_mul,abs_of_pos (mul_pos hℓ_pos hα_pos)]
    calc (ℓ * α) * |-⟪normal Ω y, gradient (sd Ω) ((y + s • v) - τ₀ • normal Ω y)⟫ - 1|
        ≤ (ℓ * α) * (M_c * (2 * ℓ)) := mul_le_mul_of_nonneg_left hdiff_n (mul_pos hℓ_pos hα_pos).le
      _ = 2 * M_c * ℓ * (ℓ * α) := by ring
  refine ⟨hhs_cmp.1,hhs_cmp.2,?_⟩
  have hdecomp : ℓ * α' = s * (-⟪v, gradient (sd Ω) y'⟫) - (ℓ * α) * ⟪normal Ω y, normal Ω y'⟫ := by
    have hlu : ℓ • u = s • v - (ℓ * α) • normal Ω y := by
      have : ℓ • u = y' - y := by rw [hy'_eq]; module
      rw [this,hy'_decomp]; module
    have h1 : ℓ * α' = ⟪ℓ • u, normal Ω y'⟫ := by rw [hα'_eq,real_inner_smul_left]
    rw [h1,hlu,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    congr 1
    rw [normal,inner_neg_right]
  have hdiff_eq : ℓ * α' - (s * deriv h s - h s) =
      s * (-⟪v, gradient (sd Ω) y' - gradient (sd Ω) (y + s • v)⟫) +
      (ℓ * α) * (1 - ⟪normal Ω y, normal Ω y'⟫) + (h s - ℓ * α) := by
    rw [hdecomp,hds_eq,inner_sub_right]; ring
  rw [hdiff_eq]
  have hnorm_y' : ‖y' - y‖ ≤ 2 * ℓ := by
    rw [hy'_eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hℓ_pos,hu,mul_one]; linarith
  have hnorm_ysv : ‖(y + s • v) - y‖ ≤ 2 * ℓ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs_pos,hv1,mul_one]; linarith
  have ht1 : |s * (-⟪v, gradient (sd Ω) y' - gradient (sd Ω) (y + s • v)⟫)| ≤ M_c * ℓ * (ℓ * α) := by
    rw [abs_mul,abs_of_pos hs_pos,abs_neg]
    have hg := hgrad_lip (y + s • v) y' hnorm_ysv hnorm_y'
    have hsub : ‖y' - (y + s • v)‖ = ℓ * α := by
      rw [hy'_decomp,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
        abs_of_pos (mul_pos hℓ_pos hα_pos),normal_norm hΩ hy,mul_one]
    rw [hsub] at hg
    have h2 : |⟪v, gradient (sd Ω) y' - gradient (sd Ω) (y + s • v)⟫| ≤ M_c * (ℓ * α) :=
      (abs_real_inner_le_norm _ _).trans (by rw [hv1,one_mul]; exact hg)
    calc s * |⟪v, gradient (sd Ω) y' - gradient (sd Ω) (y + s • v)⟫|
        ≤ ℓ * (M_c * (ℓ * α)) := mul_le_mul hs_le h2 (abs_nonneg _) hℓ_pos.le
      _ = M_c * ℓ * (ℓ * α) := by ring
  have ht2 : |(ℓ * α) * (1 - ⟪normal Ω y, normal Ω y'⟫)| ≤ M_c * ℓ * (ℓ * α) := by
    rw [abs_mul,abs_of_pos (mul_pos hℓ_pos hα_pos)]
    have h1 : 1 - ⟪normal Ω y, normal Ω y'⟫ = ⟪normal Ω y, normal Ω y - normal Ω y'⟫ := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq,normal_norm hΩ hy,one_pow]
    have hlip : ‖normal Ω y - normal Ω y'‖ ≤ M_c * ℓ := by
      have : normal Ω y - normal Ω y' = gradient (sd Ω) y' - gradient (sd Ω) y := by
        simp only [normal]; module
      rw [this]
      refine (hgrad_lip y y' (by simp; linarith) hnorm_y').trans ?_
      have hyn : ‖y' - y‖ = ℓ := by
        rw [hy'_eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hℓ_pos,hu,mul_one]
      rw [hyn]
    have h2 : |1 - ⟪normal Ω y, normal Ω y'⟫| ≤ M_c * ℓ := by
      rw [h1]
      exact (abs_real_inner_le_norm _ _).trans (by rw [normal_norm hΩ hy,one_mul]; exact hlip)
    calc (ℓ * α) * |1 - ⟪normal Ω y, normal Ω y'⟫|
        ≤ (ℓ * α) * (M_c * ℓ) := mul_le_mul_of_nonneg_left h2 (mul_pos hℓ_pos hα_pos).le
      _ = M_c * ℓ * (ℓ * α) := by ring
  calc |s * (-⟪v, gradient (sd Ω) y' - gradient (sd Ω) (y + s • v)⟫) +
        (ℓ * α) * (1 - ⟪normal Ω y, normal Ω y'⟫) + (h s - ℓ * α)|
      ≤ |s * (-⟪v, gradient (sd Ω) y' - gradient (sd Ω) (y + s • v)⟫) +
        (ℓ * α) * (1 - ⟪normal Ω y, normal Ω y'⟫)| + |h s - ℓ * α| := abs_add_le _ _
    _ ≤ |s * (-⟪v, gradient (sd Ω) y' - gradient (sd Ω) (y + s • v)⟫)| +
        |(ℓ * α) * (1 - ⟪normal Ω y, normal Ω y'⟫)| + |h s - ℓ * α| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ M_c * ℓ * (ℓ * α) + M_c * ℓ * (ℓ * α) + 2 * M_c * ℓ * (ℓ * α) :=
        add_le_add (add_le_add ht1 ht2) hhs_cmp.1
    _ = 4 * M_c * ℓ * (ℓ * α) := by ring
    _ ≤ 4 * M_c * ℓ * (2 * h s) := mul_le_mul_of_nonneg_left hhs_cmp.2 (by positivity)
    _ = (8 * M_c) * ℓ * h s := by ring

/-- Small-chord Taylor polynomial lower/upper bounds on `h s` and `s * deriv h s - h s`. -/
private lemma small_chord_poly_estimates {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) {k₀ : ℕ} {c₀ r_c M_c c_p δ_p c_H C_rem C_poly_hi : ℝ}
    (hk₀ : 2 ≤ k₀) (hc₀ : 0 < c₀) (hM_c : 1 ≤ M_c) (hc_p : 0 < c_p)
    (hc_H_eq : c_H = c₀ / ((k₀ - 2).factorial : ℝ)) (hC_rem_eq : C_rem = M_c / c_H)
    (hC_poly_eq : C_poly_hi = ((k₀ - 1 : ℕ) : ℝ) + 1)
    (horder : ∀ (y v : V d), y ∈ frontier Ω → ‖v‖ = 1 → ⟪v, normal Ω y⟫ = 0 →
      ∃ j ∈ Icc 2 k₀, c₀ ≤ |iteratedDeriv j (fun t : ℝ => -sd Ω (y + t • v)) 0|)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧
      ∀ k ≤ k₀ + 2, ∀ v : V d, ‖v‖ = 1 → |iteratedDeriv k (fun t : ℝ => -sd Ω (x + t • v)) 0| ≤ M_c)
    (hpoly : ∀ a : Fin (k₀ - 2 + 1) → ℝ, (∀ j, |a j| ≤ 1) → (∃ j, |a j| = 1) →
      (∀ u ∈ Icc (0 : ℝ) 1, -δ_p ≤ ∑ j : Fin (k₀ - 2 + 1), a j * u ^ j.val) →
      c_p ≤ (∫ u in (0 : ℝ)..1, (1 - u) * ∑ j : Fin (k₀ - 2 + 1), a j * u ^ j.val) ∧
      c_p ≤ (∫ u in (0 : ℝ)..1, u * ∑ j : Fin (k₀ - 2 + 1), a j * u ^ j.val))
    {y v : V d} {s : ℝ}
    (hy : y ∈ frontier Ω) (hv1 : ‖v‖ = 1) (hvt : ⟪v, normal Ω y⟫ = 0)
    (hs_pos : 0 < s) (hs_le1 : s ≤ 1) (hs_rc : s ≤ r_c)
    (hCs_δ : C_rem * s ≤ δ_p) (hCs_cp : C_rem * s ≤ c_p / 4) (hCs_1 : C_rem * s ≤ 1) :
    let h : ℝ → ℝ := fun t => -sd Ω (y + t • v)
    let H_s : ℝ := (Finset.univ : Finset (Fin (k₀ - 1))).sup'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j => |iteratedDeriv (j.val + 2) h 0| * s ^ j.val / (j.val.factorial : ℝ))
    c_H * s ^ (k₀ - 2) ≤ H_s ∧ 0 < H_s ∧
      (c_p / 2) * s ^ 2 * H_s ≤ h s ∧ h s ≤ C_poly_hi * s ^ 2 * H_s ∧
      (c_p / 2) * s ^ 2 * H_s ≤ s * deriv h s - h s ∧ s * deriv h s - h s ≤ C_poly_hi * s ^ 2 * H_s := by
  have hc_H : 0 < c_H := by
    have hf : (0 : ℝ) < ((k₀ - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [hc_H_eq]; positivity
  let h : ℝ → ℝ := fun t => -sd Ω (y + t • v)
  have h_conv : ConvexOn ℝ univ h := (tangent_height_convex hΩ hconv hy hvt).2.2
  have h_cd : ∀ t ∈ Icc (0 : ℝ) s, ContDiffAt ℝ ∞ h t := fun t ht => by
    have hsd_t : |sd Ω (y + t • v)| ≤ r_c := by
      refine (abs_sd_le_dist_frontier hΩ hy).trans ?_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hv1,mul_one]
      linarith [ht.2]
    exact ((hcol _ hsd_t).1.comp t (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).neg
  have h0 : h 0 = 0 := by dsimp only [h]; simp [sd_boundary hy]
  have hd0 : deriv h 0 = 0 := by
    have hγd : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      have ha := (hasDerivAt_id (0 : ℝ)).smul_const v; rw [one_smul] at ha; exact ha.const_add y
    have hfd : HasDerivAt h ⟪v, normal Ω y⟫ 0 := by
      have hsd := ((hΩ.2.2.2.2 y hy).differentiableAt (by simp)).hasFDerivAt
      have h1 := ((show HasFDerivAt (sd Ω) (fderiv ℝ (sd Ω) y) (y + (0 : ℝ) • v) by
        simpa using hsd).comp_hasDerivAt 0 hγd).neg
      rwa [← inner_gradient_left,real_inner_comm,← inner_neg_right] at h1
    rw [hfd.deriv,hvt]
  let H_s : ℝ := (Finset.univ : Finset (Fin (k₀ - 1))).sup'
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
    (fun j => |iteratedDeriv (j.val + 2) h 0| * s ^ j.val / (j.val.factorial : ℝ))
  have hHs_lo : c_H * s ^ (k₀ - 2) ≤ H_s := by
    obtain ⟨j₀,hj₀,hj₀_bd⟩ := horder y v hy hv1 hvt
    let j : Fin (k₀ - 1) := ⟨j₀ - 2,by have := hj₀.1; have := hj₀.2; omega⟩
    have hj_eq : j.val + 2 = j₀ := by dsimp only [j]; have := hj₀.1; omega
    have hmem : |iteratedDeriv (j.val + 2) h 0| * s ^ j.val / (j.val.factorial : ℝ) ≤ H_s :=
      Finset.le_sup' (f := fun r : Fin (k₀ - 1) => |iteratedDeriv (r.val + 2) h 0| * s ^ r.val / (r.val.factorial : ℝ))
        (Finset.mem_univ j)
    refine le_trans ?_ hmem
    have hs_pow : s ^ (k₀ - 2) ≤ s ^ j.val :=
      pow_le_pow_of_le_one hs_pos.le hs_le1 (by dsimp only [j]; have := hj₀.2; omega)
    have hfac : (j.val.factorial : ℝ) ≤ ((k₀ - 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by dsimp only [j]; have := hj₀.2; omega)
    have hfac_pos : (0 : ℝ) < (j.val.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [hj_eq,hc_H_eq]
    calc c₀ / ((k₀ - 2).factorial : ℝ) * s ^ (k₀ - 2)
        = (c₀ * s ^ (k₀ - 2)) / ((k₀ - 2).factorial : ℝ) := by ring
      _ ≤ (|iteratedDeriv j₀ h 0| * s ^ j.val) / (j.val.factorial : ℝ) := by
          apply div_le_div₀ (by positivity) (mul_le_mul hj₀_bd hs_pow (by positivity) (abs_nonneg _)) hfac_pos hfac
  have hHs_pos : 0 < H_s := lt_of_lt_of_le (by positivity) hHs_lo
  let a : Fin (k₀ - 1) → ℝ := fun j =>
    iteratedDeriv (j.val + 2) h 0 * s ^ j.val / ((j.val.factorial : ℝ) * H_s)
  have ha_le1 : ∀ j : Fin (k₀ - 1), |a j| ≤ 1 := fun j => by
    dsimp only [a]
    have hfac_pos : (0 : ℝ) < (j.val.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [abs_div,abs_mul,abs_of_pos (pow_pos hs_pos _),abs_of_pos (mul_pos hfac_pos hHs_pos),
      div_le_one (mul_pos hfac_pos hHs_pos),← div_le_iff₀' hfac_pos]
    exact Finset.le_sup' (f := fun r : Fin (k₀ - 1) =>
      |iteratedDeriv (r.val + 2) h 0| * s ^ r.val / (r.val.factorial : ℝ)) (Finset.mem_univ j)
  have ha_eq1 : ∃ j : Fin (k₀ - 1), |a j| = 1 := by
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' (⟨⟨0,by omega⟩,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (k₀ - 1))).Nonempty)
      (fun r : Fin (k₀ - 1) => |iteratedDeriv (r.val + 2) h 0| * s ^ r.val / (r.val.factorial : ℝ))
    refine ⟨j,?_⟩
    dsimp only [a]
    have hfac_pos : (0 : ℝ) < (j.val.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [abs_div,abs_mul,abs_of_pos (pow_pos hs_pos _),abs_of_pos (mul_pos hfac_pos hHs_pos),
      div_eq_one_iff_eq (mul_pos hfac_pos hHs_pos).ne']
    have heq : |iteratedDeriv (j.val + 2) h 0| * s ^ j.val / (j.val.factorial : ℝ) = H_s := hj.symm
    rw [div_eq_iff hfac_pos.ne'] at heq
    linarith
  have hrem : ∀ u ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv 2 h (s * u) / H_s - ∑ j : Fin (k₀ - 1), a j * u ^ j.val| ≤ C_rem * s := by
    intro u hu
    have hcd2 : ∀ t ∈ Icc (0 : ℝ) s, ContDiffAt ℝ ∞ (iteratedDeriv 2 h) t := fun t ht =>
      contDiffAt_iteratedDeriv (h_cd t ht) 2
    have hbd2 : ∀ t ∈ Icc (0 : ℝ) s, |iteratedDeriv ((k₀ - 2) + 1) (iteratedDeriv 2 h) t| ≤ M_c := by
      intro t ht
      rw [← iteratedDeriv_add]
      have hsd_t : |sd Ω (y + t • v)| ≤ r_c := by
        refine (abs_sd_le_dist_frontier hΩ hy).trans ?_
        rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hv1,mul_one]; linarith [ht.2]
      have hder_shift : iteratedDeriv ((k₀ - 2) + 1 + 2) h t =
          iteratedDeriv ((k₀ - 2) + 1 + 2) (fun τ : ℝ => -sd Ω ((y + t • v) + τ • v)) 0 := by
        have hcd_k : ContDiffAt ℝ (((k₀ - 2) + 1 + 2 : ℕ) : WithTop ℕ∞) (fun z => -sd Ω z) (y + t • v) :=
          (hcol _ hsd_t).1.neg.of_le (WithTop.coe_le_coe.mpr le_top)
        have h1 := Slicing.iteratedDeriv_line_eq (x := y) (e := v) ((k₀ - 2) + 1 + 2)
          (fun z => -sd Ω z) t hcd_k
        have h2 := Slicing.iteratedDeriv_line_eq (x := y + t • v) (e := v) ((k₀ - 2) + 1 + 2)
          (fun z => -sd Ω z) 0 (by simpa using hcd_k)
        simp only [zero_smul,add_zero] at h2
        exact h1.trans h2.symm
      rw [hder_shift]
      exact (hcol _ hsd_t).2 ((k₀ - 2) + 1 + 2) (by omega) v hv1
    have hsu : s * u ∈ Icc (0 : ℝ) s := ⟨mul_nonneg hs_pos.le hu.1,by nlinarith [hu.2]⟩
    have htay := taylor_poly_err (by linarith) (k₀ - 2) hcd2 hbd2 (s * u) hsu
    have hsum_eq : ∑ j ∈ Finset.range ((k₀ - 2) + 1),
          iteratedDeriv j (iteratedDeriv 2 h) 0 * (s * u) ^ j / (j.factorial : ℝ) =
        H_s * ∑ j : Fin (k₀ - 1), a j * u ^ j.val := by
      have hlen : (k₀ - 2) + 1 = k₀ - 1 := by omega
      rw [hlen,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [a]
      rw [← iteratedDeriv_add,mul_pow]
      have hfac_ne : (j.val.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp [hfac_ne,hHs_pos.ne']
    rw [hsum_eq] at htay
    have hdiv : |iteratedDeriv 2 h (s * u) / H_s - ∑ j : Fin (k₀ - 1), a j * u ^ j.val| =
        |iteratedDeriv 2 h (s * u) - H_s * ∑ j : Fin (k₀ - 1), a j * u ^ j.val| / H_s := by
      conv_lhs => rw [← mul_div_cancel_left₀ (∑ j : Fin (k₀ - 1), a j * u ^ j.val) hHs_pos.ne']
      rw [← sub_div,abs_div,abs_of_pos hHs_pos]
    rw [hdiv]
    have hpow_u : (s * u) ^ ((k₀ - 2) + 1) ≤ s ^ ((k₀ - 2) + 1) :=
      pow_le_pow_left₀ (mul_nonneg hs_pos.le hu.1) (by nlinarith [hu.2]) _
    calc |iteratedDeriv 2 h (s * u) - H_s * ∑ j : Fin (k₀ - 1), a j * u ^ j.val| / H_s
        ≤ (M_c * (s * u) ^ ((k₀ - 2) + 1)) / H_s := div_le_div_of_nonneg_right htay hHs_pos.le
      _ ≤ (M_c * s ^ ((k₀ - 2) + 1)) / (c_H * s ^ (k₀ - 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow_u (by linarith))
            (by positivity) hHs_lo
      _ = C_rem * s := by
          rw [hC_rem_eq,pow_succ]; field_simp [hc_H.ne',(pow_pos hs_pos _).ne']
  have hcont_h2 : ContinuousOn (fun u : ℝ => iteratedDeriv 2 h (s * u)) (Icc 0 1) := by
    intro u hu
    have h1 : ContDiffAt ℝ ∞ (iteratedDeriv 2 h) (s * u) :=
      contDiffAt_iteratedDeriv (h_cd _ ⟨mul_nonneg hs_pos.le hu.1,by nlinarith [hu.2]⟩) 2
    exact (h1.continuousAt.comp (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hh2_nn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ iteratedDeriv 2 h (s * u) := by
    intro u hu
    by_cases huo : u ∈ Ioo (0 : ℝ) 1
    · exact convexOn_second_deriv_nonneg h_conv h_cd ⟨mul_pos hs_pos huo.1,by nlinarith [huo.2]⟩
    · have hcl : u ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_lt_one.ne]; exact hu
      have hne : (𝓝[Ioo (0 : ℝ) 1] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have htend : Tendsto (fun w : ℝ => iteratedDeriv 2 h (s * w)) (𝓝[Ioo (0 : ℝ) 1] u)
          (𝓝 (iteratedDeriv 2 h (s * u))) :=
        (hcont_h2 u hu).mono Ioo_subset_Icc_self
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun w hw =>
        convexOn_second_deriv_nonneg h_conv h_cd ⟨mul_pos hs_pos hw.1,by nlinarith [hw.2]⟩)
  have hpoly_nn : ∀ u ∈ Icc (0 : ℝ) 1, -δ_p ≤ ∑ j : Fin (k₀ - 1), a j * u ^ j.val := fun u hu => by
    have h1 := (abs_le.mp (hrem u hu)).2
    have h2 : 0 ≤ iteratedDeriv 2 h (s * u) / H_s := div_nonneg (hh2_nn u hu) hHs_pos.le
    linarith
  have hP_eq : ∀ u : ℝ, ∑ j : Fin ((k₀ - 2) + 1), a ⟨j.val,by omega⟩ * u ^ j.val =
      ∑ j : Fin (k₀ - 1), a j * u ^ j.val := fun u =>
    Finset.sum_bij (fun j _ => ⟨j.val,by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.val,by omega⟩,Finset.mem_univ _,rfl⟩) (fun _ _ => rfl)
  obtain ⟨hI₁_lo,hI₂_lo⟩ := hpoly (fun j => a ⟨j.val,by omega⟩)
    (fun j => ha_le1 ⟨j.val,by omega⟩)
    (by obtain ⟨j,hj⟩ := ha_eq1; exact ⟨⟨j.val,by omega⟩,hj⟩)
    (fun u hu => by rw [hP_eq u]; exact hpoly_nn u hu)
  simp_rw [hP_eq] at hI₁_lo hI₂_lo
  obtain ⟨h_id1,h_id2⟩ := second_order_integral_ids hs_pos h_cd h0 hd0
  have hcont_P : Continuous (fun u : ℝ => ∑ j : Fin (k₀ - 1), a j * u ^ j.val) :=
    continuous_sum_finset _ fun j _ => continuous_const.mul (continuous_pow j.val)
  have hint_bounds : ∀ (w : ℝ → ℝ), Continuous w → (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ w u ∧ w u ≤ 1) →
      c_p ≤ (∫ u in (0 : ℝ)..1, w u * ∑ j : Fin (k₀ - 1), a j * u ^ j.val) →
      (c_p / 2) * s ^ 2 * H_s ≤ s ^ 2 * (∫ u in (0 : ℝ)..1, w u * iteratedDeriv 2 h (s * u)) ∧
      s ^ 2 * (∫ u in (0 : ℝ)..1, w u * iteratedDeriv 2 h (s * u)) ≤ C_poly_hi * s ^ 2 * H_s := by
    intro w hw hw01 hIw
    have hint_h : IntervalIntegrable (fun u : ℝ => w u * (iteratedDeriv 2 h (s * u) / H_s)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]
      exact hw.continuousOn.mul (hcont_h2.div_const H_s)
    have hint_P : IntervalIntegrable (fun u : ℝ => w u * ∑ j : Fin (k₀ - 1), a j * u ^ j.val) volume 0 1 :=
      (hw.mul hcont_P).intervalIntegrable 0 1
    have hdiv_int : ∫ u in (0 : ℝ)..1, w u * (iteratedDeriv 2 h (s * u) / H_s) =
        (∫ u in (0 : ℝ)..1, w u * iteratedDeriv 2 h (s * u)) / H_s := by
      have : (fun u : ℝ => w u * (iteratedDeriv 2 h (s * u) / H_s)) =
          fun u : ℝ => (w u * iteratedDeriv 2 h (s * u)) / H_s := funext fun u => by ring
      rw [this,intervalIntegral.integral_div]
    have hlo_int : c_p / 2 ≤ ∫ u in (0 : ℝ)..1, w u * (iteratedDeriv 2 h (s * u) / H_s) := by
      have hsub_le : ∫ u in (0 : ℝ)..1, (w u * ∑ j : Fin (k₀ - 1), a j * u ^ j.val - C_rem * s) ≤
          ∫ u in (0 : ℝ)..1, w u * (iteratedDeriv 2 h (s * u) / H_s) := by
        apply intervalIntegral.integral_mono_on zero_le_one (hint_P.sub intervalIntegrable_const) hint_h
        intro u hu
        have h1 := (abs_le.mp (hrem u hu)).1
        have h2 := mul_le_mul_of_nonneg_left h1 (hw01 u hu).1
        have hCrem_nn : 0 ≤ C_rem := by rw [hC_rem_eq]; positivity
        have h3 : w u * (C_rem * s) ≤ C_rem * s :=
          mul_le_of_le_one_left (mul_nonneg hCrem_nn hs_pos.le) (hw01 u hu).2
        linarith
      rw [intervalIntegral.integral_sub hint_P intervalIntegrable_const,
        intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at hsub_le
      linarith
    have hhi_int : ∫ u in (0 : ℝ)..1, w u * (iteratedDeriv 2 h (s * u) / H_s) ≤ C_poly_hi := by
      have hle_const : ∫ u in (0 : ℝ)..1, w u * (iteratedDeriv 2 h (s * u) / H_s) ≤
          ∫ _u in (0 : ℝ)..1, C_poly_hi := by
        apply intervalIntegral.integral_mono_on zero_le_one hint_h intervalIntegrable_const
        intro u hu
        have h1 := (abs_le.mp (hrem u hu)).2
        have hP_le : ∑ j : Fin (k₀ - 1), a j * u ^ j.val ≤ ((k₀ - 1 : ℕ) : ℝ) := by
          calc ∑ j : Fin (k₀ - 1), a j * u ^ j.val
              ≤ ∑ j : Fin (k₀ - 1), |a j * u ^ j.val| := Finset.sum_le_sum fun j _ => le_abs_self _
            _ ≤ ∑ _j : Fin (k₀ - 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                  rw [abs_mul,abs_of_nonneg (pow_nonneg hu.1 _)]
                  calc |a j| * u ^ j.val ≤ 1 * 1 :=
                        mul_le_mul (ha_le1 j) (pow_le_one₀ hu.1 hu.2) (pow_nonneg hu.1 _) zero_le_one
                    _ = 1 := one_mul 1
            _ = ((k₀ - 1 : ℕ) : ℝ) := by simp
        have hval_le : iteratedDeriv 2 h (s * u) / H_s ≤ C_poly_hi := by
          rw [hC_poly_eq]; linarith
        have hnn : 0 ≤ iteratedDeriv 2 h (s * u) / H_s := div_nonneg (hh2_nn u hu) hHs_pos.le
        exact (mul_le_of_le_one_left hnn (hw01 u hu).2).trans hval_le
      simpa using hle_const
    rw [hdiv_int,le_div_iff₀ hHs_pos] at hlo_int
    rw [hdiv_int,div_le_iff₀ hHs_pos] at hhi_int
    refine ⟨?_,?_⟩
    · have := mul_le_mul_of_nonneg_left hlo_int (sq_nonneg s); linarith
    · have := mul_le_mul_of_nonneg_left hhi_int (sq_nonneg s); linarith
  obtain ⟨hh_lo,hh_hi⟩ := hint_bounds (fun u => 1 - u) (continuous_const.sub continuous_id)
    (fun u hu => ⟨sub_nonneg.mpr hu.2,by linarith [hu.1]⟩) hI₁_lo
  obtain ⟨hsh_lo,hsh_hi⟩ := hint_bounds (fun u => u) continuous_id (fun u hu => hu) hI₂_lo
  rw [← h_id1] at hh_lo hh_hi
  rw [← h_id2] at hsh_lo hsh_hi
  exact ⟨hHs_lo,hHs_pos,hh_lo,hh_hi,hsh_lo,hsh_hi⟩

/-- Main Section 15.1 theorem (`eq:chord`): comparable chord incidences and power-law chord length bounds. -/
theorem chord_comparable_bounds {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    ∃ (k₀ : ℕ) (c₁ C₁ c₂ C₂ : ℝ),
      2 ≤ k₀ ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ (y u : V d), y ∈ frontier Ω → ‖u‖ = 1 → ⟪u, normal Ω y⟫ < 0 →
        let α := -⟪u, normal Ω y⟫
        let ℓ := chordLen Ω y u
        let α' := ⟪u, normal Ω (y + ℓ • u)⟫
        c₁ * α ≤ ℓ ∧ ℓ ≤ C₁ * α ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹) ∧
        c₂ * α ≤ α' ∧ α' ≤ C₂ * α := by
  obtain ⟨k₀,c₀,hk₀,hc₀,horder⟩ := uniform_contact_order hΩ hconv hana
  obtain ⟨r_c,M_c,hr_c,hM_c,hcol⟩ := uniform_collar_deriv_bound hΩ hana (k₀ + 2)
  obtain ⟨c_p,δ_p,hc_p,hδ_p,hpoly⟩ := nonneg_poly_integrals (k₀ - 2)
  obtain ⟨RΩ,hRΩ⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let D : ℝ := max 1 (2 * RΩ)
  have hD_diam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := fun x hx y hy => by
    have hcl : closure Ω ⊆ closedBall (0 : V d) RΩ := closure_minimal hRΩ isClosed_closedBall
    have h1 : ‖x‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hx
    have h2 : ‖y‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hy
    exact (norm_sub_le x y).trans (by dsimp only [D]; linarith [le_max_right (1 : ℝ) (2 * RΩ)])
  let c_H : ℝ := c₀ / ((k₀ - 2).factorial : ℝ)
  have hc_H : 0 < c_H := by
    have hf : (0 : ℝ) < ((k₀ - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    dsimp only [c_H]; positivity
  let C_rem : ℝ := M_c / c_H
  have hC_rem : 0 < C_rem := by dsimp only [C_rem]; positivity
  let C_poly_hi : ℝ := ((k₀ - 1 : ℕ) : ℝ) + 1
  have hC_poly_hi : 1 ≤ C_poly_hi := by
    have : (1 : ℝ) ≤ ((k₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k₀ - 1 by omega)
    dsimp only [C_poly_hi]; linarith
  let C_err : ℝ := 8 * M_c
  let δ₀ : ℝ := min 1 (min (r_c / 4) (min (1 / (4 * M_c))
    (min (δ_p / (2 * C_rem)) (min (c_p / (8 * C_rem)) (min (1 / C_rem) (c_p / (8 * C_err * C_poly_hi)))))))
  have hδ₀ : 0 < δ₀ := by
    have h1 : 0 < C_err := by dsimp only [C_err]; positivity
    dsimp only [δ₀]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  obtain ⟨c_big,hc_big,hbig⟩ := large_chord_incidence_lower hΩ hconv hana hδ₀
  let c₁ : ℝ := min (1 / (4 * M_c)) δ₀
  let C₁ : ℝ := max (D * c_big⁻¹) (2 * (8 / (c_p * c_H)) ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹))
  let c₂ : ℝ := min c_big (c_p / (16 * C_poly_hi))
  let C₂ : ℝ := max c_big⁻¹ (16 * C_poly_hi / c_p)
  have hc₁ : 0 < c₁ := lt_min (by positivity) hδ₀
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hc₂ : 0 < c₂ := lt_min hc_big (by positivity)
  have hC₂ : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨k₀,c₁,C₁,c₂,C₂,hk₀,hc₁,hC₁,hc₂,hC₂,fun y u hy hu hin => ?_⟩
  dsimp only
  let α : ℝ := -⟪u, normal Ω y⟫
  let ℓ : ℝ := chordLen Ω y u
  let y' : V d := y + ℓ • u
  let α' : ℝ := ⟪u, normal Ω y'⟫
  have hsp := chordLen_spec hΩ hconv hy hu hin
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    have h1 := abs_real_inner_le_norm u (normal Ω y)
    rw [hu,normal_norm hΩ hy,mul_one] at h1
    linarith [(abs_le.mp h1).1]
  have hα'_pos : 0 < α' := hsp.2.2.2.2
  have hα'_le1 : α' ≤ 1 := by
    dsimp only [α']
    have h1 := abs_real_inner_le_norm u (normal Ω y')
    rw [hu,normal_norm hΩ hsp.2.1,mul_one] at h1
    exact (le_abs_self _).trans h1
  have hℓ_pos : 0 < ℓ := hsp.1
  have hℓ_leD : ℓ ≤ D := by
    have hnorm : ‖y' - y‖ = ℓ := by
      dsimp only [y']; rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hℓ_pos,hu,mul_one]
    rw [← hnorm]; exact hD_diam y' hsp.2.1.1 y hy.1
  by_cases hℓ_big : δ₀ ≤ ℓ
  · obtain ⟨hαb,hα'b⟩ := hbig y u hy hu hin hℓ_big
    have hα_pow : α ≤ α ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹) := by
      have hexp : (((k₀ - 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k₀ - 1 by omega))
      calc α = α ^ (1 : ℝ) := (Real.rpow_one α).symm
        _ ≤ α ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow_of_exponent_ge hα_pos hα_le1 hexp
    refine ⟨?_,?_,?_,?_⟩
    · have h1 : c₁ ≤ δ₀ := min_le_right _ _
      calc c₁ * α ≤ δ₀ * 1 := mul_le_mul h1 hα_le1 hα_pos.le hδ₀.le
        _ = δ₀ := mul_one _
        _ ≤ ℓ := hℓ_big
    · have h1 : D * c_big⁻¹ ≤ C₁ := le_max_left _ _
      have h2 : 1 ≤ c_big⁻¹ * α := by
        rw [inv_mul_eq_div,one_le_div hc_big]; exact hαb
      calc ℓ ≤ D := hℓ_leD
        _ ≤ D * (c_big⁻¹ * α) := le_mul_of_one_le_right (by dsimp only [D]; positivity) h2
        _ = (D * c_big⁻¹) * α := by ring
        _ ≤ C₁ * α ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹) := mul_le_mul h1 hα_pow hα_pos.le hC₁.le
    · calc c₂ * α ≤ c_big * 1 := mul_le_mul (min_le_left _ _) hα_le1 hα_pos.le hc_big.le
        _ = c_big := mul_one _
        _ ≤ α' := hα'b
    · have h1 : c_big⁻¹ ≤ C₂ := le_max_left _ _
      have h2 : 1 ≤ c_big⁻¹ * α := by rw [inv_mul_eq_div,one_le_div hc_big]; exact hαb
      calc α' ≤ 1 := hα'_le1
        _ ≤ c_big⁻¹ * α := h2
        _ ≤ C₂ * α := mul_le_mul_of_nonneg_right h1 hα_pos.le
  · have hℓ_lt : ℓ < δ₀ := lt_of_not_ge hℓ_big
    have hℓ_le1 : ℓ ≤ 1 := hℓ_lt.le.trans (min_le_left _ _)
    have hℓ_rc : ℓ ≤ r_c / 4 := hℓ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hℓ_Mc : ℓ ≤ 1 / (4 * M_c) :=
      hℓ_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hα_small : α + α' ≤ M_c * ℓ := by
      let γ : ℝ → V d := fun t => y + t • (y' - y)
      have hseg_sd : ∀ t ∈ Icc (0 : ℝ) 1, |sd Ω (γ t)| ≤ r_c := fun t ht => by
        refine (abs_sd_le_dist_frontier hΩ hy).trans ?_
        have hyn : ‖y' - y‖ = ℓ := by
          dsimp only [y']; rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hℓ_pos,hu,mul_one]
        rw [show γ t - y = t • (y' - y) by dsimp only [γ]; module,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg ht.1,hyn]
        nlinarith [ht.2]
      have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun τ => gradient (sd Ω) (γ τ))
            (fderiv ℝ (gradient (sd Ω)) (γ t) (y' - y)) (Icc 0 1) t := fun t ht => by
        have hs := (hcol (γ t) (hseg_sd t ht)).1
        have hgs : ContDiffAt ℝ ∞ (gradient (sd Ω)) (γ t) :=
          (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp (γ t) (hs.fderiv_right (by simp))
        have hγd : HasDerivAt γ (y' - y) t := by
          have h1 := (hasDerivAt_id t).smul_const (y' - y); rw [one_smul] at h1; exact h1.const_add y
        exact ((hgs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγd).hasDerivWithinAt
      have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (gradient (sd Ω)) (γ t) (y' - y)‖ ≤ M_c * ‖y' - y‖ :=
        fun t ht => ((fderiv ℝ (gradient (sd Ω)) (γ t)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hcol (γ t) (hseg_sd t ht)).2.1 (norm_nonneg _))
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd (convex_Icc 0 1)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hyn : ‖y' - y‖ = ℓ := by
        dsimp only [y']; rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hℓ_pos,hu,mul_one]
      have hlip : ‖normal Ω y' - normal Ω y‖ ≤ M_c * ℓ := by
        rw [show normal Ω y' - normal Ω y = -(gradient (sd Ω) y' - gradient (sd Ω) y) by simp only [normal]; module,
          norm_neg]
        simpa [γ,hyn] using hmvt
      have h2 := abs_real_inner_le_norm u (normal Ω y' - normal Ω y)
      rw [inner_sub_right,hu,one_mul] at h2
      have : α + α' = ⟪u, normal Ω y'⟫ - ⟪u, normal Ω y⟫ := by dsimp only [α,α']; ring
      linarith [(le_abs_self _).trans (h2.trans hlip)]
    have hα_le_quarter : α ≤ 1 / 4 := by
      have h1 : M_c * ℓ ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hℓ_Mc (by positivity : 0 ≤ M_c)
        have hMc_ne : M_c ≠ 0 := by linarith
        rwa [show M_c * (1 / (4 * M_c)) = 1 / 4 by field_simp [hMc_ne]] at this
      linarith
    let u_tang : V d := u + α • normal Ω y
    have hu_tang_orth : ⟪u_tang, normal Ω y⟫ = 0 := by
      dsimp only [u_tang,α]
      rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,normal_norm hΩ hy,
        one_pow,mul_one]; ring
    have hu_tang_sq : ‖u_tang‖ ^ 2 = 1 - α ^ 2 := by
      dsimp only [u_tang]
      rw [norm_add_sq_real,hu,one_pow,norm_smul,Real.norm_eq_abs,abs_of_pos hα_pos,
        normal_norm hΩ hy,mul_one,real_inner_smul_right]
      have : ⟪u, normal Ω y⟫ = -α := by dsimp only [α]; ring
      rw [this]; ring
    have hu_tang_ge : 1 / 2 ≤ ‖u_tang‖ := by nlinarith [norm_nonneg u_tang]
    have hu_tang_le : ‖u_tang‖ ≤ 1 := by nlinarith [norm_nonneg u_tang]
    let v : V d := ‖u_tang‖⁻¹ • u_tang
    have hv1 : ‖v‖ = 1 := by
      dsimp only [v]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith)]
    have hvt : ⟪v, normal Ω y⟫ = 0 := by dsimp only [v]; rw [real_inner_smul_left,hu_tang_orth,mul_zero]
    let s : ℝ := ℓ * ‖u_tang‖
    have hs_pos : 0 < s := mul_pos hℓ_pos (by linarith)
    have hs_ge : ℓ / 2 ≤ s := by dsimp only [s]; nlinarith
    have hs_le : s ≤ ℓ := by dsimp only [s]; nlinarith
    have hy'_decomp : y' = (y + s • v) - (ℓ * α) • normal Ω y := by
      dsimp only [y',s,v,u_tang]
      have hne : ‖u_tang‖ ≠ 0 := by linarith
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ hne,mul_one]; module
    obtain ⟨hhs_err,hhs_2,hα'_cmp⟩ := small_chord_height_and_slope hΩ hM_c
      (fun x hx => ⟨(hcol x hx).1,(hcol x hx).2.1⟩)
      hy hsp.2.1 hu hv1 hα_pos hα_le1 hℓ_pos hs_pos hs_le hℓ_rc hℓ_Mc rfl rfl hy'_decomp
    have hCs_δ : C_rem * s ≤ δ_p := by
      have h1 : δ₀ ≤ δ_p / (2 * C_rem) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : s ≤ δ_p / (2 * C_rem) := hs_le.trans (hℓ_lt.le.trans h1)
      have h3 := mul_le_mul_of_nonneg_left h2 hC_rem.le
      have hrhs : C_rem * (δ_p / (2 * C_rem)) = δ_p / 2 := by field_simp [hC_rem.ne']
      linarith
    have hCs_cp : C_rem * s ≤ c_p / 4 := by
      have h1 : δ₀ ≤ c_p / (8 * C_rem) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      have h2 : s ≤ c_p / (8 * C_rem) := hs_le.trans (hℓ_lt.le.trans h1)
      have h3 := mul_le_mul_of_nonneg_left h2 hC_rem.le
      have hrhs : C_rem * (c_p / (8 * C_rem)) = c_p / 8 := by field_simp [hC_rem.ne']
      linarith
    have hCs_1 : C_rem * s ≤ 1 := by
      have h1 : δ₀ ≤ 1 / C_rem :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have h2 : s ≤ 1 / C_rem := hs_le.trans (hℓ_lt.le.trans h1)
      have h3 := mul_le_mul_of_nonneg_left h2 hC_rem.le
      have hrhs : C_rem * (1 / C_rem) = 1 := by field_simp [hC_rem.ne']
      linarith
    let H_s : ℝ := (Finset.univ : Finset (Fin (k₀ - 1))).sup'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j => |iteratedDeriv (j.val + 2) (fun t : ℝ => -sd Ω (y + t • v)) 0| * s ^ j.val / (j.val.factorial : ℝ))
    obtain ⟨hHs_lo,hHs_pos,hh_lo,hh_hi,hsh_lo,hsh_hi⟩ :=
      small_chord_poly_estimates hΩ hconv hk₀ hc₀ hM_c hc_p rfl rfl rfl horder
        (fun x hx => ⟨(hcol x hx).1,(hcol x hx).2.2.2⟩) hpoly hy hv1 hvt
        hs_pos (hs_le.trans hℓ_le1) (by linarith) hCs_δ hCs_cp hCs_1
    let h : ℝ → ℝ := fun t => -sd Ω (y + t • v)
    have hhs_pos : 0 < h s := by linarith [mul_pos hℓ_pos hα_pos,hhs_2]
    have herr_small : C_err * ℓ * h s ≤ (c_p / 4) * s ^ 2 * H_s := by
      have h1 : δ₀ ≤ c_p / (8 * C_err * C_poly_hi) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      have h2 : C_err * ℓ * C_poly_hi ≤ c_p / 8 := by
        have hposC : 0 < C_err * C_poly_hi := by dsimp only [C_err]; positivity
        have h3 := mul_le_mul_of_nonneg_left (hℓ_lt.le.trans h1) hposC.le
        have hrhs : C_err * C_poly_hi * (c_p / (8 * C_err * C_poly_hi)) = c_p / 8 := by
          field_simp [show C_err ≠ 0 by dsimp only [C_err]; positivity,show C_poly_hi ≠ 0 by linarith]
        linarith
      calc C_err * ℓ * h s ≤ C_err * ℓ * (C_poly_hi * s ^ 2 * H_s) :=
            mul_le_mul_of_nonneg_left hh_hi (by dsimp only [C_err]; positivity)
        _ = (C_err * ℓ * C_poly_hi) * (s ^ 2 * H_s) := by ring
        _ ≤ (c_p / 4) * (s ^ 2 * H_s) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (c_p / 4) * s ^ 2 * H_s := by ring
    have hhs_abs_err : |h s - ℓ * α| ≤ C_err * ℓ * h s := by
      have hpos_m : 0 ≤ M_c * ℓ * h s := by positivity
      calc |h s - ℓ * α| ≤ 2 * M_c * ℓ * (ℓ * α) := hhs_err
        _ ≤ 2 * M_c * ℓ * (2 * h s) := mul_le_mul_of_nonneg_left hhs_2 (by positivity)
        _ ≤ C_err * ℓ * h s := by dsimp only [C_err]; linarith only [hpos_m]
    have hcp_le_poly : (c_p / 4) * s ^ 2 * H_s ≤ C_poly_hi * s ^ 2 * H_s := by
      have h0 : (c_p / 2) * s ^ 2 * H_s ≤ C_poly_hi * s ^ 2 * H_s := hh_lo.trans hh_hi
      have hpos' : 0 ≤ (c_p / 4) * s ^ 2 * H_s := by positivity
      linarith only [h0,hpos']
    have hℓα_lo : (c_p / 4) * s ^ 2 * H_s ≤ ℓ * α :=
      by linarith only [(abs_le.mp hhs_abs_err).2,hh_lo,herr_small]
    have hℓα_hi : ℓ * α ≤ 2 * C_poly_hi * s ^ 2 * H_s :=
      by linarith only [(abs_le.mp hhs_abs_err).1,hh_hi,herr_small,hcp_le_poly]
    have hℓα'_lo : (c_p / 4) * s ^ 2 * H_s ≤ ℓ * α' := by
      have h1 : |ℓ * α' - (s * deriv h s - h s)| ≤ C_err * ℓ * h s := hα'_cmp
      linarith only [(abs_le.mp h1).1,hsh_lo,herr_small]
    have hℓα'_hi : ℓ * α' ≤ 2 * C_poly_hi * s ^ 2 * H_s := by
      have h1 : |ℓ * α' - (s * deriv h s - h s)| ≤ C_err * ℓ * h s := hα'_cmp
      linarith only [(abs_le.mp h1).2,hsh_hi,herr_small,hcp_le_poly]
    refine ⟨?_,?_,?_,?_⟩
    · have hc1_le : c₁ ≤ 1 / (4 * M_c) := min_le_left _ _
      have hα_le_M : α ≤ M_c * ℓ := by linarith only [hα_small,hα'_pos]
      have h1 : 1 / (4 * M_c) * α ≤ ℓ := by
        have hMc_ne : M_c ≠ 0 := by linarith only [hM_c]
        have hmul := mul_le_mul_of_nonneg_left hα_le_M (by positivity : 0 ≤ 1 / (4 * M_c))
        have hrhs : 1 / (4 * M_c) * (M_c * ℓ) = ℓ / 4 := by field_simp [hMc_ne]
        linarith only [hmul,hrhs,hℓ_pos]
      exact (mul_le_mul_of_nonneg_right hc1_le hα_pos.le).trans h1
    · have hpow_s : s ^ (k₀ - 1) ≤ (8 / (c_p * c_H)) * α := by
        have h1 : (c_p * c_H / 4) * s ^ k₀ ≤ ℓ * α := by
          have hexp : 2 + (k₀ - 2) = k₀ := by omega
          have hpow_k : s ^ k₀ = s ^ 2 * s ^ (k₀ - 2) := by rw [← pow_add,hexp]
          calc (c_p * c_H / 4) * s ^ k₀
              = (c_p / 4) * s ^ 2 * (c_H * s ^ (k₀ - 2)) := by rw [hpow_k]; ring
            _ ≤ (c_p / 4) * s ^ 2 * H_s := mul_le_mul_of_nonneg_left hHs_lo (by positivity)
            _ ≤ ℓ * α := hℓα_lo
        have h2 : ℓ * α ≤ 2 * s * α := by
          have := mul_le_mul_of_nonneg_right (show ℓ ≤ 2 * s by linarith only [hs_ge]) hα_pos.le
          linarith only [this]
        have h3 : s * ((c_p * c_H / 4) * s ^ (k₀ - 1)) ≤ s * (2 * α) := by
          have hexp : s * s ^ (k₀ - 1) = s ^ k₀ := by
            rw [← pow_succ',show (k₀ - 1) + 1 = k₀ by omega]
          have : s * ((c_p * c_H / 4) * s ^ (k₀ - 1)) = (c_p * c_H / 4) * s ^ k₀ := by
            rw [← hexp]; ring
          linarith only [this,h1,h2]
        have h4 : (c_p * c_H / 4) * s ^ (k₀ - 1) ≤ 2 * α := le_of_mul_le_mul_left h3 hs_pos
        have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 / (c_p * c_H))
        have hne : c_p * c_H ≠ 0 := by positivity
        have hlhs : 4 / (c_p * c_H) * ((c_p * c_H / 4) * s ^ (k₀ - 1)) = s ^ (k₀ - 1) := by
          field_simp [hne]
        have hrhs : 4 / (c_p * c_H) * (2 * α) = (8 / (c_p * c_H)) * α := by ring
        linarith only [hmul,hlhs,hrhs]
      have hexp_pos : (0 : ℝ) < ((k₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k₀ - 1 by omega)
      have hrpow := Real.rpow_le_rpow (by positivity) hpow_s (inv_nonneg.mpr hexp_pos.le)
      rw [← Real.rpow_natCast,← Real.rpow_mul hs_pos.le,mul_inv_cancel₀ hexp_pos.ne',Real.rpow_one,
        Real.mul_rpow (by positivity) hα_pos.le] at hrpow
      have hC1_ge : 2 * (8 / (c_p * c_H)) ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹) ≤ C₁ := le_max_right _ _
      calc ℓ ≤ 2 * s := by linarith only [hs_ge]
        _ ≤ 2 * ((8 / (c_p * c_H)) ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹) * α ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hrpow (by norm_num)
        _ = (2 * (8 / (c_p * c_H)) ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹)) * α ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹) := by ring
        _ ≤ C₁ * α ^ (((k₀ - 1 : ℕ) : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hC1_ge (by positivity)
    · have h1 : ℓ * ((c_p / (8 * C_poly_hi)) * α) ≤ ℓ * α' := by
        have hmul := mul_le_mul_of_nonneg_left hℓα_hi (by positivity : 0 ≤ c_p / (8 * C_poly_hi))
        have hne : C_poly_hi ≠ 0 := by linarith only [hC_poly_hi]
        have hrhs : c_p / (8 * C_poly_hi) * (2 * C_poly_hi * s ^ 2 * H_s) = (c_p / 4) * s ^ 2 * H_s := by
          field_simp [hne]; ring
        have hcomm : ℓ * ((c_p / (8 * C_poly_hi)) * α) = (c_p / (8 * C_poly_hi)) * (ℓ * α) := by ring
        linarith only [hmul,hrhs,hℓα'_lo,hcomm]
      have h2 : (c_p / (8 * C_poly_hi)) * α ≤ α' := le_of_mul_le_mul_left h1 hℓ_pos
      have h3 : c₂ ≤ c_p / (8 * C_poly_hi) :=
        (min_le_right _ _).trans (by
          apply div_le_div_of_nonneg_left hc_p.le (by positivity) (by linarith only [hC_poly_hi]))
      exact (mul_le_mul_of_nonneg_right h3 hα_pos.le).trans h2
    · have h1 : ℓ * α' ≤ ℓ * ((8 * C_poly_hi / c_p) * α) := by
        have hmul := mul_le_mul_of_nonneg_left hℓα_lo (by positivity : 0 ≤ 8 * C_poly_hi / c_p)
        have hlhs : 8 * C_poly_hi / c_p * ((c_p / 4) * s ^ 2 * H_s) = 2 * C_poly_hi * s ^ 2 * H_s := by
          field_simp [hc_p.ne']; ring
        have hcomm : ℓ * ((8 * C_poly_hi / c_p) * α) = (8 * C_poly_hi / c_p) * (ℓ * α) := by ring
        linarith only [hmul,hlhs,hℓα'_hi,hcomm]
      have h2 : α' ≤ (8 * C_poly_hi / c_p) * α := le_of_mul_le_mul_left h1 hℓ_pos
      have h3 : 8 * C_poly_hi / c_p ≤ C₂ :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [hC_poly_hi]) hc_p.le) (le_max_right _ _)
      exact h2.trans (mul_le_mul_of_nonneg_right h3 hα_pos.le)

private lemma iteratedDeriv_comp_neg_zero (n : ℕ) :
    ∀ f : ℝ → ℝ, iteratedDeriv n (fun t : ℝ => f (-t)) 0 = (-1 : ℝ) ^ n * iteratedDeriv n f 0 := by
  induction n with
  | zero =>
    intro f
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro f
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hderiv : deriv (fun t : ℝ => f (-t)) = fun t => -(deriv f (-t)) := by
      funext t
      simpa using (deriv_comp_neg f t)
    rw [hderiv]
    have hneg : iteratedDeriv n (fun t => -(deriv f (-t))) 0 =
        -iteratedDeriv n (fun t => deriv f (-t)) 0 := by
      have : (fun t => -(deriv f (-t))) = -fun t => deriv f (-t) := rfl
      rw [this, iteratedDeriv_neg]
    rw [hneg, ih (deriv f), pow_succ]
    ring

private lemma chordScale_symm {d : ℕ} (Ω : Set (V d)) {k₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (y v : V d) (s : ℝ) :
    (Finset.univ : Finset (Fin (k₀ - 1))).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j => |iteratedDeriv (j.val + 2) (fun t : ℝ => -sd Ω (y + t • (-v))) 0| * s ^ j.val / (j.val.factorial : ℝ)) =
    (Finset.univ : Finset (Fin (k₀ - 1))).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j => |iteratedDeriv (j.val + 2) (fun t : ℝ => -sd Ω (y + t • v)) 0| * s ^ j.val / (j.val.factorial : ℝ)) := by
  congr 1
  funext j
  have heq : (fun t : ℝ => -sd Ω (y + t • (-v))) = fun t : ℝ => (fun τ => -sd Ω (y + τ • v)) (-t) := by
    funext t; simp [smul_neg, neg_smul]
  rw [heq, iteratedDeriv_comp_neg_zero (j.val + 2) (fun τ => -sd Ω (y + τ • v)),
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma chordScale_mono {d : ℕ} (Ω : Set (V d)) {k₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (y v : V d) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) :
    (Finset.univ : Finset (Fin (k₀ - 1))).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j => |iteratedDeriv (j.val + 2) (fun t : ℝ => -sd Ω (y + t • v)) 0| * s₁ ^ j.val / (j.val.factorial : ℝ)) ≤
    (Finset.univ : Finset (Fin (k₀ - 1))).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j => |iteratedDeriv (j.val + 2) (fun t : ℝ => -sd Ω (y + t • v)) 0| * s₂ ^ j.val / (j.val.factorial : ℝ)) := by
  apply Finset.sup'_le
  intro j _
  refine le_trans ?_ (Finset.le_sup' (f := fun r : Fin (k₀ - 1) =>
    |iteratedDeriv (r.val + 2) (fun t : ℝ => -sd Ω (y + t • v)) 0| * s₂ ^ r.val / (r.val.factorial : ℝ))
    (Finset.mem_univ j))
  gcongr

private lemma iteratedDeriv_two_height_eq_shape {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {y v : V d} (hy : y ∈ frontier Ω) :
    iteratedDeriv 2 (fun t : ℝ => -sd Ω (y + t • v)) 0 = shape Ω y v := by
  have hsd_cd : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy
  have hsd_ev : ∀ᶠ x in 𝓝 y, ContDiffAt ℝ 2 (sd Ω) x :=
    (hsd_cd.of_le (m := (2 : ℕ)) (by simp)).eventually (by simp)
  have hline_cont : ContinuousAt (fun t : ℝ => y + t • v) 0 := by fun_prop
  have hline_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (sd Ω) (y + t • v) :=
    hline_cont.eventually (by simpa using hsd_ev)
  have hderiv_ev : deriv (fun t : ℝ => -sd Ω (y + t • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ⟪v, normal Ω (y + t • v)⟫ := by
    filter_upwards [hline_ev] with t ht
    have hγ : HasDerivAt (fun τ : ℝ => y + τ • v) v t := by
      have h1 := (hasDerivAt_id t).smul_const v; rw [one_smul] at h1; exact h1.const_add y
    have hfd : HasDerivAt (fun τ : ℝ => -sd Ω (y + τ • v)) ⟪v, normal Ω (y + t • v)⟫ t := by
      have h1 := ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ).neg
      rwa [← inner_gradient_left, real_inner_comm, ← inner_neg_right] at h1
    exact hfd.deriv
  have hnorm_cd : ContDiffAt ℝ ∞ (normal Ω) y := by
    have h1 : normal Ω = fun x => -gradient (sd Ω) x := funext fun _ => rfl
    rw [h1]
    exact ((InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp y
      (hsd_cd.fderiv_right (by simp))).neg
  have hγ0 : HasDerivAt (fun τ : ℝ => y + τ • v) v 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const v; rw [one_smul] at h1; exact h1.const_add y
  have hnd : HasDerivAt (normal Ω ∘ fun τ : ℝ => y + τ • v) (fderiv ℝ (normal Ω) y v) 0 := by
    have h1 : HasFDerivAt (normal Ω) (fderiv ℝ (normal Ω) y) (y + (0 : ℝ) • v) := by
      simpa using (hnorm_cd.differentiableAt (by simp)).hasFDerivAt
    exact h1.comp_hasDerivAt 0 hγ0
  have hinner_d : HasDerivAt (fun t : ℝ => ⟪v, normal Ω (y + t • v)⟫)
      ⟪v, fderiv ℝ (normal Ω) y v⟫ 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) v).inner ℝ hnd
    simpa [Function.comp_def, inner_zero_left] using h1
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hinner_d.deriv,
    real_inner_comm, shape]

private lemma chordLen_reverse {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {y u : V d} (hy : y ∈ frontier Ω) (hu : ‖u‖ = 1) (hin : ⟪u, normal Ω y⟫ < 0) :
    let ℓ := chordLen Ω y u
    let y' := y + ℓ • u
    chordLen Ω y' (-u) = ℓ := by
  have hsp := chordLen_spec hΩ hconv hy hu hin
  refine chordLen_eq_of_hit hΩ hconv hsp.2.1 (by rw [norm_neg]; exact hu)
    (by rw [inner_neg_left]; linarith [hsp.2.2.2.2]) hsp.1 ?_
  have heq : (y + chordLen Ω y u • u) + chordLen Ω y u • (-u) = y := by module
  rwa [heq]

private lemma small_chord_incidence_scale {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) {k₀ : ℕ} {c₀ r_c M_c c_p δ_p c_H C_rem C_poly_hi C_err δ₀ : ℝ}
    (hk₀ : 2 ≤ k₀) (hc₀ : 0 < c₀) (hM_c : 1 ≤ M_c) (hc_p : 0 < c_p) (hδ_p : 0 < δ_p)
    (hc_H_eq : c_H = c₀ / ((k₀ - 2).factorial : ℝ)) (hC_rem_eq : C_rem = M_c / c_H)
    (hC_poly_eq : C_poly_hi = ((k₀ - 1 : ℕ) : ℝ) + 1) (hC_err_eq : C_err = 8 * M_c)
    (hδ₀_1 : δ₀ ≤ 1) (hδ₀_rc : δ₀ ≤ r_c / 4) (hδ₀_Mc : δ₀ ≤ 1 / (4 * M_c))
    (hδ₀_δp : δ₀ ≤ δ_p / (2 * C_rem)) (hδ₀_cp : δ₀ ≤ c_p / (8 * C_rem))
    (hδ₀_C1 : δ₀ ≤ 1 / C_rem) (hδ₀_err : δ₀ ≤ c_p / (8 * C_err * C_poly_hi))
    (horder : ∀ (y v : V d), y ∈ frontier Ω → ‖v‖ = 1 → ⟪v, normal Ω y⟫ = 0 →
      ∃ j ∈ Icc 2 k₀, c₀ ≤ |iteratedDeriv j (fun t : ℝ => -sd Ω (y + t • v)) 0|)
    (hcol : ∀ x : V d, |sd Ω x| ≤ r_c → ContDiffAt ℝ ∞ (sd Ω) x ∧
      ‖fderiv ℝ (gradient (sd Ω)) x‖ ≤ M_c ∧
      (∀ y : V d, |sd Ω y| ≤ r_c → ‖gradient (sd Ω) x‖ ≠ 0) ∧
      ∀ k ≤ k₀ + 2, ∀ v : V d, ‖v‖ = 1 → |iteratedDeriv k (fun t : ℝ => -sd Ω (x + t • v)) 0| ≤ M_c)
    (hpoly : ∀ a : Fin (k₀ - 2 + 1) → ℝ, (∀ j, |a j| ≤ 1) → (∃ j, |a j| = 1) →
      (∀ u ∈ Icc (0 : ℝ) 1, -δ_p ≤ ∑ j : Fin (k₀ - 2 + 1), a j * u ^ j.val) →
      c_p ≤ (∫ u in (0 : ℝ)..1, (1 - u) * ∑ j : Fin (k₀ - 2 + 1), a j * u ^ j.val) ∧
      c_p ≤ (∫ u in (0 : ℝ)..1, u * ∑ j : Fin (k₀ - 2 + 1), a j * u ^ j.val))
    {z w : V d} (hz : z ∈ frontier Ω) (hw : ‖w‖ = 1) (hin : ⟪w, normal Ω z⟫ < 0)
    (hℓ_lt : chordLen Ω z w < δ₀) :
    let ℓ := chordLen Ω z w
    let α := -⟪w, normal Ω z⟫
    let w_t := tang (normal Ω z) w
    let s := ℓ * ‖w_t‖
    0 < ‖w_t‖ ∧ ℓ / 2 ≤ s ∧ s ≤ ℓ ∧
    let e := ‖w_t‖⁻¹ • w_t
    let H_s := (Finset.univ : Finset (Fin (k₀ - 1))).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j => |iteratedDeriv (j.val + 2) (fun t : ℝ => -sd Ω (z + t • e)) 0| * s ^ j.val / (j.val.factorial : ℝ))
    (c_p / 8) * s * H_s ≤ α ∧ α ≤ 2 * C_poly_hi * s * H_s := by
  have hc_H : 0 < c_H := by
    have hf : (0 : ℝ) < ((k₀ - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [hc_H_eq]; positivity
  have hC_rem : 0 < C_rem := by rw [hC_rem_eq]; positivity
  have hC_poly_hi : 1 ≤ C_poly_hi := by
    have : (1 : ℝ) ≤ ((k₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k₀ - 1 by omega)
    rw [hC_poly_eq]; linarith
  dsimp only
  let ℓ := chordLen Ω z w
  let z' := z + ℓ • w
  let α := -⟪w, normal Ω z⟫
  let α' := ⟪w, normal Ω z'⟫
  have hsp := chordLen_spec hΩ hconv hz hw hin
  have hℓ_pos : 0 < ℓ := hsp.1
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    have h1 := abs_real_inner_le_norm w (normal Ω z)
    rw [hw, normal_norm hΩ hz, mul_one] at h1
    linarith [(abs_le.mp h1).1]
  have hα'_pos : 0 < α' := hsp.2.2.2.2
  have hℓ_le1 : ℓ ≤ 1 := hℓ_lt.le.trans hδ₀_1
  have hℓ_rc : ℓ ≤ r_c / 4 := hℓ_lt.le.trans hδ₀_rc
  have hℓ_Mc : ℓ ≤ 1 / (4 * M_c) := hℓ_lt.le.trans hδ₀_Mc
  have hα_small : α + α' ≤ M_c * ℓ := by
    let γ : ℝ → V d := fun t => z + t • (z' - z)
    have hyn : ‖z' - z‖ = ℓ := by
      dsimp only [z']; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ_pos, hw, mul_one]
    have hseg_sd : ∀ t ∈ Icc (0 : ℝ) 1, |sd Ω (γ t)| ≤ r_c := fun t ht => by
      refine (abs_sd_le_dist_frontier hΩ hz).trans ?_
      rw [show γ t - z = t • (z' - z) by dsimp only [γ]; module, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1, hyn]
      nlinarith [ht.2]
    have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ => gradient (sd Ω) (γ τ))
          (fderiv ℝ (gradient (sd Ω)) (γ t) (z' - z)) (Icc 0 1) t := fun t ht => by
      have hs := (hcol (γ t) (hseg_sd t ht)).1
      have hgs : ContDiffAt ℝ ∞ (gradient (sd Ω)) (γ t) :=
        (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp (γ t) (hs.fderiv_right (by simp))
      have hγd : HasDerivAt γ (z' - z) t := by
        have h1 := (hasDerivAt_id t).smul_const (z' - z); rw [one_smul] at h1; exact h1.const_add z
      exact ((hgs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγd).hasDerivWithinAt
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (gradient (sd Ω)) (γ t) (z' - z)‖ ≤ M_c * ‖z' - z‖ :=
      fun t ht => ((fderiv ℝ (gradient (sd Ω)) (γ t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hcol (γ t) (hseg_sd t ht)).2.1 (norm_nonneg _))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd (convex_Icc 0 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hlip : ‖normal Ω z' - normal Ω z‖ ≤ M_c * ℓ := by
      have h1 : normal Ω z' - normal Ω z = -(gradient (sd Ω) (γ 1) - gradient (sd Ω) (γ 0)) := by
        simp only [γ, one_smul, zero_smul, add_sub_cancel, add_zero, normal]; module
      rw [h1, norm_neg, ← hyn]
      simpa [sub_zero, norm_one, mul_one] using hmvt
    have hsum : α + α' = ⟪w, normal Ω z' - normal Ω z⟫ := by
      dsimp only [α, α']; rw [inner_sub_right]; ring
    rw [hsum]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by rw [hw, one_mul]; exact hlip))
  have hα_lt_half : α ≤ 1 / 4 := by
    have h1 : M_c * ℓ ≤ 1 / 4 := by
      have h2 := mul_le_mul_of_nonneg_left hℓ_Mc (by linarith : (0 : ℝ) ≤ M_c)
      have hrhs : M_c * (1 / (4 * M_c)) = 1 / 4 := by field_simp [show M_c ≠ 0 by linarith]
      linarith
    linarith
  let w_t : V d := tang (normal Ω z) w
  have hwt_sq : ‖w_t‖ ^ 2 = 1 - α ^ 2 := by
    dsimp only [w_t, tang, α]
    rw [norm_sub_sq_real, hw, one_pow, norm_smul, Real.norm_eq_abs, normal_norm hΩ hz, mul_one,
      sq_abs, real_inner_smul_right]
    ring
  have hwt_ge : (1 / 2 : ℝ) ≤ ‖w_t‖ := by nlinarith [norm_nonneg w_t, hwt_sq, hα_lt_half, hα_pos]
  have hwt_le : ‖w_t‖ ≤ 1 := by nlinarith [norm_nonneg w_t, hwt_sq]
  let e : V d := ‖w_t‖⁻¹ • w_t
  have he1 : ‖e‖ = 1 := by
    dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith),
      inv_mul_cancel₀ (by linarith)]
  have het : ⟪e, normal Ω z⟫ = 0 := by
    dsimp only [e, w_t, tang]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      normal_norm hΩ hz, one_pow, mul_one, sub_self, mul_zero]
  let s : ℝ := ℓ * ‖w_t‖
  have hs_pos : 0 < s := mul_pos hℓ_pos (by linarith)
  have hs_ge : ℓ / 2 ≤ s := by dsimp only [s]; nlinarith
  have hs_le : s ≤ ℓ := by dsimp only [s]; nlinarith
  have hz'_decomp : z' = (z + s • e) - (ℓ * α) • normal Ω z := by
    have hne : ‖w_t‖ ≠ 0 := by linarith
    have hse : s • e = ℓ • w_t := by
      dsimp only [s, e]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [hse]
    dsimp only [z', w_t, tang, α]
    module
  obtain ⟨hhs_err, hhs_2, _⟩ := small_chord_height_and_slope hΩ hM_c
    (fun x hx => ⟨(hcol x hx).1, (hcol x hx).2.1⟩)
    hz hsp.2.1 hw he1 hα_pos hα_le1 hℓ_pos hs_pos hs_le hℓ_rc hℓ_Mc rfl rfl hz'_decomp
  have hCs_δ : C_rem * s ≤ δ_p := by
    have h2 := mul_le_mul_of_nonneg_left (hs_le.trans (hℓ_lt.le.trans hδ₀_δp)) hC_rem.le
    have hrhs : C_rem * (δ_p / (2 * C_rem)) = δ_p / 2 := by field_simp [hC_rem.ne']
    linarith
  have hCs_cp : C_rem * s ≤ c_p / 4 := by
    have h2 := mul_le_mul_of_nonneg_left (hs_le.trans (hℓ_lt.le.trans hδ₀_cp)) hC_rem.le
    have hrhs : C_rem * (c_p / (8 * C_rem)) = c_p / 8 := by field_simp [hC_rem.ne']
    linarith
  have hCs_1 : C_rem * s ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_left (hs_le.trans (hℓ_lt.le.trans hδ₀_C1)) hC_rem.le
    have hrhs : C_rem * (1 / C_rem) = 1 := by field_simp [hC_rem.ne']
    linarith
  let H_s : ℝ := (Finset.univ : Finset (Fin (k₀ - 1))).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun j => |iteratedDeriv (j.val + 2) (fun t : ℝ => -sd Ω (z + t • e)) 0| * s ^ j.val / (j.val.factorial : ℝ))
  obtain ⟨_, hHs_pos, hh_lo, hh_hi, _, _⟩ :=
    small_chord_poly_estimates hΩ hconv hk₀ hc₀ hM_c hc_p hc_H_eq hC_rem_eq hC_poly_eq horder
      (fun x hx => ⟨(hcol x hx).1, (hcol x hx).2.2.2⟩) hpoly hz he1 het
      hs_pos (hs_le.trans hℓ_le1) (by linarith) hCs_δ hCs_cp hCs_1
  let h : ℝ → ℝ := fun t => -sd Ω (z + t • e)
  have hCerr_pos : 0 < C_err := by rw [hC_err_eq]; positivity
  have herr_small : C_err * ℓ * h s ≤ (c_p / 4) * s ^ 2 * H_s := by
    have h2 : C_err * ℓ * C_poly_hi ≤ c_p / 8 := by
      have hposC : 0 < C_err * C_poly_hi := by positivity
      have h3 := mul_le_mul_of_nonneg_left (hℓ_lt.le.trans hδ₀_err) hposC.le
      have hrhs : C_err * C_poly_hi * (c_p / (8 * C_err * C_poly_hi)) = c_p / 8 := by
        field_simp [hCerr_pos.ne', show C_poly_hi ≠ 0 by linarith]
      linarith
    calc C_err * ℓ * h s ≤ C_err * ℓ * (C_poly_hi * s ^ 2 * H_s) :=
          mul_le_mul_of_nonneg_left hh_hi (by positivity)
      _ = (C_err * ℓ * C_poly_hi) * (s ^ 2 * H_s) := by ring
      _ ≤ (c_p / 4) * (s ^ 2 * H_s) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (c_p / 4) * s ^ 2 * H_s := by ring
  have hhs_abs_err : |h s - ℓ * α| ≤ C_err * ℓ * h s := by
    have hpos_m : 0 ≤ M_c * ℓ * h s := by
      have : 0 < h s := by linarith [mul_pos hℓ_pos hα_pos, hhs_2]
      positivity
    calc |h s - ℓ * α| ≤ 2 * M_c * ℓ * (ℓ * α) := hhs_err
      _ ≤ 2 * M_c * ℓ * (2 * h s) := mul_le_mul_of_nonneg_left hhs_2 (by positivity)
      _ ≤ C_err * ℓ * h s := by rw [hC_err_eq]; linarith only [hpos_m]
  have hcp_le_poly : (c_p / 4) * s ^ 2 * H_s ≤ C_poly_hi * s ^ 2 * H_s := by
    have h0 : (c_p / 2) * s ^ 2 * H_s ≤ C_poly_hi * s ^ 2 * H_s := hh_lo.trans hh_hi
    have hpos' : 0 ≤ (c_p / 4) * s ^ 2 * H_s := by positivity
    linarith only [h0, hpos']
  have hℓα_lo : (c_p / 4) * s ^ 2 * H_s ≤ ℓ * α :=
    by linarith only [(abs_le.mp hhs_abs_err).2, hh_lo, herr_small]
  have hℓα_hi : ℓ * α ≤ 2 * C_poly_hi * s ^ 2 * H_s :=
    by linarith only [(abs_le.mp hhs_abs_err).1, hh_hi, herr_small, hcp_le_poly]
  refine ⟨by linarith, hs_ge, hs_le, ?_, ?_⟩
  · have h1 : s * ((c_p / 8) * s * H_s) ≤ s * α := by
      have h2 : ℓ * α ≤ (2 * s) * α := mul_le_mul_of_nonneg_right (by linarith) hα_pos.le
      nlinarith only [hℓα_lo, h2]
    exact le_of_mul_le_mul_left h1 hs_pos
  · have h1 : s * α ≤ s * (2 * C_poly_hi * s * H_s) := by
      have h2 : s * α ≤ ℓ * α := mul_le_mul_of_nonneg_right hs_le hα_pos.le
      nlinarith only [hℓα_hi, h2]
    exact le_of_mul_le_mul_left h1 hs_pos

set_option maxHeartbeats 400000 in
/-- Section 15.1 (`eq:balance`, `main.tex:3088-3105`): at every reflection hit `y'`,
the incoming and outgoing chord lengths are comparable (`ℓ_out ≍ ℓ_in`) and the
directional normal curvature along the tangential flight direction satisfies
`0 ≤ shape Ω y' e_t ≤ C_bal * α' / ℓ_in` — even at flat (zero-curvature) points! -/
theorem convex_chord_balance {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    ∃ (c_bal C_bal : ℝ), 0 < c_bal ∧ 0 < C_bal ∧
      ∀ (y u : V d), y ∈ frontier Ω → ‖u‖ = 1 → ⟪u, normal Ω y⟫ < 0 →
        let ℓ_in := chordLen Ω y u
        let y' := y + ℓ_in • u
        let u' := reflect (normal Ω y') u
        let ℓ_out := chordLen Ω y' u'
        let α' := ⟪u, normal Ω y'⟫
        let e_t := tang (normal Ω y') u
        c_bal * ℓ_in ≤ ℓ_out ∧ ℓ_out ≤ C_bal * ℓ_in ∧
        0 ≤ shape Ω y' e_t ∧ shape Ω y' e_t ≤ C_bal * α' / ℓ_in := by
  obtain ⟨k₀, c₀, hk₀, hc₀, horder⟩ := uniform_contact_order hΩ hconv hana
  obtain ⟨r_c, M_c, hr_c, hM_c, hcol⟩ := uniform_collar_deriv_bound hΩ hana (k₀ + 2)
  obtain ⟨c_p, δ_p, hc_p, hδ_p, hpoly⟩ := nonneg_poly_integrals (k₀ - 2)
  obtain ⟨RΩ, hRΩ⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let D : ℝ := max 1 (2 * RΩ)
  have hD_pos : 0 < D := by dsimp only [D]; linarith [le_max_left (1 : ℝ) (2 * RΩ)]
  have hD_diam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := fun x hx y hy => by
    have hcl : closure Ω ⊆ closedBall (0 : V d) RΩ := closure_minimal hRΩ isClosed_closedBall
    have h1 : ‖x‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hx
    have h2 : ‖y‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hy
    exact (norm_sub_le x y).trans (by dsimp only [D]; linarith [le_max_right (1 : ℝ) (2 * RΩ)])
  let c_H : ℝ := c₀ / ((k₀ - 2).factorial : ℝ)
  have hc_H : 0 < c_H := by
    have hf : (0 : ℝ) < ((k₀ - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    dsimp only [c_H]; positivity
  let C_rem : ℝ := M_c / c_H
  have hC_rem : 0 < C_rem := by dsimp only [C_rem]; positivity
  let C_poly_hi : ℝ := ((k₀ - 1 : ℕ) : ℝ) + 1
  have hC_poly_hi : 1 ≤ C_poly_hi := by
    have : (1 : ℝ) ≤ ((k₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k₀ - 1 by omega)
    dsimp only [C_poly_hi]; linarith
  let C_err : ℝ := 8 * M_c
  let δ₀ : ℝ := min 1 (min (r_c / 4) (min (1 / (4 * M_c)) (min (δ_p / (2 * C_rem))
    (min (c_p / (8 * C_rem)) (min (1 / C_rem) (c_p / (8 * C_err * C_poly_hi)))))))
  have hδ₀ : 0 < δ₀ := by
    dsimp only [δ₀, C_err]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hδ₀_1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀_rc : δ₀ ≤ r_c / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_Mc : δ₀ ≤ 1 / (4 * M_c) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₀_δp : δ₀ ≤ δ_p / (2 * C_rem) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ₀_cp : δ₀ ≤ c_p / (8 * C_rem) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ₀_C1 : δ₀ ≤ 1 / C_rem :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδ₀_err : δ₀ ≤ c_p / (8 * C_err * C_poly_hi) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨c_big, hc_big, hbig⟩ := large_chord_incidence_lower hΩ hconv hana hδ₀
  obtain ⟨_, c₁, _, _, _, _, hc₁, _, _, _, hcomp⟩ := chord_comparable_bounds hΩ hconv hana
  let K_rat : ℝ := max 1 (16 * C_poly_hi / c_p)
  have hK_rat_ge1 : 1 ≤ K_rat := le_max_left _ _
  have hK_rat_ge : 16 * C_poly_hi / c_p ≤ K_rat := le_max_right _ _
  let c_bal : ℝ := min (1 / (2 * K_rat)) (c₁ * c_big / D)
  let C_bal : ℝ := max (2 * K_rat) (max (D / (c₁ * c_big)) (max (16 / c_p) (M_c * D / c_big)))
  have hc_bal : 0 < c_bal := lt_min (by positivity) (by positivity)
  have hC_bal : 0 < C_bal := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c_bal, C_bal, hc_bal, hC_bal, fun y u hy hu hin => ?_⟩
  dsimp only
  let ℓ_in := chordLen Ω y u
  let y' := y + ℓ_in • u
  let u' := reflect (normal Ω y') u
  let ℓ_out := chordLen Ω y' u'
  let α' := ⟪u, normal Ω y'⟫
  let e_t := tang (normal Ω y') u
  have hsp_in := chordLen_spec hΩ hconv hy hu hin
  have hy' : y' ∈ frontier Ω := hsp_in.2.1
  have hN' : ‖normal Ω y'‖ = 1 := normal_norm hΩ hy'
  have hα'_pos : 0 < α' := hsp_in.2.2.2.2
  have hu'_norm : ‖u'‖ = 1 := by
    have hsq : ‖u'‖ ^ 2 = 1 := by
      dsimp only [u', reflect]
      rw [norm_sub_sq_real, hu, one_pow, norm_smul, Real.norm_eq_abs, hN', mul_one,
        sq_abs, real_inner_smul_right]; ring
    nlinarith [norm_nonneg u']
  have hu'_in : ⟪u', normal Ω y'⟫ = -α' := by
    dsimp only [u', reflect, α']
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN', one_pow, mul_one]; ring
  have hu'_neg : ⟪u', normal Ω y'⟫ < 0 := by linarith
  have hsp_out := chordLen_spec hΩ hconv hy' hu'_norm hu'_neg
  have hℓ_in_pos : 0 < ℓ_in := hsp_in.1
  have hℓ_out_pos : 0 < ℓ_out := hsp_out.1
  have hℓ_in_leD : ℓ_in ≤ D := by
    have : ‖y' - y‖ = ℓ_in := by
      dsimp only [y']; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ_in_pos, hu, mul_one]
    rw [← this]; exact hD_diam y' hy'.1 y hy.1
  have hℓ_out_leD : ℓ_out ≤ D := by
    have : ‖(y' + ℓ_out • u') - y'‖ = ℓ_out := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ_out_pos, hu'_norm, mul_one]
    rw [← this]; exact hD_diam _ hsp_out.2.1.1 y' hy'.1
  have hrev_len : chordLen Ω y' (-u) = ℓ_in := chordLen_reverse hΩ hconv hy hu hin
  have hnegu_norm : ‖-u‖ = 1 := by rw [norm_neg]; exact hu
  have hnegu_in : ⟪-u, normal Ω y'⟫ = -α' := by rw [inner_neg_left]
  have hnegu_neg : ⟪-u, normal Ω y'⟫ < 0 := by linarith
  have het_ortho : ⟪e_t, normal Ω y'⟫ = 0 := by
    dsimp only [e_t, tang]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN', one_pow, mul_one, sub_self]
  have het_norm_le1 : ‖e_t‖ ≤ 1 := by
    have hsq : ‖e_t‖ ^ 2 = 1 - α' ^ 2 := by
      dsimp only [e_t, tang, α']
      rw [norm_sub_sq_real, hu, one_pow, norm_smul, Real.norm_eq_abs, hN', mul_one,
        sq_abs, real_inner_smul_right]; ring
    nlinarith [norm_nonneg e_t, sq_nonneg α']
  have hshape_nn : 0 ≤ shape Ω y' e_t := by
    rw [← iteratedDeriv_two_height_eq_shape hΩ hy']
    have hcv := (tangent_height_convex hΩ hconv hy' het_ortho).2.2
    have hcd_all : ∀ t ∈ Icc (-r_c / 2) (r_c / 2), ContDiffAt ℝ ∞ (fun τ : ℝ => -sd Ω (y' + τ • e_t)) t := by
      intro t ht
      have hsd_t : |sd Ω (y' + t • e_t)| ≤ r_c := by
        refine (abs_sd_le_dist_frontier hΩ hy').trans ?_
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have habs : |t| ≤ r_c / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        calc |t| * ‖e_t‖ ≤ (r_c / 2) * 1 := mul_le_mul habs het_norm_le1 (norm_nonneg _) (by positivity)
          _ ≤ r_c := by linarith
      exact ((hcol _ hsd_t).1.comp t (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).neg
    exact convexOn_second_deriv_nonneg hcv hcd_all (show (0 : ℝ) ∈ Ioo (-r_c / 2) (r_c / 2) by constructor <;> linarith)
  by_cases hboth : ℓ_in < δ₀ ∧ ℓ_out < δ₀
  · have h1 := small_chord_incidence_scale hΩ hconv hk₀ hc₀ hM_c hc_p hδ_p rfl rfl rfl rfl
      hδ₀_1 hδ₀_rc hδ₀_Mc hδ₀_δp hδ₀_cp hδ₀_C1 hδ₀_err horder hcol hpoly
      hy' hnegu_norm hnegu_neg (hrev_len.symm ▸ hboth.1)
    have h2 := small_chord_incidence_scale hΩ hconv hk₀ hc₀ hM_c hc_p hδ_p rfl rfl rfl rfl
      hδ₀_1 hδ₀_rc hδ₀_Mc hδ₀_δp hδ₀_cp hδ₀_C1 hδ₀_err horder hcol hpoly
      hy' hu'_norm hu'_neg hboth.2
    dsimp only at h1 h2
    rw [hrev_len, hnegu_in, neg_neg] at h1
    rw [hu'_in, neg_neg] at h2
    have htang_negu : tang (normal Ω y') (-u) = -e_t := by
      dsimp only [e_t, tang]; rw [inner_neg_left, neg_smul]; module
    have htang_u' : tang (normal Ω y') u' = e_t := by
      dsimp only [e_t, u', tang, reflect]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN', one_pow, mul_one]; module
    rw [htang_negu, norm_neg] at h1
    rw [htang_u'] at h2
    obtain ⟨het_pos, hs_in_ge, hs_in_le, hα_in_lo, hα_in_hi⟩ := h1
    obtain ⟨_, hs_out_ge, hs_out_le, hα_out_lo, hα_out_hi⟩ := h2
    let e : V d := ‖e_t‖⁻¹ • e_t
    have he_neg : ‖e_t‖⁻¹ • (-e_t) = -e := by dsimp only [e]; rw [smul_neg]
    rw [he_neg, chordScale_symm Ω hk₀ y' e (ℓ_in * ‖e_t‖)] at hα_in_lo hα_in_hi
    set s_in := ℓ_in * ‖e_t‖
    set s_out := ℓ_out * ‖e_t‖
    let H : ℝ → ℝ := fun s => (Finset.univ : Finset (Fin (k₀ - 1))).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j => |iteratedDeriv (j.val + 2) (fun t : ℝ => -sd Ω (y' + t • e)) 0| * s ^ j.val / (j.val.factorial : ℝ))
    have hs_in_pos : 0 < s_in := mul_pos hℓ_in_pos het_pos
    have hs_out_pos : 0 < s_out := mul_pos hℓ_out_pos het_pos
    have hK_mul : 2 * C_poly_hi ≤ (c_p / 8) * K_rat := by
      have h1' := mul_le_mul_of_nonneg_left hK_rat_ge (by positivity : 0 ≤ c_p / 8)
      have hlhs : c_p / 8 * (16 * C_poly_hi / c_p) = 2 * C_poly_hi := by field_simp [hc_p.ne']; ring
      linarith
    have hs_out_le_K : s_out ≤ K_rat * s_in := by
      by_contra! hgt
      have hge : s_in ≤ s_out := le_trans (le_mul_of_one_le_left hs_in_pos.le hK_rat_ge1) hgt.le
      have hH_le : H s_in ≤ H s_out := chordScale_mono Ω hk₀ y' e hs_in_pos.le hge
      have hH_pos : 0 < H s_in := by
        by_contra! hle
        have : α' ≤ 0 := hα_in_hi.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
        linarith
      have h1' : (c_p / 8) * (K_rat * s_in) * H s_in < (c_p / 8) * s_out * H s_out := by
        calc (c_p / 8) * (K_rat * s_in) * H s_in
            < (c_p / 8) * s_out * H s_in :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgt (by positivity)) hH_pos
          _ ≤ (c_p / 8) * s_out * H s_out :=
              mul_le_mul_of_nonneg_left hH_le (by positivity)
      have h2' : 2 * C_poly_hi * s_in * H s_in ≤ (c_p / 8) * (K_rat * s_in) * H s_in := by
        have := mul_le_mul_of_nonneg_right hK_mul (mul_pos hs_in_pos hH_pos).le
        linarith
      linarith [hα_in_hi, hα_out_lo, h1', h2']
    have hs_in_le_K : s_in ≤ K_rat * s_out := by
      by_contra! hgt
      have hge : s_out ≤ s_in := le_trans (le_mul_of_one_le_left hs_out_pos.le hK_rat_ge1) hgt.le
      have hH_le : H s_out ≤ H s_in := chordScale_mono Ω hk₀ y' e hs_out_pos.le hge
      have hH_pos : 0 < H s_out := by
        by_contra! hle
        have : α' ≤ 0 := hα_out_hi.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
        linarith
      have h1' : (c_p / 8) * (K_rat * s_out) * H s_out < (c_p / 8) * s_in * H s_in := by
        calc (c_p / 8) * (K_rat * s_out) * H s_out
            < (c_p / 8) * s_in * H s_out :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgt (by positivity)) hH_pos
          _ ≤ (c_p / 8) * s_in * H s_in :=
              mul_le_mul_of_nonneg_left hH_le (by positivity)
      have h2' : 2 * C_poly_hi * s_out * H s_out ≤ (c_p / 8) * (K_rat * s_out) * H s_out := by
        have := mul_le_mul_of_nonneg_right hK_mul (mul_pos hs_out_pos hH_pos).le
        linarith
      linarith [hα_out_hi, hα_in_lo, h1', h2']
    have hℓ_out_le : ℓ_out ≤ 2 * K_rat * ℓ_in := by
      have : ℓ_out / 2 ≤ K_rat * ℓ_in := hs_out_ge.trans (hs_out_le_K.trans (mul_le_mul_of_nonneg_left hs_in_le (by linarith)))
      linarith
    have hℓ_in_le : ℓ_in ≤ 2 * K_rat * ℓ_out := by
      have : ℓ_in / 2 ≤ K_rat * ℓ_out := hs_in_ge.trans (hs_in_le_K.trans (mul_le_mul_of_nonneg_left hs_out_le (by linarith)))
      linarith
    have hshape_e : |shape Ω y' e| ≤ H s_in := by
      rw [← iteratedDeriv_two_height_eq_shape hΩ hy']
      have h0 := Finset.le_sup' (f := fun j : Fin (k₀ - 1) =>
        |iteratedDeriv (j.val + 2) (fun t : ℝ => -sd Ω (y' + t • e)) 0| * s_in ^ j.val / (j.val.factorial : ℝ))
        (Finset.mem_univ (⟨0, by omega⟩ : Fin (k₀ - 1)))
      simpa only [Fin.val_zero, zero_add, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] using h0
    have hshape_et_eq : shape Ω y' e_t = ‖e_t‖ ^ 2 * shape Ω y' e := by
      have he_eq : e_t = ‖e_t‖ • e := by
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ het_pos.ne', one_smul]
      conv_lhs => rw [he_eq]
      unfold shape
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hshape_le : shape Ω y' e_t ≤ (16 / c_p) * α' / ℓ_in := by
      have hH_bd : H s_in ≤ (8 / c_p) * α' / s_in := by
        rw [le_div_iff₀ hs_in_pos]
        have hmul := mul_le_mul_of_nonneg_left hα_in_lo (by positivity : 0 ≤ 8 / c_p)
        have hlhs : 8 / c_p * ((c_p / 8) * s_in * H s_in) = H s_in * s_in := by
          field_simp [hc_p.ne']
        linarith only [hmul, hlhs]
      have hH_bd2 : H s_in ≤ (16 / c_p) * α' / ℓ_in := by
        calc H s_in ≤ (8 / c_p) * α' / s_in := hH_bd
          _ ≤ (8 / c_p) * α' / (ℓ_in / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hs_in_ge
          _ = (16 / c_p) * α' / ℓ_in := by ring
      have hse_nn : 0 ≤ shape Ω y' e := by
        have h1 : 0 ≤ ‖e_t‖ ^ 2 * shape Ω y' e := hshape_et_eq ▸ hshape_nn
        exact nonneg_of_mul_nonneg_right h1 (pow_pos het_pos 2)
      have hsq1 : ‖e_t‖ ^ 2 ≤ 1 := by nlinarith only [norm_nonneg e_t, het_norm_le1]
      have hmul1 : ‖e_t‖ ^ 2 * shape Ω y' e ≤ 1 * |shape Ω y' e| :=
        mul_le_mul hsq1 (le_abs_self _) hse_nn zero_le_one
      linarith only [hshape_et_eq, hmul1, hshape_e, hH_bd2]
    refine ⟨?_, ?_, hshape_nn, ?_⟩
    · have hc1 : c_bal ≤ 1 / (2 * K_rat) := min_le_left _ _
      calc c_bal * ℓ_in ≤ (1 / (2 * K_rat)) * ℓ_in := mul_le_mul_of_nonneg_right hc1 hℓ_in_pos.le
        _ ≤ ℓ_out := by
            rw [one_div, inv_mul_le_iff₀ (by positivity)]; exact hℓ_in_le
    · exact hℓ_out_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ_in_pos.le)
    · have hC3 : 16 / c_p ≤ C_bal :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      exact hshape_le.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC3 hα'_pos.le) hℓ_in_pos.le)
  · have hα'_big : c_big ≤ α' := by
      rcases not_and_or.mp hboth with h1 | h2
      · exact (hbig y u hy hu hin (le_of_not_gt h1)).2
      · have h := (hbig y' u' hy' hu'_norm hu'_neg (le_of_not_gt h2)).1
        rw [hu'_in, neg_neg] at h; exact h
    have hℓ_in_lo : c₁ * c_big ≤ ℓ_in := by
      have h := (hcomp y' (-u) hy' hnegu_norm hnegu_neg).1
      rw [hrev_len, hnegu_in, neg_neg] at h
      exact (mul_le_mul_of_nonneg_left hα'_big hc₁.le).trans h
    have hℓ_out_lo : c₁ * c_big ≤ ℓ_out := by
      have h := (hcomp y' u' hy' hu'_norm hu'_neg).1
      rw [hu'_in, neg_neg] at h
      exact (mul_le_mul_of_nonneg_left hα'_big hc₁.le).trans h
    have hshape_M : shape Ω y' e_t ≤ M_c := by
      have hsd0 : |sd Ω y'| ≤ r_c := by rw [sd_boundary hy', abs_zero]; exact hr_c.le
      have hfn : fderiv ℝ (normal Ω) y' = -fderiv ℝ (gradient (sd Ω)) y' := by
        have h1 : normal Ω = -gradient (sd Ω) := rfl
        rw [h1, fderiv_neg]
      unfold shape
      rw [hfn]; change ⟪-(fderiv ℝ (gradient (sd Ω)) y' e_t), e_t⟫ ≤ M_c; rw [inner_neg_left]
      calc -⟪fderiv ℝ (gradient (sd Ω)) y' e_t, e_t⟫
          ≤ |⟪fderiv ℝ (gradient (sd Ω)) y' e_t, e_t⟫| := neg_le_abs _
        _ ≤ ‖fderiv ℝ (gradient (sd Ω)) y' e_t‖ * ‖e_t‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (gradient (sd Ω)) y'‖ * ‖e_t‖) * ‖e_t‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (gradient (sd Ω)) y').le_opNorm e_t) (norm_nonneg _)
        _ ≤ (M_c * 1) * 1 := by
            have h1 := (hcol y' hsd0).2.1
            have h2 : M_c * ‖e_t‖ ≤ M_c * 1 := mul_le_mul_of_nonneg_left het_norm_le1 (by linarith)
            exact mul_le_mul ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h2) het_norm_le1
              (norm_nonneg _) (by linarith)
        _ = M_c := by ring
    refine ⟨?_, ?_, hshape_nn, ?_⟩
    · have hc2 : c_bal ≤ c₁ * c_big / D := min_le_right _ _
      calc c_bal * ℓ_in ≤ (c₁ * c_big / D) * D :=
            mul_le_mul hc2 hℓ_in_leD hℓ_in_pos.le (by positivity)
        _ = c₁ * c_big := div_mul_cancel₀ _ hD_pos.ne'
        _ ≤ ℓ_out := hℓ_out_lo
    · have hC2 : D / (c₁ * c_big) ≤ C_bal := (le_max_left _ _).trans (le_max_right _ _)
      calc ℓ_out ≤ D := hℓ_out_leD
        _ = (D / (c₁ * c_big)) * (c₁ * c_big) := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ C_bal * ℓ_in := mul_le_mul hC2 hℓ_in_lo (by positivity) hC_bal.le
    · have hC4 : M_c * D / c_big ≤ C_bal :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have h1 : M_c ≤ (M_c * D / c_big) * α' / ℓ_in := by
        rw [le_div_iff₀ hℓ_in_pos]
        calc M_c * ℓ_in ≤ M_c * D := mul_le_mul_of_nonneg_left hℓ_in_leD (by linarith)
          _ = (M_c * D / c_big) * c_big := (div_mul_cancel₀ _ hc_big.ne').symm
          _ ≤ (M_c * D / c_big) * α' := mul_le_mul_of_nonneg_left hα'_big (by positivity)
      exact hshape_M.trans (h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC4 hα'_pos.le) hℓ_in_pos.le))

end Analytic
end Weyl
