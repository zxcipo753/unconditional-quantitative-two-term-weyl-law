module

public import TwoTermWeylLawLean.ChartDensity
public import TwoTermWeylLawLean.RealBranchExponents

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal Classical

namespace Weyl
namespace Tubes

open Jet

/-! ## Signed-distance geometry and Hessian Lipschitz bound -/

private lemma expand_axis {m : ℕ} (v : V m) : v = ∑ k : Fin m, v k • axis k :=
  (axis_expansion v).symm

theorem sd_eq_zero_iff {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) {x : V d} :
    sd Ω x = 0 ↔ x ∈ frontier Ω := by
  have hne_c : Ωᶜ.Nonempty := by
    obtain ⟨R,hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
    let y : V d := (max R 0 + 1) • axis ⟨0,by have := hΩ.1; omega⟩
    refine ⟨y,fun hy => ?_⟩
    have hle : ‖y‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hy
    have hny : ‖y‖ = max R 0 + 1 := by
      simp [y,norm_smul,axis,abs_of_pos (by positivity : 0 < max R 0 + 1)]
    linarith [le_max_left R 0]
  constructor
  · intro hz
    have hnotO : x ∉ Ω := fun hx => ((sd_positive hΩ.2.2.1 hne_c).mpr hx).ne' hz
    have hcl : x ∈ closure Ω := by
      by_contra hnc
      have hpos : 0 < infDist x Ω := (infDist_pos_iff_notMem_closure hΩ.2.1).mp hnc
      have hz0 : infDist x Ωᶜ = 0 := infDist_zero_of_mem hnotO
      unfold sd at hz; linarith
    exact ⟨hcl,by rwa [hΩ.2.2.1.interior_eq]⟩
  · exact sd_boundary

theorem abs_sd_le_dist_frontier {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {x y : V d} (hy : y ∈ frontier Ω) : |sd Ω x| ≤ ‖x - y‖ := by
  have hyc : y ∈ Ωᶜ := outside_frontier hΩ.2.2.1 hy
  have h1 : infDist x Ωᶜ ≤ ‖x - y‖ := by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hyc
  have h2 : infDist x Ω ≤ ‖x - y‖ := by
    rw [← infDist_closure,← dist_eq_norm]; exact infDist_le_dist_of_mem hy.1
  unfold sd
  exact abs_le.mpr ⟨by linarith [infDist_nonneg (x := x) (s := Ωᶜ)],
    by linarith [infDist_nonneg (x := x) (s := Ω)]⟩

theorem reflect_normal_eq_grad {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {y : V d} (hy : y ∈ frontier Ω) (u : V d) :
    reflect (normal Ω y) u =
      u - (2 * ⟪u, gradient (sd Ω) y⟫ / ‖gradient (sd Ω) y‖ ^ 2) • gradient (sd Ω) y := by
  have hgn : ‖gradient (sd Ω) y‖ = 1 := by
    have := normal_norm hΩ hy; rwa [normal,norm_neg] at this
  simp only [reflect,normal,inner_neg_right,smul_neg,hgn,one_pow,div_one]
  module

theorem fderiv_gradient_opNorm_le {d : ℕ} {f : V d → ℝ} {w : V d} {B : ℝ}
    (hB : 0 ≤ B) (hf : ContDiffAt ℝ ∞ f w) (hb : bounded f w 2 B) :
    ‖fderiv ℝ (gradient f) w‖ ≤ (d : ℝ) * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hcoord : ∀ j : Fin d, |(fderiv ℝ (gradient f) w v) j| ≤ (∑ k : Fin d, |v k|) * B := by
    intro j
    have hg_s : ContDiffAt ℝ ∞ (gradient f) w :=
      (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp w (hf.fderiv_right (by simp))
    have hproj : (fderiv ℝ (gradient f) w v) j = fderiv ℝ (fun x => gradient f x j) w v := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp w
        (hg_s.differentiableAt (by simp)).hasFDerivAt).fderiv
      exact (congrArg (fun L : V d →L[ℝ] ℝ => L v) h1).symm
    rw [hproj]
    conv_lhs => rw [expand_axis v]
    rw [map_sum]
    have hterm : ∀ k : Fin d, |fderiv ℝ (fun x => gradient f x j) w (axis k)| ≤ B := by
      intro k
      have heq : (fun x => gradient f x j) = fun x => fderiv ℝ f x (axis j) :=
        funext fun x => gradient_coord_eq j
      rw [heq]
      have hp := partialAt_succ hf 1 ![k, j]
      have h0 : Fin.init ![k, j] = ![k] := by ext i; fin_cases i; rfl
      have hl : (![k, j] : Fin 2 → Fin d) (Fin.last 1) = j := rfl
      rw [h0,hl] at hp
      have hp1 := partialAt_succ ((hf.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := axis j))) 0 ![k]
      rw [partialAt_zero] at hp1
      have hval : fderiv ℝ (fun x => fderiv ℝ f x (axis j)) w (axis k) = Jet.partialAt f w 2 ![k, j] := by
        rw [hp,hp1]; rfl
      rw [hval]
      exact hb 2 le_rfl ![k, j]
    calc |∑ k : Fin d, fderiv ℝ (fun x => gradient f x j) w (v k • axis k)|
        ≤ ∑ k : Fin d, |fderiv ℝ (fun x => gradient f x j) w (v k • axis k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin d, |v k| * |fderiv ℝ (fun x => gradient f x j) w (axis k)| :=
          Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,abs_mul]
      _ ≤ ∑ k : Fin d, |v k| * B :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hterm k) (abs_nonneg _)
      _ = (∑ k : Fin d, |v k|) * B := (Finset.sum_mul _ _ _).symm
  have hsum_v : ∑ k : Fin d, |v k| ≤ Real.sqrt d * ‖v‖ := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin d => (1 : ℝ)) (fun k : Fin d => |v k|)
    have h1 : ∑ _k : Fin d, (1 : ℝ) ^ 2 = (d : ℝ) := by simp
    have h2 : ∑ k : Fin d, |v k| ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun k _ => by simp
    rw [h1,h2,Real.sqrt_sq (norm_nonneg v)] at hcs
    simpa using hcs
  have hsq : ‖fderiv ℝ (gradient f) w v‖ ^ 2 ≤ ((d : ℝ) * B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle1 : ∀ j : Fin d, ‖(fderiv ℝ (gradient f) w v) j‖ ^ 2 ≤ (Real.sqrt d * ‖v‖ * B) ^ 2 := fun j => by
      rw [Real.norm_eq_abs]
      have h1 : |(fderiv ℝ (gradient f) w v) j| ≤ Real.sqrt d * ‖v‖ * B :=
        (hcoord j).trans (mul_le_mul_of_nonneg_right hsum_v hB)
      nlinarith [abs_nonneg ((fderiv ℝ (gradient f) w v) j)]
    calc ∑ j : Fin d, ‖(fderiv ℝ (gradient f) w v) j‖ ^ 2
        ≤ ∑ _j : Fin d, (Real.sqrt d * ‖v‖ * B) ^ 2 := Finset.sum_le_sum fun j _ => hle1 j
      _ = (d : ℝ) * (Real.sqrt d * ‖v‖ * B) ^ 2 := by simp
      _ = ((d : ℝ) * B * ‖v‖) ^ 2 := by
          rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  nlinarith [norm_nonneg (fderiv ℝ (gradient f) w v),show (0 : ℝ) ≤ (d : ℝ) * B * ‖v‖ by positivity]

theorem grad_sd_lipschitz_seg {d : ℕ} {Ω : Set (V d)} {M : ℕ → ℕ} {ρ : ℝ}
    (hbd : ∀ x, |sd Ω x| ≤ ρ → ContDiffAt ℝ ∞ (sd Ω) x ∧ ∀ k, bounded (sd Ω) x k (M k))
    {y₁ y₂ : V d} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, |sd Ω (y₁ + t • (y₂ - y₁))| ≤ ρ) :
    ‖gradient (sd Ω) y₂ - gradient (sd Ω) y₁‖ ≤ (d : ℝ) * (M 2 : ℝ) * ‖y₂ - y₁‖ := by
  let γ : ℝ → V d := fun t => y₁ + t • (y₂ - y₁)
  let φ : ℝ → V d := fun t => gradient (sd Ω) (γ t)
  have hφ_end : φ 1 - φ 0 = gradient (sd Ω) y₂ - gradient (sd Ω) y₁ := by
    simp [φ,γ]
  rw [← hφ_end]
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (fderiv ℝ (gradient (sd Ω)) (γ t) (y₂ - y₁)) (Icc 0 1) t := by
    intro t ht
    obtain ⟨hs,_⟩ := hbd (γ t) (hseg t ht)
    have hgs : ContDiffAt ℝ ∞ (gradient (sd Ω)) (γ t) :=
      (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp (γ t)
        (hs.fderiv_right (by simp))
    have hγd : HasDerivAt γ (y₂ - y₁) t := by
      have h1 := (hasDerivAt_id t).smul_const (y₂ - y₁)
      rw [one_smul] at h1
      exact h1.const_add y₁
    exact ((hgs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγd).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (gradient (sd Ω)) (γ t) (y₂ - y₁)‖ ≤ (d : ℝ) * (M 2 : ℝ) * ‖y₂ - y₁‖ := by
    intro t ht
    obtain ⟨hs,hb⟩ := hbd (γ t) (hseg t ht)
    exact ((fderiv ℝ (gradient (sd Ω)) (γ t)).le_opNorm (y₂ - y₁)).trans
      (mul_le_mul_of_nonneg_right (fderiv_gradient_opNorm_le (Nat.cast_nonneg _) hs (hb 2))
        (norm_nonneg _))
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => hdiff t ht) (fun t ht => hbound t ht) (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa using h1

/-! ## Section 14.3: Closing the last flight -/

theorem goodReturn_orbit_bounds {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {cΩ D RΩ : ℝ} (hcΩ : 0 < cΩ)
    (hsp : ∀ z o, Regular Ω z o → ∀ i : ℤ, o.t i + cΩ * Charge.alpha Ω o i ≤ o.t (i + 1))
    (hD : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D)
    (hR : ∀ x ∈ closure Ω, ‖x‖ ≤ RΩ)
    {L q : ℕ} (hL : 1 ≤ L) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hsmall : (1 + D) * ε ≤ (L : ℝ)⁻¹ / 2)
    {z : State d} (hz : GoodReturn Ω L ε q z) :
    2 ≤ q ∧ ∃ o : Orbit d, Regular Ω z o ∧
      (L : ℝ)⁻¹ < o.t 1 ∧ o.t 1 ≤ D ∧
      (∀ i : ℕ, 1 ≤ i → i < q → cΩ * (L : ℝ)⁻¹ < o.t (i + 1) - o.t i ∧ o.t (i + 1) - o.t i ≤ D) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ q →
        ‖o.y i‖ ≤ RΩ ∧ sd Ω (o.y i) = 0 ∧ (L : ℝ)⁻¹ < |⟪o.u (i - 1), gradient (sd Ω) (o.y i)⟫|) ∧
      (L : ℝ)⁻¹ / 2 ≤ ⟪o.y 1 - o.y q, o.u q⟫ ∧
      ‖o.u q - o.u 0‖ ≤ ε ∧
      ‖o.y 1 - o.y q - ⟪o.y 1 - o.y q, o.u q⟫ • o.u q‖ ≤ (1 + D) * ε := by
  obtain ⟨hsd,o,ho,halpha,s,_,hsL,hsI,hgap⟩ := hz
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hD0 : 0 ≤ D := by
    have := hD z.1 (subset_closure ho.1) z.1 (subset_closure ho.1)
    simpa using this
  have hl0_eq : o.y 1 = z.1 + o.t 1 • o.u 0 := by
    have h1 := ho.endpt 0
    have h2 := ho.initialLine (o.t 1)
    rw [zero_add] at h1
    rw [← h1,h2,ho.2.2.2.2.1]
  have hl0_lo : (L : ℝ)⁻¹ < o.t 1 := by
    have h1 : sd Ω z.1 ≤ ‖z.1 - o.y 1‖ := by
      rw [sd_inside ho.1,← dist_eq_norm]
      exact infDist_le_dist_of_mem (outside_frontier hΩ.2.2.1 (ho.hit 1))
    have h2 : ‖z.1 - o.y 1‖ = o.t 1 := by
      rw [hl0_eq,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
        abs_of_pos ho.2.2.1,ho.speed 0,mul_one]
    linarith
  have hl0_hi : o.t 1 ≤ D := by
    have h1 : ‖o.y 1 - z.1‖ = o.t 1 := by
      rw [hl0_eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ho.2.2.1,
        ho.speed 0,mul_one]
    rw [← h1]
    exact hD _ (ho.hit 1).1 _ (subset_closure ho.1)
  let b : ℝ := s - o.t q
  have hb0 : 0 ≤ b := sub_nonneg.mpr hsI.1
  let xs : V d := o.atFlight q s
  let e : V d := (z.1 - xs) + o.t 1 • (o.u 0 - o.u q)
  have hP1Pq : o.y 1 - o.y q = (b + o.t 1) • o.u q + e := by
    have hxs : xs = o.y q + b • o.u q := rfl
    rw [hl0_eq]
    dsimp only [e]
    rw [hxs]; module
  have hgap1 : ‖xs - z.1‖ ≤ ε := by
    unfold gap at hgap; linarith [norm_nonneg (o.u q - z.2.val)]
  have hgap2 : ‖o.u q - o.u 0‖ ≤ ε := by
    unfold gap at hgap; rw [ho.2.2.2.2.1]; linarith [norm_nonneg (o.atFlight q s - z.1)]
  have he_le : ‖e‖ ≤ (1 + D) * ε := by
    dsimp only [e]
    calc ‖(z.1 - xs) + o.t 1 • (o.u 0 - o.u q)‖
        ≤ ‖z.1 - xs‖ + ‖o.t 1 • (o.u 0 - o.u q)‖ := norm_add_le _ _
      _ = ‖xs - z.1‖ + o.t 1 * ‖o.u q - o.u 0‖ := by
          rw [norm_sub_rev z.1 xs,norm_smul,Real.norm_eq_abs,abs_of_pos ho.2.2.1,norm_sub_rev (o.u 0)]
      _ ≤ ‖xs - z.1‖ + D * ‖o.u q - o.u 0‖ := by gcongr
      _ ≤ ε + D * ε := by gcongr
      _ = (1 + D) * ε := by ring
  have huq1 : ‖o.u q‖ = 1 := ho.speed q
  have hcl_eq : ⟪o.y 1 - o.y q, o.u q⟫ = (b + o.t 1) + ⟪e, o.u q⟫ := by
    rw [hP1Pq,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,huq1,one_pow,mul_one]
  have hcl_lo : (L : ℝ)⁻¹ / 2 ≤ ⟪o.y 1 - o.y q, o.u q⟫ := by
    have h1 : |⟪e, o.u q⟫| ≤ (1 + D) * ε := by
      calc |⟪e, o.u q⟫| ≤ ‖e‖ * ‖o.u q‖ := abs_real_inner_le_norm _ _
        _ = ‖e‖ := by rw [huq1,mul_one]
        _ ≤ (1 + D) * ε := he_le
    linarith [(abs_le.mp h1).1]
  have hdef2 : ‖o.y 1 - o.y q - ⟪o.y 1 - o.y q, o.u q⟫ • o.u q‖ ≤ (1 + D) * ε := by
    have hsub : o.y 1 - o.y q - ⟪o.y 1 - o.y q, o.u q⟫ • o.u q = e - ⟪e, o.u q⟫ • o.u q := by
      rw [hcl_eq,hP1Pq]; module
    rw [hsub]
    have hsq : ‖e - ⟪e, o.u q⟫ • o.u q‖ ^ 2 = ‖e‖ ^ 2 - ⟪e, o.u q⟫ ^ 2 := by
      rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,huq1,one_pow,mul_one,
        real_inner_smul_right]
      ring
    have hle_sq : ‖e - ⟪e, o.u q⟫ • o.u q‖ ^ 2 ≤ ((1 + D) * ε) ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg ⟪e, o.u q⟫,norm_nonneg e]
    nlinarith [norm_nonneg (e - ⟪e, o.u q⟫ • o.u q),show 0 ≤ (1 + D) * ε by positivity]
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    subst hq1
    simp only [Nat.cast_one,sub_self,inner_zero_left] at hcl_lo
    have : (0 : ℝ) < (L : ℝ)⁻¹ / 2 := by positivity
    linarith
  refine ⟨hq2,o,ho,hl0_lo,hl0_hi,fun i hi1 hiq => ?_,fun i hi1 hiq => ?_,hcl_lo,hgap2,hdef2⟩
  · have hstep := hsp z o ho i
    have ha := halpha i hi1 (le_of_lt hiq)
    have hpos_len : 0 < o.t ((i : ℤ) + 1) - o.t i := sub_pos.mpr (ho.mono (by omega))
    have hlen_eq : ‖o.y ((i : ℤ) + 1) - o.y i‖ = o.t ((i : ℤ) + 1) - o.t i := by
      have he := ho.endpt i
      rw [← he,Orbit.atFlight,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos hpos_len,ho.speed i,mul_one]
    refine ⟨by nlinarith,?_⟩
    rw [← hlen_eq]
    exact hD _ (ho.hit _).1 _ (ho.hit _).1
  · have ha := halpha i hi1 hiq
    have hgrad : |⟪o.u ((i : ℤ) - 1), gradient (sd Ω) (o.y i)⟫| = Charge.alpha Ω o i := by
      have h1 : ⟪o.u ((i : ℤ) - 1), normal Ω (o.y i)⟫ = -⟪o.u ((i : ℤ) - 1), gradient (sd Ω) (o.y i)⟫ := by
        rw [normal,inner_neg_right]
      have hpos : 0 < Charge.alpha Ω o i := ho.incidence i
      unfold Charge.alpha at hpos ⊢
      rw [h1] at hpos ⊢
      rw [← abs_neg,abs_of_pos hpos]
    refine ⟨hR _ (ho.hit i).1,sd_boundary (ho.hit i),?_⟩
    rw [hgrad]; exact ha

/-! ## Section 14.5: Local uniqueness and smooth cube continuation -/

/-- Exact hit-chain equations for a point `w ∈ Input d`. -/
def HitChain {d : ℕ} (Ω : Set (V d)) (q : ℕ) (w : Input d)
    (l : ℕ → ℝ) (P u : ℕ → V d) : Prop :=
  u 0 = initial (d := d) (Jet.slope d w) ∧
  ∀ i ∈ Icc 1 q,
    sd Ω (P i) = 0 ∧
    P i = (if i = 1 then position d w else P (i - 1)) + l (i - 1) • u (i - 1) ∧
    u i = reflect (normal Ω (P i)) (u (i - 1))

theorem hitChain_unit_u {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) {q : ℕ} {w : Input d}
    {l : ℕ → ℝ} {P u : ℕ → V d} (hc : HitChain Ω q w l P u) :
    ∀ i ≤ q, ‖u i‖ = 1 := by
  intro i
  induction i with
  | zero =>
    intro _; rw [hc.1]
    simpa [stateChart,mem_sphere_zero_iff_norm] using (stateChart hΩ.1 w).2.property
  | succ i ih =>
    intro hi
    have hst := hc.2 (i + 1) ⟨Nat.succ_pos _,hi⟩
    have hy : P (i + 1) ∈ frontier Ω := (sd_eq_zero_iff hΩ).mp hst.1
    rw [Nat.add_sub_cancel] at hst
    rw [hst.2.2,reflect_norm hΩ hy]
    exact ih (Nat.le_of_succ_le hi)

/-- Section 14.5(ii): Local uniqueness of transverse hit chains with nearby flight lengths. -/
theorem hitChain_unique {d q n : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {M : ℕ → ℕ} {ρ U : ℝ}
    (hM_mono : Monotone M)
    (hbd : ∀ x, |sd Ω x| ≤ ρ → ContDiffAt ℝ ∞ (sd Ω) x ∧ ∀ k, bounded (sd Ω) x k (M k))
    (hU : ((100 + d + q + n : ℕ) : ℝ) ≤ U)
    (hMU : (M (n + 2) : ℝ) ≤ U / 10)
    (hρ : 10 / U ≤ ρ)
    {w : Input d} {l₁ l₂ : ℕ → ℝ} {P₁ P₂ u₁ u₂ : ℕ → V d}
    (hc₁ : HitChain Ω q w l₁ P₁ u₁) (hc₂ : HitChain Ω q w l₂ P₂ u₂)
    (htr : ∀ i ∈ Icc 1 q, 2 / U ≤ |⟪u₁ (i - 1), gradient (sd Ω) (P₁ i)⟫|)
    (hclose : ∀ i < q, |l₁ i - l₂ i| ≤ 3 * (U ^ 20)⁻¹) :
    (∀ i < q, l₁ i = l₂ i) ∧ (∀ i ∈ Icc 1 q, P₁ i = P₂ i) ∧ (∀ i ≤ q, u₁ i = u₂ i) := by
  have hU100 : (100 : ℝ) ≤ U := le_trans (by exact_mod_cast (show 100 ≤ 100 + d + q + n by omega)) hU
  have hUpos : 0 < U := by linarith
  have hdU : (d : ℝ) ≤ U := le_trans (by exact_mod_cast (show d ≤ 100 + d + q + n by omega)) hU
  have hM2 : (M 2 : ℝ) ≤ U / 10 :=
    le_trans (by exact_mod_cast hM_mono (show 2 ≤ n + 2 by omega)) hMU
  have hstep : ∀ k ≤ q,
      (∀ i < k, l₁ i = l₂ i) ∧ (∀ i ∈ Icc 1 k, P₁ i = P₂ i) ∧ (∀ i ≤ k, u₁ i = u₂ i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun i hi => by omega,fun i hi => by have := hi.1; have := hi.2; omega,fun i hi => ?_⟩
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0; rw [hc₁.1,hc₂.1]
    | succ k ih =>
      intro hkq
      obtain ⟨ihl,ihP,ihu⟩ := ih (Nat.le_of_succ_le hkq)
      have hst₁ := hc₁.2 (k + 1) ⟨Nat.succ_pos _,hkq⟩
      have hst₂ := hc₂.2 (k + 1) ⟨Nat.succ_pos _,hkq⟩
      rw [Nat.add_sub_cancel] at hst₁ hst₂
      have hQeq : (if k + 1 = 1 then position d w else P₁ k) =
          (if k + 1 = 1 then position d w else P₂ k) := by
        split_ifs with hk1
        · rfl
        · exact ihP k ⟨by omega,le_rfl⟩
      have hueq : u₁ k = u₂ k := ihu k le_rfl
      let Q : V d := if k + 1 = 1 then position d w else P₁ k
      have hu1 : ‖u₁ k‖ = 1 := hitChain_unit_u hΩ hc₁ k (Nat.le_of_succ_le hkq)
      have hl_eq : l₁ k = l₂ k := by
        by_contra hne
        let φ : ℝ → ℝ := fun t => sd Ω (Q + t • u₁ k)
        have hφ1 : φ (l₁ k) = 0 := by dsimp only [φ,Q]; rw [← hst₁.2.1]; exact hst₁.1
        have hφ2 : φ (l₂ k) = 0 := by dsimp only [φ,Q]; rw [hQeq,hueq,← hst₂.2.1]; exact hst₂.1
        let a := min (l₁ k) (l₂ k)
        let b := max (l₁ k) (l₂ k)
        have hab : a < b := lt_of_le_of_ne min_le_max fun h =>
          hne (le_antisymm
            ((le_max_left (l₁ k) (l₂ k)).trans (h.symm.le.trans (min_le_right (l₁ k) (l₂ k))))
            ((le_max_right (l₁ k) (l₂ k)).trans (h.symm.le.trans (min_le_left (l₁ k) (l₂ k)))))
        have hφa : φ a = 0 := by dsimp only [a]; rcases min_choice (l₁ k) (l₂ k) with h | h <;> rw [h] <;> assumption
        have hφb : φ b = 0 := by dsimp only [b]; rcases max_choice (l₁ k) (l₂ k) with h | h <;> rw [h] <;> assumption
        have h3U : 3 * (U ^ 20)⁻¹ ≤ ρ := by
          have hpow : U ≤ U ^ 20 := le_self_pow₀ (by linarith) (by decide)
          have hinv : (U ^ 20)⁻¹ ≤ U⁻¹ := inv_anti₀ hUpos hpow
          have hUinv_pos : (0 : ℝ) < U⁻¹ := by positivity
          linarith [show 10 / U = 10 * U⁻¹ by ring]
        have hseg_dist : ∀ t ∈ Icc a b, ‖(Q + t • u₁ k) - P₁ (k + 1)‖ ≤ 3 * (U ^ 20)⁻¹ := by
          intro t ht
          have hsub : (Q + t • u₁ k) - P₁ (k + 1) = (t - l₁ k) • u₁ k := by
            rw [hst₁.2.1]; dsimp only [Q]; module
          rw [hsub,norm_smul,Real.norm_eq_abs,hu1,mul_one]
          have hcl := hclose k hkq
          have h1 : a ≤ l₁ k := min_le_left _ _
          have h2 : l₁ k ≤ b := le_max_left _ _
          have hdiff : b - a = |l₁ k - l₂ k| := by rw [max_sub_min_eq_abs,abs_sub_comm]
          exact abs_le.mpr ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
        have hP1fr : P₁ (k + 1) ∈ frontier Ω := (sd_eq_zero_iff hΩ).mp hst₁.1
        have hsd_in : ∀ t ∈ Icc a b, |sd Ω (Q + t • u₁ k)| ≤ ρ := fun t ht =>
          (abs_sd_le_dist_frontier hΩ hP1fr).trans ((hseg_dist t ht).trans h3U)
        have hφ_cont : ContinuousOn φ (Icc a b) := by
          intro t ht
          have hγc : ContinuousAt (fun s : ℝ => Q + s • u₁ k) t :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          exact (ContinuousAt.comp (g := sd Ω) (f := fun s : ℝ => Q + s • u₁ k)
            (hbd _ (hsd_in t ht)).1.continuousAt hγc).continuousWithinAt
        obtain ⟨c,hc,hder0⟩ := exists_deriv_eq_zero hab hφ_cont (by rw [hφa,hφb])
        have hc_in : c ∈ Icc a b := ⟨hc.1.le,hc.2.le⟩
        have hcd := (hbd _ (hsd_in c hc_in)).1
        have hγd : HasDerivAt (fun t : ℝ => Q + t • u₁ k) (u₁ k) c := by
          have h1 := (hasDerivAt_id c).smul_const (u₁ k)
          rw [one_smul] at h1; exact h1.const_add Q
        have hφ_der : deriv φ c = ⟪u₁ k, gradient (sd Ω) (Q + c • u₁ k)⟫ := by
          have h1 := ((hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt c hγd).deriv
          change deriv (sd Ω ∘ fun t : ℝ => Q + t • u₁ k) c = _
          rw [h1,real_inner_comm,inner_gradient_left]
        have hseg_c : ∀ τ ∈ Icc (0 : ℝ) 1,
            |sd Ω (P₁ (k + 1) + τ • ((Q + c • u₁ k) - P₁ (k + 1)))| ≤ ρ := by
          intro τ hτ
          refine (abs_sd_le_dist_frontier hΩ hP1fr).trans ?_
          rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1]
          exact ((mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans (hseg_dist c hc_in)).trans h3U
        have hlip := grad_sd_lipschitz_seg hbd hseg_c
        have hdiff_grad : ‖gradient (sd Ω) (Q + c • u₁ k) - gradient (sd Ω) (P₁ (k + 1))‖ ≤ 1 / U := by
          have h1 := hlip.trans (mul_le_mul_of_nonneg_left (hseg_dist c hc_in) (by positivity))
          have hU18 : U ^ 3 ≤ U ^ 20 := pow_le_pow_right₀ (by linarith) (by decide)
          have hinv : (U ^ 20)⁻¹ ≤ (U ^ 3)⁻¹ := inv_anti₀ (by positivity) hU18
          have hprod : (d : ℝ) * (M 2 : ℝ) * (3 * (U ^ 20)⁻¹) ≤ U * (U / 10) * (3 * (U ^ 3)⁻¹) := by
            have h1' : (d : ℝ) * (M 2 : ℝ) ≤ U * (U / 10) :=
              mul_le_mul hdU hM2 (Nat.cast_nonneg _) hUpos.le
            exact mul_le_mul h1' (by linarith) (by positivity) (by positivity)
          have hsimp : U * (U / 10) * (3 * (U ^ 3)⁻¹) = (3 / 10) * (1 / U) := by
            field_simp [hUpos.ne']
          have hle : (3 / 10) * (1 / U) ≤ 1 / U := by
            have hpos1 : (0 : ℝ) ≤ 1 / U := by positivity
            linarith
          exact h1.trans (hprod.trans (hsimp ▸ hle))
        have htr_c : 2 / U ≤ |⟪u₁ k, gradient (sd Ω) (P₁ (k + 1))⟫| := by
          simpa [Nat.add_sub_cancel] using htr (k + 1) ⟨Nat.succ_pos _,hkq⟩
        have hgap_tr : |⟪u₁ k, gradient (sd Ω) (Q + c • u₁ k)⟫ - ⟪u₁ k, gradient (sd Ω) (P₁ (k + 1))⟫| ≤ 1 / U := by
          rw [← inner_sub_right]
          exact (abs_real_inner_le_norm _ _).trans (by rw [hu1,one_mul]; exact hdiff_grad)
        rw [hφ_der] at hder0
        rw [hder0,zero_sub,abs_neg] at hgap_tr
        have hpos1 : (0 : ℝ) < 1 / U := by positivity
        linarith [show 2 / U = 2 * (1 / U) by ring]
      have hP_eq : P₁ (k + 1) = P₂ (k + 1) := by rw [hst₁.2.1,hst₂.2.1,hQeq,hl_eq,hueq]
      have hu_eq : u₁ (k + 1) = u₂ (k + 1) := by rw [hst₁.2.2,hst₂.2.2,hP_eq,hueq]
      refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact ihl i h
        · exact hl_eq
      · rcases eq_or_lt_of_le hi.2 with rfl | h
        · exact hP_eq
        · exact ihP i ⟨hi.1,Nat.lt_succ_iff.mp h⟩
      · rcases eq_or_lt_of_le hi with rfl | h
        · exact hu_eq
        · exact ihu i (Nat.lt_succ_iff.mp h)
  exact hstep q le_rfl

/-- Local smooth implicit bounce step on the actual wall `sd Ω = 0`. -/
private theorem implicit_sd_step {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {z : Input d} {Q u : Input d → V d} {l0 : ℝ} {y : V d}
    (hQ : ContDiffAt ℝ ∞ Q z) (hu : ContDiffAt ℝ ∞ u z)
    (hy : y = Q z + l0 • u z) (hyfr : y ∈ frontier Ω)
    (htr : ⟪u z, gradient (sd Ω) y⟫ ≠ 0) :
    ∃ (l : Input d → ℝ) (P u' : Input d → V d),
      l z = l0 ∧ P z = y ∧
      ContDiffAt ℝ ∞ l z ∧ ContDiffAt ℝ ∞ P z ∧ ContDiffAt ℝ ∞ u' z ∧
      ∀ᶠ w in 𝓝 z,
        sd Ω (P w) = 0 ∧
        P w = Q w + l w • u w ∧
        u' w = u w - (2 * ⟪u w, gradient (sd Ω) (P w)⟫ / ‖gradient (sd Ω) (P w)‖ ^ 2) •
          gradient (sd Ω) (P w) := by
  have hr : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hyfr
  let F : Input d × ℝ → ℝ := fun p => sd Ω (Q p.1 + p.2 • u p.1)
  have hF : ContDiffAt ℝ ∞ F (z, l0) :=
    (hy ▸ hr).comp (z, l0)
      ((hQ.comp (z, l0) contDiffAt_fst).add (contDiffAt_snd.smul (hu.comp (z, l0) contDiffAt_fst)))
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1 : HasFDerivAt (fun t : ℝ => Q z + t • u z)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (u z)) l0 :=
    ((hasFDerivAt_id l0).smul_const (u z)).const_add (Q z)
  have h2 := ((hy ▸ hr).differentiableAt hne).hasFDerivAt.comp l0 h1
  have he := ((hF.differentiableAt hne).hasFDerivAt.comp l0
    (hasFDerivAt_prodMk_right z l0)).unique h2
  have hinv : (fderiv ℝ F (z, l0) ∘L ContinuousLinearMap.inr ℝ (Input d) ℝ).IsInvertible := by
    apply Variation.scalar_invertible
    change (fderiv ℝ F (z, l0) (0, 1)) ≠ 0
    have hcomp : fderiv ℝ F (z, l0) (0, 1) =
        (fderiv ℝ F (z, l0) ∘L ContinuousLinearMap.inr ℝ (Input d) ℝ) 1 := rfl
    rw [hcomp,he]
    have hev : ((fderiv ℝ (sd Ω) (Q z + l0 • u z)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (u z))) 1 = ⟪u z, gradient (sd Ω) y⟫ := by
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply,one_smul,← hy,real_inner_comm,gradient,
        InnerProductSpace.toDual_symm_apply]
    rw [hev]; exact htr
  let l : Input d → ℝ := hF.implicitFunction hne hinv
  have hl_s : ContDiffAt ℝ ∞ l z := hF.contDiffAt_implicitFunction hne hinv
  have hl_z : l z = l0 := hF.implicitFunction_apply_self hne hinv
  let P : Input d → V d := fun w => Q w + l w • u w
  have hP_s : ContDiffAt ℝ ∞ P z := hQ.add (hl_s.smul hu)
  have hP_z : P z = y := by simp [P,hl_z,hy]
  have hg_s : ContDiffAt ℝ ∞ (gradient (sd Ω)) y :=
    (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp y (hr.fderiv_right (by simp))
  have hgP_s : ContDiffAt ℝ ∞ (fun w => gradient (sd Ω) (P w)) z := (hP_z ▸ hg_s).comp z hP_s
  have hgn : ‖gradient (sd Ω) y‖ = 1 := by
    have := normal_norm hΩ hyfr; rwa [normal,norm_neg] at this
  have hgn_ne : ‖gradient (sd Ω) (P z)‖ ^ 2 ≠ 0 := by rw [hP_z,hgn]; norm_num
  have hgn_s : ContDiffAt ℝ ∞ (fun w => ‖gradient (sd Ω) (P w)‖ ^ 2) z := hgP_s.norm_sq ℝ
  let u' : Input d → V d := fun w =>
    u w - (2 * ⟪u w, gradient (sd Ω) (P w)⟫ / ‖gradient (sd Ω) (P w)‖ ^ 2) • gradient (sd Ω) (P w)
  have hu'_s : ContDiffAt ℝ ∞ u' z :=
    hu.sub (((contDiffAt_const.mul (hu.inner ℝ hgP_s)).div hgn_s hgn_ne).smul hgP_s)
  refine ⟨l,P,u',hl_z,hP_z,hl_s,hP_s,hu'_s,?_⟩
  have hFz : F (z, l0) = 0 := by simp [F,← hy,sd_boundary hyfr]
  have htend : Tendsto (fun w => (w, l w)) (𝓝 z) (𝓝 (z, l0)) :=
    hl_z ▸ continuousAt_id.prodMk_nhds hl_s.continuousAt
  filter_upwards [htend.eventually (hF.eventually_apply_eq_iff_implicitFunction hne hinv)] with w hw
  rw [hFz] at hw
  exact ⟨hw.mpr rfl,rfl,rfl⟩

/-- Local smooth implicit hit-chain construction around a transverse chain at `z`. -/
private theorem local_sd_branch {d q : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {z : Input d} {l₀ : ℕ → ℝ} {P₀ u₀ : ℕ → V d}
    (hc : HitChain Ω q z l₀ P₀ u₀)
    (htr : ∀ i ∈ Icc 1 q, ⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫ ≠ 0) :
    ∃ (l : ℕ → Input d → ℝ) (P u : ℕ → Input d → V d),
      (∀ w, u 0 w = initial (d := d) (Jet.slope d w)) ∧
      (∀ i < q, l i z = l₀ i ∧ ContDiffAt ℝ ∞ (l i) z) ∧
      (∀ i ∈ Icc 1 q, P i z = P₀ i ∧ ContDiffAt ℝ ∞ (P i) z) ∧
      (∀ i ≤ q, u i z = u₀ i ∧ ContDiffAt ℝ ∞ (u i) z) ∧
      ∀ᶠ w in 𝓝 z,
        ∀ i ∈ Icc 1 q,
          sd Ω (P i w) = 0 ∧
          P i w = (if i = 1 then position d w else P (i - 1) w) + l (i - 1) w • u (i - 1) w ∧
          u i w = u (i - 1) w -
            (2 * ⟪u (i - 1) w, gradient (sd Ω) (P i w)⟫ / ‖gradient (sd Ω) (P i w)‖ ^ 2) •
              gradient (sd Ω) (P i w) := by
  have hd := hΩ.1
  let u0f : Input d → V d := fun w => initial (d := d) (Jet.slope d w)
  have hu0_s : ContDiffAt ℝ ∞ u0f z := by
    have : u0f = fun w => initial (d := d) (slopeMap d w) := funext fun w => by simp [u0f,slope_eq]
    rw [this]; exact (initial_smooth (by omega)).contDiffAt.comp z (slopeMap d).contDiff.contDiffAt
  have hpos_s : ContDiffAt ℝ ∞ (position d) z := by
    have : position d = posMap d := funext position_eq
    rw [this]; exact (posMap d).contDiff.contDiffAt
  have hbuild : ∀ k ≤ q,
      ∃ (l : ℕ → Input d → ℝ) (P u : ℕ → Input d → V d),
        (∀ w, u 0 w = u0f w) ∧
        (∀ i < k, l i z = l₀ i ∧ ContDiffAt ℝ ∞ (l i) z) ∧
        (∀ i ∈ Icc 1 k, P i z = P₀ i ∧ ContDiffAt ℝ ∞ (P i) z) ∧
        (∀ i ≤ k, u i z = u₀ i ∧ ContDiffAt ℝ ∞ (u i) z) ∧
        ∀ᶠ w in 𝓝 z,
          ∀ i ∈ Icc 1 k,
            sd Ω (P i w) = 0 ∧
            P i w = (if i = 1 then position d w else P (i - 1) w) + l (i - 1) w • u (i - 1) w ∧
            u i w = u (i - 1) w -
              (2 * ⟪u (i - 1) w, gradient (sd Ω) (P i w)⟫ / ‖gradient (sd Ω) (P i w)‖ ^ 2) •
                gradient (sd Ω) (P i w) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ _ => 0,fun _ _ => 0,fun _ => u0f,fun _ => rfl,
        fun _ hi => by omega,fun _ hi => by have := hi.1; have := hi.2; omega,
        fun i hi => by have := Nat.le_zero.mp hi; subst this; exact ⟨hc.1.symm,hu0_s⟩,
        Eventually.of_forall fun _ _ hi => by have := hi.1; have := hi.2; omega⟩
    | succ k ih =>
      intro hkq
      obtain ⟨lp,Pp,up,hu0p,hlp,hPp,hup,hlocp⟩ := ih (Nat.le_of_succ_le hkq)
      have hst := hc.2 (k + 1) ⟨Nat.succ_pos _,hkq⟩
      rw [Nat.add_sub_cancel] at hst
      let Q : Input d → V d := if k = 0 then position d else Pp k
      have hQ_s : ContDiffAt ℝ ∞ Q z := by
        dsimp only [Q]; split_ifs with hk0
        · exact hpos_s
        · exact (hPp k ⟨by omega,le_rfl⟩).2
      have hQ_z : Q z = if k + 1 = 1 then position d z else P₀ k := by
        dsimp only [Q]; split_ifs with hk0 hk1 hk1
        · rfl
        · omega
        · omega
        · exact (hPp k ⟨by omega,le_rfl⟩).1
      have huk_s : ContDiffAt ℝ ∞ (up k) z := (hup k le_rfl).2
      have huk_z : up k z = u₀ k := (hup k le_rfl).1
      have hy : P₀ (k + 1) = Q z + l₀ k • up k z := by
        rw [hQ_z,huk_z]; exact hst.2.1
      have hyfr : P₀ (k + 1) ∈ frontier Ω := (sd_eq_zero_iff hΩ).mp hst.1
      have htr' : ⟪up k z, gradient (sd Ω) (P₀ (k + 1))⟫ ≠ 0 := by
        rw [huk_z]; simpa [Nat.add_sub_cancel] using htr (k + 1) ⟨Nat.succ_pos _,hkq⟩
      obtain ⟨lnew,Pnew,unew,hlz,hPz,hl_s,hP_s,hu'_s,hloc⟩ :=
        implicit_sd_step hΩ hQ_s huk_s hy hyfr htr'
      let l' : ℕ → Input d → ℝ := fun i => if i = k then lnew else lp i
      let P' : ℕ → Input d → V d := fun i => if i = k + 1 then Pnew else Pp i
      let u' : ℕ → Input d → V d := fun i => if i = k + 1 then unew else up i
      refine ⟨l',P',u',fun w => by simp [u',hu0p],fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · simp [l',h.ne,hlp i h]
        · simp [l',hlz,hl_s]
      · rcases eq_or_lt_of_le hi.2 with rfl | h
        · simp [P',hPz,hP_s]
        · simp [P',h.ne,hPp i ⟨hi.1,Nat.lt_succ_iff.mp h⟩]
      · rcases eq_or_lt_of_le hi with rfl | h
        · simp only [u',↓reduceIte]
          refine ⟨?_,hu'_s⟩
          have hlocz := hloc.self_of_nhds
          rw [hlocz.2.2,huk_z,hPz,← reflect_normal_eq_grad hΩ hyfr,← hst.2.2]
        · simp [u',h.ne,hup i (Nat.lt_succ_iff.mp h)]
      · filter_upwards [hlocp,hloc] with w hwp hwn
        intro i hi
        rcases eq_or_lt_of_le hi.2 with rfl | h
        · have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          have hQeq : (if k + 1 = 1 then position d w else P' k w) = Q w := by
            dsimp only [Q,P']; by_cases hk0 : k = 0 <;> simp [hk0]
          simp only [P',u',l',hsub,↓reduceIte]
          have hne : k ≠ k + 1 := by omega
          simp only [P',hne,↓reduceIte] at hQeq ⊢
          rw [hQeq]; exact hwn
        · have hlt : i ≤ k := Nat.lt_succ_iff.mp h
          have hm1 : i - 1 ≠ k := by have := hi.1; omega
          have hm2 : i - 1 ≠ k + 1 := by omega
          simp only [P',u',l',h.ne,hm1,hm2,↓reduceIte]
          exact hwp i ⟨hi.1,hlt⟩
  exact hbuild q le_rfl

/-- Expand a multilinear map applied to `(v, e, ..., e)` in the standard basis to bound it by `bounded`. -/
private theorem multilinear_diag_cons_le {m j : ℕ} {g : V m → ℝ} {w e v : V m} {B : ℝ}
    (hb : bounded g w (j + 1) B) :
    |iteratedFDeriv ℝ (j + 1) g w (Fin.cons v (fun _ : Fin j => e))| ≤
      (∑ t : Fin m, |e t|) ^ j * (∑ t : Fin m, |v t|) * B := by
  let M : V m [×(j + 1)]→L[ℝ] ℝ := iteratedFDeriv ℝ (j + 1) g w
  let vec : Fin (j + 1) → V m := Fin.cons v (fun _ : Fin j => e)
  have hMexp : M vec = ∑ I : Fin (j + 1) → Fin m,
      (∏ r : Fin (j + 1), vec r (I r)) * M (fun r => axis (I r)) := by
    have hmap := M.map_sum (α := fun _ : Fin (j + 1) => Fin m)
      (fun r t => vec r t • axis t)
    have hvec : (fun r : Fin (j + 1) => ∑ t : Fin m, vec r t • axis t) = vec :=
      funext fun r => (expand_axis (vec r)).symm
    rw [hvec] at hmap
    rw [hmap]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [M.map_smul_univ (fun r => vec r (I r)) (fun r => axis (I r)),smul_eq_mul]
  have hsum_abs : ∑ I : Fin (j + 1) → Fin m, ∏ r : Fin (j + 1), |vec r (I r)| =
      ∏ r : Fin (j + 1), ∑ t : Fin m, |vec r t| :=
    (Fintype.prod_sum (fun (r : Fin (j + 1)) (t : Fin m) => |vec r t|)).symm
  have hprod_eval : ∏ r : Fin (j + 1), ∑ t : Fin m, |vec r t| =
      (∑ t : Fin m, |e t|) ^ j * (∑ t : Fin m, |v t|) := by
    rw [Fin.prod_univ_succ]
    simp [vec,mul_comm]
  calc |M vec|
      = |∑ I : Fin (j + 1) → Fin m, (∏ r : Fin (j + 1), vec r (I r)) * M (fun r => axis (I r))| := by
        rw [hMexp]
    _ ≤ ∑ I : Fin (j + 1) → Fin m, |(∏ r : Fin (j + 1), vec r (I r)) * M (fun r => axis (I r))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I : Fin (j + 1) → Fin m, (∏ r : Fin (j + 1), |vec r (I r)|) * B := by
        refine Finset.sum_le_sum fun I _ => ?_
        rw [abs_mul,Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (hb (j + 1) le_rfl I)
          (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ I : Fin (j + 1) → Fin m, ∏ r : Fin (j + 1), |vec r (I r)|) * B :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ t : Fin m, |e t|) ^ j * (∑ t : Fin m, |v t|) * B := by rw [hsum_abs,hprod_eval]

/-! ## Cube continuation helpers -/

/-- A hit chain at `w` within displacement `δ` of a reference chain `(l₀, P₀, u₀)`. -/
private def GoodAt {d : ℕ} (Ω : Set (V d)) (q : ℕ)
    (l₀ : ℕ → ℝ) (P₀ u₀ : ℕ → V d) (w : Input d)
    (l : ℕ → ℝ) (P u : ℕ → V d) (δ : ℝ) : Prop :=
  HitChain Ω q w l P u ∧
  (∀ i < q, |l i - l₀ i| ≤ δ) ∧
  (∀ i ∈ Icc 1 q, ‖P i - P₀ i‖ ≤ δ) ∧
  (∀ i ≤ q, ‖u i - u₀ i‖ ≤ δ)

/-- Existence of a nearby hit chain within `(U ^ 21)⁻¹`. -/
private def HasGood {d : ℕ} (Ω : Set (V d)) (q : ℕ) (U : ℝ)
    (l₀ : ℕ → ℝ) (P₀ u₀ : ℕ → V d) (w : Input d) : Prop :=
  ∃ l P u, GoodAt Ω q l₀ P₀ u₀ w l P u (U ^ 21)⁻¹

/-- Global chosen branch on a cube via `Classical.choose`. -/
private def cubeBranch {d : ℕ} (Ω : Set (V d)) (q : ℕ) (U : ℝ)
    (z₀ : Input d) (l₀ : ℕ → ℝ) (P₀ u₀ : ℕ → V d) : Branch d :=
  { z := z₀
    r := fun _ => sd Ω
    P := fun i w => if h : HasGood Ω q U l₀ P₀ u₀ w then h.choose_spec.choose i else 0
    u := fun i w => if h : HasGood Ω q U l₀ P₀ u₀ w then h.choose_spec.choose_spec.choose i else 0
    l := fun i w => if h : HasGood Ω q U l₀ P₀ u₀ w then h.choose i else 0 }

private lemma cubeBranch_good {d : ℕ} {Ω : Set (V d)} {q : ℕ} {U : ℝ}
    {z₀ : Input d} {l₀ : ℕ → ℝ} {P₀ u₀ : ℕ → V d} {w : Input d}
    (hw : HasGood Ω q U l₀ P₀ u₀ w) :
    let T := cubeBranch Ω q U z₀ l₀ P₀ u₀
    GoodAt Ω q l₀ P₀ u₀ w (fun i => T.l i w) (fun i => T.P i w) (fun i => T.u i w) (U ^ 21)⁻¹ := by
  dsimp only
  have hl : (fun i => (cubeBranch Ω q U z₀ l₀ P₀ u₀).l i w) = hw.choose :=
    funext fun i => by simp [cubeBranch,hw]
  have hP : (fun i => (cubeBranch Ω q U z₀ l₀ P₀ u₀).P i w) = hw.choose_spec.choose :=
    funext fun i => by simp [cubeBranch,hw]
  have hu : (fun i => (cubeBranch Ω q U z₀ l₀ P₀ u₀).u i w) = hw.choose_spec.choose_spec.choose :=
    funext fun i => by simp [cubeBranch,hw]
  rw [hl,hP,hu]; exact hw.choose_spec.choose_spec.choose_spec

private lemma cube_l1_norm {d : ℕ} {a b : Fin (d + (d - 1)) → ℝ} {U : ℝ} {D₁ : ℕ}
    (hUpos : 0 < U) (hm1_le : ((d + (d - 1) : ℕ) : ℝ) ≤ 2 * U)
    (hside : ∀ t, b t - a t ≤ (U ^ D₁)⁻¹)
    {w₁ w₂ : Input d} (hw₁ : ∀ t, w₁ t ∈ Icc (a t) (b t)) (hw₂ : ∀ t, w₂ t ∈ Icc (a t) (b t)) :
    (∑ t : Fin (d + (d - 1)), |w₁ t - w₂ t| ≤ 2 * U * (U ^ D₁)⁻¹) ∧
    ‖w₁ - w₂‖ ≤ 2 * U * (U ^ D₁)⁻¹ := by
  have hl1 : ∑ t : Fin (d + (d - 1)), |w₁ t - w₂ t| ≤ 2 * U * (U ^ D₁)⁻¹ := by
    have h1 : ∀ t, |w₁ t - w₂ t| ≤ (U ^ D₁)⁻¹ := fun t =>
      abs_le.mpr ⟨by linarith [(hw₁ t).1,(hw₂ t).2,hside t],by linarith [(hw₁ t).2,(hw₂ t).1,hside t]⟩
    calc ∑ t : Fin (d + (d - 1)), |w₁ t - w₂ t|
        ≤ ∑ _t : Fin (d + (d - 1)), (U ^ D₁)⁻¹ := Finset.sum_le_sum fun t _ => h1 t
      _ = ((d + (d - 1) : ℕ) : ℝ) * (U ^ D₁)⁻¹ := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ 2 * U * (U ^ D₁)⁻¹ := mul_le_mul_of_nonneg_right hm1_le (by positivity)
  refine ⟨hl1,?_⟩
  have hle : ‖w₁ - w₂‖ ≤ ∑ t : Fin (d + (d - 1)), |w₁ t - w₂ t| := by
    have hsq : ‖w₁ - w₂‖ ^ 2 ≤ (∑ t : Fin (d + (d - 1)), |w₁ t - w₂ t|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∀ t : Fin (d + (d - 1)), ‖(w₁ - w₂) t‖ ^ 2 ≤
          |w₁ t - w₂ t| * ∑ s : Fin (d + (d - 1)), |w₁ s - w₂ s| := fun t => by
        rw [Real.norm_eq_abs,PiLp.sub_apply,sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun s => |w₁ s - w₂ s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t))
          (abs_nonneg _)
      calc ∑ t : Fin (d + (d - 1)), ‖(w₁ - w₂) t‖ ^ 2
          ≤ ∑ t : Fin (d + (d - 1)), |w₁ t - w₂ t| * ∑ s, |w₁ s - w₂ s| :=
            Finset.sum_le_sum fun t _ => h1 t
        _ = (∑ t, |w₁ t - w₂ t|) ^ 2 := by rw [← Finset.sum_mul,sq]
    nlinarith [norm_nonneg (w₁ - w₂),Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => abs_nonneg (w₁ t - w₂ t)]
  exact hle.trans hl1

/-- Margins on position, slope, reflection points, lengths, and transversality (`≥ 4 / U`)
whenever `GoodAt ... (U ^ 20)⁻¹` holds on the cube. -/
private lemma cube_margins {d q n : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {M : ℕ → ℕ} {ρ U : ℝ}
    (hM_mono : Monotone M)
    (hbd : ∀ x, |sd Ω x| ≤ ρ → ContDiffAt ℝ ∞ (sd Ω) x ∧ ∀ k, bounded (sd Ω) x k (M k))
    (hU : ((100 + d + q + n : ℕ) : ℝ) ≤ U)
    (hMU : (M (n + 2) : ℝ) ≤ U / 10)
    (hρ : 10 / U ≤ ρ)
    {z₀ w : Input d} (hw_dist : ‖w - z₀‖ ≤ 1)
    {l₀ : ℕ → ℝ} {P₀ u₀ : ℕ → V d}
    (hc₀ : HitChain Ω q z₀ l₀ P₀ u₀)
    (hpos₀ : ‖position d z₀‖ ≤ U / 10)
    (hsl₀ : ‖Jet.slope d z₀‖ ≤ Real.sqrt d)
    (hP₀ : ∀ i ∈ Icc 1 q, ‖P₀ i‖ ≤ U / 10)
    (hl₀ : ∀ i < q, 10 / U ≤ l₀ i ∧ l₀ i ≤ U / 10)
    (htr₀ : ∀ i ∈ Icc 1 q, 10 / U ≤ |⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫|)
    {l : ℕ → ℝ} {P u : ℕ → V d}
    (hg : GoodAt Ω q l₀ P₀ u₀ w l P u (U ^ 20)⁻¹) :
    ‖position d w‖ ≤ U ∧ ‖Jet.slope d w‖ ≤ 2 * Real.sqrt d ∧
    ∀ i ∈ Icc 1 q, ‖P i‖ ≤ U ∧ U⁻¹ ≤ l (i - 1) ∧ l (i - 1) ≤ U ∧
      4 / U ≤ |⟪u (i - 1), gradient (sd Ω) (P i)⟫| := by
  have hd : 2 ≤ d := hΩ.1
  have hU100 : (100 : ℝ) ≤ U := le_trans (by exact_mod_cast (show 100 ≤ 100 + d + q + n by omega)) hU
  have hU1 : (1 : ℝ) ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hinv_pos : (0 : ℝ) < 1 / U := by positivity
  have hdU : (d : ℝ) ≤ U := le_trans (by exact_mod_cast (show d ≤ 100 + d + q + n by omega)) hU
  have hM2 : (M 2 : ℝ) ≤ U / 10 :=
    le_trans (by exact_mod_cast hM_mono (show 2 ≤ n + 2 by omega)) hMU
  have hU20_le : (U ^ 20)⁻¹ ≤ 1 / U := by
    rw [one_div]; exact inv_anti₀ hUpos (le_self_pow₀ hU1 (by decide))
  have hpos_le : ‖position d w‖ ≤ U := by
    have hdiff : ‖position d w - position d z₀‖ ≤ ‖w - z₀‖ := by
      have hsq : ‖position d w - position d z₀‖ ^ 2 ≤ ‖w - z₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
        have hinj : ∀ i : Fin d, ‖(position d w - position d z₀) i‖ ^ 2 =
            ‖(w - z₀) ⟨i.val,by omega⟩‖ ^ 2 := fun i => by
          simp [position,coord,show i.val < d + (d - 1) by omega]
        simp_rw [hinj]
        let emb : Fin d ↪ Fin (d + (d - 1)) := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
        have h1 : ∑ i : Fin d, ‖(w - z₀) (emb i)‖ ^ 2 =
            ∑ j ∈ Finset.univ.map emb, ‖(w - z₀) j‖ ^ 2 :=
          (Finset.sum_map Finset.univ emb (fun j => ‖(w - z₀) j‖ ^ 2)).symm
        exact h1.trans_le (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
      nlinarith [norm_nonneg (position d w - position d z₀),norm_nonneg (w - z₀)]
    have htri : ‖position d w‖ ≤ ‖position d z₀‖ + ‖position d w - position d z₀‖ := by
      simpa [add_comm] using norm_add_le (position d w - position d z₀) (position d z₀)
    linarith
  have hsl_le : ‖Jet.slope d w‖ ≤ 2 * Real.sqrt d := by
    have hdiff : ‖Jet.slope d w - Jet.slope d z₀‖ ≤ ‖w - z₀‖ := by
      have hsq : ‖Jet.slope d w - Jet.slope d z₀‖ ^ 2 ≤ ‖w - z₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
        have hinj : ∀ i : Fin (d - 1), ‖(Jet.slope d w - Jet.slope d z₀) i‖ ^ 2 =
            ‖(w - z₀) ⟨d + i.val,by omega⟩‖ ^ 2 := fun i => by
          simp [Jet.slope,coord]
        simp_rw [hinj]
        let emb : Fin (d - 1) ↪ Fin (d + (d - 1)) :=
          ⟨fun i => ⟨d + i.val,by omega⟩,fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
        have h1 : ∑ i : Fin (d - 1), ‖(w - z₀) (emb i)‖ ^ 2 =
            ∑ j ∈ Finset.univ.map emb, ‖(w - z₀) j‖ ^ 2 :=
          (Finset.sum_map Finset.univ emb (fun j => ‖(w - z₀) j‖ ^ 2)).symm
        exact h1.trans_le (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
      nlinarith [norm_nonneg (Jet.slope d w - Jet.slope d z₀),norm_nonneg (w - z₀)]
    have htri : ‖Jet.slope d w‖ ≤ ‖Jet.slope d z₀‖ + ‖Jet.slope d w - Jet.slope d z₀‖ := by
      simpa [add_comm] using norm_add_le (Jet.slope d w - Jet.slope d z₀) (Jet.slope d z₀)
    have hsqd : (1 : ℝ) ≤ Real.sqrt d := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
    linarith
  refine ⟨hpos_le,hsl_le,fun i hi => ?_⟩
  have hi1 : i - 1 < q := by have := hi.1; have := hi.2; omega
  have hPd := hg.2.2.1 i hi
  have hld := hg.2.1 (i - 1) hi1
  have hud := hg.2.2.2 (i - 1) (le_of_lt hi1)
  have hPnorm : ‖P i‖ ≤ U := by
    have htri : ‖P i‖ ≤ ‖P₀ i‖ + ‖P i - P₀ i‖ := by
      simpa [add_comm] using norm_add_le (P i - P₀ i) (P₀ i)
    have h20_1' : (U ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hU1)
    linarith [hP₀ i hi]
  have hll := hl₀ (i - 1) hi1
  have hl_lo : U⁻¹ ≤ l (i - 1) := by
    have h1 := (abs_le.mp hld).1
    linarith [show 10 / U = 10 * (1 / U) by ring,show U⁻¹ = 1 / U by ring]
  have hl_hi : l (i - 1) ≤ U := by
    have h1 := (abs_le.mp hld).2
    have h20_1' : (U ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hU1)
    linarith
  have hP0fr : P₀ i ∈ frontier Ω := (sd_eq_zero_iff hΩ).mp (hc₀.2 i hi).1
  have h1U_le_ρ : 1 / U ≤ ρ := by linarith [show 10 / U = 10 * (1 / U) by ring]
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, |sd Ω (P₀ i + τ • (P i - P₀ i))| ≤ ρ := by
    intro τ hτ
    refine (abs_sd_le_dist_frontier hΩ hP0fr).trans ?_
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hPd).trans (hU20_le.trans h1U_le_ρ)
  have hglip : ‖gradient (sd Ω) (P i) - gradient (sd Ω) (P₀ i)‖ ≤ 1 / U := by
    have h1 := (grad_sd_lipschitz_seg hbd hseg).trans
      (mul_le_mul_of_nonneg_left hPd (by positivity))
    have hU18 : U ^ 3 ≤ U ^ 20 := pow_le_pow_right₀ hU1 (by decide)
    have hinv : (U ^ 20)⁻¹ ≤ (U ^ 3)⁻¹ := inv_anti₀ (by positivity) hU18
    have hprod : (d : ℝ) * (M 2 : ℝ) * (U ^ 20)⁻¹ ≤ U * (U / 10) * (U ^ 3)⁻¹ :=
      mul_le_mul (mul_le_mul hdU hM2 (Nat.cast_nonneg _) hUpos.le) hinv (by positivity) (by positivity)
    have hsimp : U * (U / 10) * (U ^ 3)⁻¹ = (1 / 10) * (1 / U) := by field_simp [hUpos.ne']
    have hle : (1 / 10) * (1 / U) ≤ 1 / U := by linarith
    exact h1.trans (hprod.trans (hsimp ▸ hle))
  have hu1 : ‖u (i - 1)‖ = 1 := hitChain_unit_u hΩ hg.1 (i - 1) (le_of_lt hi1)
  have hg0_norm : ‖gradient (sd Ω) (P₀ i)‖ = 1 := by
    have := normal_norm hΩ hP0fr; rwa [normal,norm_neg] at this
  have htr_diff : |⟪u (i - 1), gradient (sd Ω) (P i)⟫ - ⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫| ≤ 2 / U := by
    have hsp : ⟪u (i - 1), gradient (sd Ω) (P i)⟫ - ⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫ =
        ⟪u (i - 1), gradient (sd Ω) (P i) - gradient (sd Ω) (P₀ i)⟫ +
        ⟪u (i - 1) - u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫ := by
      rw [inner_sub_right,inner_sub_left]; ring
    rw [hsp]
    calc |⟪u (i - 1), gradient (sd Ω) (P i) - gradient (sd Ω) (P₀ i)⟫ +
          ⟪u (i - 1) - u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫|
        ≤ |⟪u (i - 1), gradient (sd Ω) (P i) - gradient (sd Ω) (P₀ i)⟫| +
          |⟪u (i - 1) - u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫| := abs_add_le _ _
      _ ≤ ‖u (i - 1)‖ * ‖gradient (sd Ω) (P i) - gradient (sd Ω) (P₀ i)‖ +
          ‖u (i - 1) - u₀ (i - 1)‖ * ‖gradient (sd Ω) (P₀ i)‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ 1 * (1 / U) + (1 / U) * 1 := by
          rw [hu1,hg0_norm]; gcongr; exact hud.trans hU20_le
      _ = 2 / U := by ring
  have htr_i : 4 / U ≤ |⟪u (i - 1), gradient (sd Ω) (P i)⟫| := by
    have h1 := htr₀ i hi
    have h2 := abs_sub_abs_le_abs_sub ⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫
      ⟪u (i - 1), gradient (sd Ω) (P i)⟫
    rw [abs_sub_comm] at h2
    linarith [show 10 / U = 10 * (1 / U) by ring,show 4 / U = 4 * (1 / U) by ring,
      show 2 / U = 2 * (1 / U) by ring]
  exact ⟨hPnorm,hl_lo,hl_hi,htr_i⟩

/-- Uniqueness of `cubeBranch` against any hit chain within `(U ^ 20)⁻¹`. -/
private lemma cubeBranch_unique {d q n : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {M : ℕ → ℕ} {ρ U : ℝ}
    (hM_mono : Monotone M)
    (hbd : ∀ x, |sd Ω x| ≤ ρ → ContDiffAt ℝ ∞ (sd Ω) x ∧ ∀ k, bounded (sd Ω) x k (M k))
    (hU : ((100 + d + q + n : ℕ) : ℝ) ≤ U)
    (hMU : (M (n + 2) : ℝ) ≤ U / 10)
    (hρ : 10 / U ≤ ρ)
    {z₀ w : Input d} (hw_dist : ‖w - z₀‖ ≤ 1)
    {l₀ : ℕ → ℝ} {P₀ u₀ : ℕ → V d}
    (hc₀ : HitChain Ω q z₀ l₀ P₀ u₀)
    (hpos₀ : ‖position d z₀‖ ≤ U / 10)
    (hsl₀ : ‖Jet.slope d z₀‖ ≤ Real.sqrt d)
    (hP₀ : ∀ i ∈ Icc 1 q, ‖P₀ i‖ ≤ U / 10)
    (hl₀ : ∀ i < q, 10 / U ≤ l₀ i ∧ l₀ i ≤ U / 10)
    (htr₀ : ∀ i ∈ Icc 1 q, 10 / U ≤ |⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫|)
    (hg : HasGood Ω q U l₀ P₀ u₀ w)
    {l₁ : ℕ → ℝ} {P₁ u₁ : ℕ → V d}
    (hc₁ : HitChain Ω q w l₁ P₁ u₁)
    (hcl₁ : ∀ m < q, |l₁ m - l₀ m| ≤ (U ^ 20)⁻¹) :
    let T := cubeBranch Ω q U z₀ l₀ P₀ u₀
    (∀ m < q, l₁ m = T.l m w) ∧
    (∀ m ∈ Icc 1 q, P₁ m = T.P m w) ∧
    (∀ m ≤ q, u₁ m = T.u m w) := by
  dsimp only
  let T := cubeBranch Ω q U z₀ l₀ P₀ u₀
  have hU1 : (1 : ℝ) ≤ U := le_trans (by exact_mod_cast (show 1 ≤ 100 + d + q + n by omega)) hU
  have hUpos : 0 < U := by linarith
  have hinv_pos : (0 : ℝ) < 1 / U := by positivity
  have hTg : GoodAt Ω q l₀ P₀ u₀ w (fun i => T.l i w) (fun i => T.P i w) (fun i => T.u i w) (U ^ 21)⁻¹ :=
    cubeBranch_good hg
  have h21_20 : (U ^ 21)⁻¹ ≤ (U ^ 20)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hU1 (by decide))
  have hTg20 : GoodAt Ω q l₀ P₀ u₀ w (fun i => T.l i w) (fun i => T.P i w) (fun i => T.u i w) (U ^ 20)⁻¹ :=
    ⟨hTg.1,fun i hi => (hTg.2.1 i hi).trans h21_20,
     fun i hi => (hTg.2.2.1 i hi).trans h21_20,fun i hi => (hTg.2.2.2 i hi).trans h21_20⟩
  have hm := cube_margins hΩ hM_mono hbd hU hMU hρ hw_dist hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀ hTg20
  have htr2 : ∀ i ∈ Icc 1 q, 2 / U ≤ |⟪T.u (i - 1) w, gradient (sd Ω) (T.P i w)⟫| := fun i hi => by
    have h4 := (hm.2.2 i hi).2.2.2
    linarith [show 4 / U = 4 * (1 / U) by ring,show 2 / U = 2 * (1 / U) by ring]
  have hclose : ∀ i < q, |T.l i w - l₁ i| ≤ 3 * (U ^ 20)⁻¹ := fun i hi => by
    have h1 := (hTg.2.1 i hi).trans h21_20
    have h2 := hcl₁ i hi
    calc |T.l i w - l₁ i| = |(T.l i w - l₀ i) - (l₁ i - l₀ i)| := by ring_nf
      _ ≤ |T.l i w - l₀ i| + |l₁ i - l₀ i| := abs_sub _ _
      _ ≤ (U ^ 20)⁻¹ + (U ^ 20)⁻¹ := add_le_add h1 h2
      _ ≤ 3 * (U ^ 20)⁻¹ := by linarith [show (0 : ℝ) ≤ (U ^ 20)⁻¹ by positivity]
  obtain ⟨e1,e2,e3⟩ := hitChain_unique hΩ hM_mono hbd hU hMU hρ hTg.1 hc₁ htr2 hclose
  exact ⟨fun m hm' => (e1 m hm').symm,fun m hm' => (e2 m hm').symm,fun m hm' => (e3 m hm').symm⟩

/-- Local smoothness and `smoothBox` for `cubeBranch` around any `w` with `GoodAt ... (U ^ 22)⁻¹`. -/
private lemma cube_local_smooth {d q n : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {M : ℕ → ℕ} {ρ U : ℝ}
    (hM_mono : Monotone M)
    (hbd : ∀ x, |sd Ω x| ≤ ρ → ContDiffAt ℝ ∞ (sd Ω) x ∧ ∀ k, bounded (sd Ω) x k (M k))
    (hU : ((100 + d + q + n : ℕ) : ℝ) ≤ U)
    (hMU : (M (n + 2) : ℝ) ≤ U / 10)
    (hρ : 10 / U ≤ ρ)
    {z₀ w : Input d} (hw_dist : ‖w - z₀‖ ≤ 1)
    {l₀ : ℕ → ℝ} {P₀ u₀ : ℕ → V d}
    (hc₀ : HitChain Ω q z₀ l₀ P₀ u₀)
    (hpos₀ : ‖position d z₀‖ ≤ U / 10)
    (hsl₀ : ‖Jet.slope d z₀‖ ≤ Real.sqrt d)
    (hP₀ : ∀ i ∈ Icc 1 q, ‖P₀ i‖ ≤ U / 10)
    (hl₀ : ∀ i < q, 10 / U ≤ l₀ i ∧ l₀ i ≤ U / 10)
    (htr₀ : ∀ i ∈ Icc 1 q, 10 / U ≤ |⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫|)
    {l : ℕ → ℝ} {P u : ℕ → V d}
    (hg22 : GoodAt Ω q l₀ P₀ u₀ w l P u (U ^ 22)⁻¹) :
    let T := cubeBranch Ω q U z₀ l₀ P₀ u₀
    (∀ᶠ w' in 𝓝 w, HasGood Ω q U l₀ P₀ u₀ w') ∧
    smoothBox {T with z := w} q n U := by
  dsimp only
  let T := cubeBranch Ω q U z₀ l₀ P₀ u₀
  have hU100 : (100 : ℝ) ≤ U := le_trans (by exact_mod_cast (show 100 ≤ 100 + d + q + n by omega)) hU
  have hU1 : (1 : ℝ) ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hinv_pos : (0 : ℝ) < 1 / U := by positivity
  have h22_21 : (U ^ 22)⁻¹ < (U ^ 21)⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by linarith) (by decide))
  have h21_20 : (U ^ 21)⁻¹ ≤ (U ^ 20)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hU1 (by decide))
  have hg20 : GoodAt Ω q l₀ P₀ u₀ w l P u (U ^ 20)⁻¹ :=
    ⟨hg22.1,fun i hi => (hg22.2.1 i hi).trans (h22_21.le.trans h21_20),
     fun i hi => (hg22.2.2.1 i hi).trans (h22_21.le.trans h21_20),
     fun i hi => (hg22.2.2.2 i hi).trans (h22_21.le.trans h21_20)⟩
  have hm := cube_margins hΩ hM_mono hbd hU hMU hρ hw_dist hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀ hg20
  have htr_ne : ∀ i ∈ Icc 1 q, ⟪u (i - 1), gradient (sd Ω) (P i)⟫ ≠ 0 := fun i hi h0 => by
    have h1 := (hm.2.2 i hi).2.2.2; rw [h0,abs_zero] at h1
    linarith [show 4 / U = 4 * (1 / U) by ring]
  obtain ⟨ll,Pl,ul,hu0l,hll,hPl,hul,hlocl⟩ := local_sd_branch hΩ hg22.1 htr_ne
  have hnear_l : ∀ᶠ w' in 𝓝 w, ∀ i < q, |ll i w' - l₀ i| ≤ (U ^ 21)⁻¹ := by
    have hall : ∀ i ∈ (Finset.range q : Set ℕ), ∀ᶠ w' in 𝓝 w, |ll i w' - l₀ i| < (U ^ 21)⁻¹ := by
      intro i hi; have hi' := Finset.mem_range.mp hi
      have hc : ContinuousAt (fun w' => |ll i w' - l₀ i|) w :=
        ((hll i hi').2.continuousAt.sub continuousAt_const).abs
      exact hc.eventually (gt_mem_nhds (by dsimp only; rw [(hll i hi').1]; exact lt_of_le_of_lt (hg22.2.1 i hi') h22_21))
    exact ((Finset.range q).finite_toSet.eventually_all.mpr hall).mono fun w' hw' i hi =>
      (hw' i (Finset.mem_range.mpr hi)).le
  have hnear_P : ∀ᶠ w' in 𝓝 w, ∀ i ∈ Icc 1 q, ‖Pl i w' - P₀ i‖ ≤ (U ^ 21)⁻¹ := by
    have hall : ∀ i ∈ Icc 1 q, ∀ᶠ w' in 𝓝 w, ‖Pl i w' - P₀ i‖ < (U ^ 21)⁻¹ := by
      intro i hi
      have hc : ContinuousAt (fun w' => ‖Pl i w' - P₀ i‖) w :=
        ((hPl i hi).2.continuousAt.sub continuousAt_const).norm
      exact hc.eventually (gt_mem_nhds (by dsimp only; rw [(hPl i hi).1]; exact lt_of_le_of_lt (hg22.2.2.1 i hi) h22_21))
    exact ((Set.finite_Icc 1 q).eventually_all.mpr hall).mono fun w' hw' i hi => (hw' i hi).le
  have hnear_u : ∀ᶠ w' in 𝓝 w, ∀ i ≤ q, ‖ul i w' - u₀ i‖ ≤ (U ^ 21)⁻¹ := by
    have hall : ∀ i ∈ Icc 0 q, ∀ᶠ w' in 𝓝 w, ‖ul i w' - u₀ i‖ < (U ^ 21)⁻¹ := by
      intro i hi
      have hc : ContinuousAt (fun w' => ‖ul i w' - u₀ i‖) w :=
        ((hul i hi.2).2.continuousAt.sub continuousAt_const).norm
      exact hc.eventually (gt_mem_nhds (by dsimp only; rw [(hul i hi.2).1]; exact lt_of_le_of_lt (hg22.2.2.2 i hi.2) h22_21))
    exact ((Set.finite_Icc 0 q).eventually_all.mpr hall).mono fun w' hw' i hi =>
      (hw' i ⟨Nat.zero_le _,hi⟩).le
  have hgood_ev : ∀ᶠ w' in 𝓝 w, GoodAt Ω q l₀ P₀ u₀ w' (fun i => ll i w') (fun i => Pl i w') (fun i => ul i w') (U ^ 21)⁻¹ := by
    filter_upwards [hlocl,hnear_l,hnear_P,hnear_u] with w' h1 h2 h3 h4
    refine ⟨⟨hu0l w',fun i hi => ?_⟩,h2,h3,h4⟩
    have hst := h1 i hi
    refine ⟨hst.1,hst.2.1,?_⟩
    rw [reflect_normal_eq_grad hΩ ((sd_eq_zero_iff hΩ).mp hst.1)]
    exact hst.2.2
  have htr_ev : ∀ᶠ w' in 𝓝 w, ∀ i ∈ Icc 1 q, 2 / U ≤ |⟪ul (i - 1) w', gradient (sd Ω) (Pl i w')⟫| := by
    have hall : ∀ i ∈ Icc 1 q, ∀ᶠ w' in 𝓝 w, 2 / U < |⟪ul (i - 1) w', gradient (sd Ω) (Pl i w')⟫| := by
      intro i hi
      have hi1 : i - 1 ≤ q := by have := hi.1; have := hi.2; omega
      have hPi_fr : Pl i w ∈ frontier Ω := by
        rw [(hPl i hi).1]; exact (sd_eq_zero_iff hΩ).mp (hg22.1.2 i hi).1
      have hg_c : ContinuousAt (gradient (sd Ω)) (Pl i w) :=
        (InnerProductSpace.toDual ℝ (V d)).symm.continuous.continuousAt.comp
          ((hΩ.2.2.2.2 _ hPi_fr).continuousAt_fderiv (by simp))
      have hc : ContinuousAt (fun w' => |⟪ul (i - 1) w', gradient (sd Ω) (Pl i w')⟫|) w :=
        (((hul (i - 1) hi1).2.continuousAt).inner (hg_c.comp (hPl i hi).2.continuousAt)).abs
      have hstrict : 2 / U < |⟪ul (i - 1) w, gradient (sd Ω) (Pl i w)⟫| := by
        rw [(hul (i - 1) hi1).1,(hPl i hi).1]
        have h4 := (hm.2.2 i hi).2.2.2
        linarith [show 4 / U = 4 * (1 / U) by ring,show 2 / U = 2 * (1 / U) by ring]
      exact hc.eventually (lt_mem_nhds hstrict)
    exact ((Set.finite_Icc 1 q).eventually_all.mpr hall).mono fun w' hw' i hi => (hw' i hi).le
  have hTeq_ev : ∀ᶠ w' in 𝓝 w,
      (∀ i < q, T.l i w' = ll i w') ∧ (∀ i ∈ Icc 1 q, T.P i w' = Pl i w') ∧
      (∀ i ≤ q, T.u i w' = ul i w') := by
    filter_upwards [hgood_ev,htr_ev] with w' hgw' htw'
    have hHas : HasGood Ω q U l₀ P₀ u₀ w' := ⟨fun i => ll i w',fun i => Pl i w',fun i => ul i w',hgw'⟩
    have hTg := cubeBranch_good (z₀ := z₀) hHas
    have hcl : ∀ i < q, |ll i w' - T.l i w'| ≤ 3 * (U ^ 20)⁻¹ := fun i hi => by
      calc |ll i w' - T.l i w'| = |(ll i w' - l₀ i) - (T.l i w' - l₀ i)| := by ring_nf
        _ ≤ |ll i w' - l₀ i| + |T.l i w' - l₀ i| := abs_sub _ _
        _ ≤ (U ^ 21)⁻¹ + (U ^ 21)⁻¹ := add_le_add (hgw'.2.1 i hi) (hTg.2.1 i hi)
        _ ≤ 3 * (U ^ 20)⁻¹ := by linarith [show (0 : ℝ) ≤ (U ^ 20)⁻¹ by positivity]
    obtain ⟨e1,e2,e3⟩ := hitChain_unique hΩ hM_mono hbd hU hMU hρ hgw'.1 hTg.1 htw' hcl
    exact ⟨fun i hi => (e1 i hi).symm,fun i hi => (e2 i hi).symm,fun i hi => (e3 i hi).symm⟩
  refine ⟨hgood_ev.mono fun w' hw' => ⟨_,_,_,hw'⟩,?_⟩
  refine ⟨hm.1,hm.2.1,hTeq_ev.mono fun w' hw' => by rw [hw'.2.2 0 (Nat.zero_le q),hu0l w'],
    fun i hi => ?_⟩
  have hi1 : i - 1 < q := by have := hi.1; have := hi.2; omega
  have hT_z := hTeq_ev.self_of_nhds
  have hPw : T.P i w = P i := by rw [hT_z.2.1 i hi,(hPl i hi).1]
  have hlw : T.l (i - 1) w = l (i - 1) := by rw [hT_z.1 (i - 1) hi1,(hll (i - 1) hi1).1]
  have huw : T.u (i - 1) w = u (i - 1) := by rw [hT_z.2.2 (i - 1) (le_of_lt hi1),(hul (i - 1) (le_of_lt hi1)).1]
  have hPfr : T.P i w ∈ frontier Ω := hPw ▸ (sd_eq_zero_iff hΩ).mp (hg22.1.2 i hi).1
  have hsd0 : |sd Ω (T.P i w)| ≤ ρ := by
    rw [sd_boundary hPfr,abs_zero]; linarith [show 10 / U = 10 * (1 / U) by ring]
  have hbd_r : bounded (sd Ω) (T.P i w) (n + 2) U :=
    bounded_mono (by linarith : (M (n + 2) : ℝ) ≤ U) ((hbd _ hsd0).2 (n + 2))
  have hgn : ‖gradient (sd Ω) (T.P i w)‖ = 1 := by
    have := normal_norm hΩ hPfr; rwa [normal,norm_neg] at this
  have hmi := hm.2.2 i hi
  have htr_i : U⁻¹ ≤ |⟪T.u (i - 1) w, gradient (sd Ω) (T.P i w)⟫| := by
    rw [huw,hPw]
    linarith [hmi.2.2.2,show 4 / U = 4 * (1 / U) by ring,show U⁻¹ = 1 / U by ring]
  have hl_s : ContDiffAt ℝ ∞ (T.l (i - 1)) w :=
    (hll (i - 1) hi1).2.congr_of_eventuallyEq (hTeq_ev.mono fun w' hw' => hw'.1 (i - 1) hi1)
  have hP_s : ContDiffAt ℝ ∞ (T.P i) w :=
    (hPl i hi).2.congr_of_eventuallyEq (hTeq_ev.mono fun w' hw' => hw'.2.1 i hi)
  have hu_s : ContDiffAt ℝ ∞ (T.u i) w :=
    (hul i hi.2).2.congr_of_eventuallyEq (hTeq_ev.mono fun w' hw' => hw'.2.2 i hi.2)
  refine ⟨(hbd _ hsd0).1,hbd_r,hgn,hPw ▸ hmi.1,hlw ▸ hmi.2.1,hlw ▸ hmi.2.2.1,htr_i,
    hl_s,hP_s,hu_s,?_⟩
  filter_upwards [hTeq_ev,hlocl] with w' hTeq hloc'
  have hst := hloc' i hi
  have hQeq : (if i = 1 then position d w' else T.P (i - 1) w') =
      (if i = 1 then position d w' else Pl (i - 1) w') := by
    split_ifs with hi1'
    · rfl
    · exact hTeq.2.1 (i - 1) ⟨by have := hi.1; omega,by have := hi.2; omega⟩
  rw [hTeq.2.1 i hi,hQeq,hTeq.1 (i - 1) hi1,hTeq.2.2 (i - 1) (le_of_lt hi1),hTeq.2.2 i hi.2]
  exact hst

/-- 1D Lipschitz bootstrap on `[0, τ]` along `γ s = z₀ + s • (w - z₀)`. -/
private lemma cube_segment_lipschitz {d q n A : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {M : ℕ → ℕ} {ρ U : ℝ}
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hA : A ∈ exponents d q n)
    (hM_mono : Monotone M)
    (hbd : ∀ x, |sd Ω x| ≤ ρ → ContDiffAt ℝ ∞ (sd Ω) x ∧ ∀ k, bounded (sd Ω) x k (M k))
    (hU : ((100 + d + q + n : ℕ) : ℝ) ≤ U)
    (hMU : (M (n + 2) : ℝ) ≤ U / 10)
    (hρ : 10 / U ≤ ρ)
    {z₀ w : Input d}
    (hw_l1 : ∑ t : Fin (d + (d - 1)), |w t - z₀ t| ≤ 2 * U * (U ^ (10 * A + 10 * n + 100))⁻¹)
    (hw_norm : ‖w - z₀‖ ≤ 1)
    {l₀ : ℕ → ℝ} {P₀ u₀ : ℕ → V d}
    (hc₀ : HitChain Ω q z₀ l₀ P₀ u₀)
    (hpos₀ : ‖position d z₀‖ ≤ U / 10)
    (hsl₀ : ‖Jet.slope d z₀‖ ≤ Real.sqrt d)
    (hP₀ : ∀ i ∈ Icc 1 q, ‖P₀ i‖ ≤ U / 10)
    (hl₀ : ∀ i < q, 10 / U ≤ l₀ i ∧ l₀ i ≤ U / 10)
    (htr₀ : ∀ i ∈ Icc 1 q, 10 / U ≤ |⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫|)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hall : ∀ s ∈ Icc 0 τ, ∃ l P u, GoodAt Ω q l₀ P₀ u₀ (z₀ + s • (w - z₀)) l P u (U ^ 22)⁻¹) :
    let T := cubeBranch Ω q U z₀ l₀ P₀ u₀
    let γ : ℝ → Input d := fun s => z₀ + s • (w - z₀)
    (∀ i < q, ∀ s₁ ∈ Icc 0 τ, ∀ s₂ ∈ Icc 0 τ, |T.l i (γ s₂) - T.l i (γ s₁)| ≤ (U ^ 25)⁻¹ * |s₂ - s₁|) ∧
    (∀ i ∈ Icc 1 q, ∀ s₁ ∈ Icc 0 τ, ∀ s₂ ∈ Icc 0 τ, ‖T.P i (γ s₂) - T.P i (γ s₁)‖ ≤ (U ^ 25)⁻¹ * |s₂ - s₁|) ∧
    (∀ i ≤ q, ∀ s₁ ∈ Icc 0 τ, ∀ s₂ ∈ Icc 0 τ, ‖T.u i (γ s₂) - T.u i (γ s₁)‖ ≤ (U ^ 25)⁻¹ * |s₂ - s₁|) := by
  dsimp only
  let T := cubeBranch Ω q U z₀ l₀ P₀ u₀
  let γ : ℝ → Input d := fun s => z₀ + s • (w - z₀)
  let D₁ : ℕ := 10 * A + 10 * n + 100
  have hd : 2 ≤ d := hΩ.1
  have hU100 : (100 : ℝ) ≤ U := le_trans (by exact_mod_cast (show 100 ≤ 100 + d + q + n by omega)) hU
  have hU1 : (1 : ℝ) ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hdU : (d : ℝ) ≤ U := le_trans (by exact_mod_cast (show d ≤ 100 + d + q + n by omega)) hU
  have hU_boot : 2 * U * (U ^ D₁)⁻¹ * U ^ A ≤ (U ^ 25)⁻¹ / (d : ℝ) := by
    have hpow : (d : ℝ) * (2 * U * U ^ A) ≤ U ^ (A + 3) := by
      have h1 : (d : ℝ) * (2 * U) ≤ U ^ 3 := by
        have : 2 * (d : ℝ) ≤ U ^ 2 := by nlinarith
        nlinarith
      calc (d : ℝ) * (2 * U * U ^ A) = ((d : ℝ) * (2 * U)) * U ^ A := by ring
        _ ≤ U ^ 3 * U ^ A := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = U ^ (A + 3) := by rw [← pow_add,add_comm]
    have hpow2 : U ^ (A + 3) * U ^ 25 ≤ U ^ D₁ := by
      rw [← pow_add]; exact pow_le_pow_right₀ hU1 (by dsimp only [D₁]; omega)
    have hprod : (d : ℝ) * (2 * U * U ^ A) * U ^ 25 ≤ U ^ D₁ :=
      (mul_le_mul_of_nonneg_right hpow (by positivity)).trans hpow2
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < d)]
    have h1 := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ U ^ D₁))
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ U ^ 25))
    have hne1 : U ^ D₁ ≠ 0 := by positivity
    have hne2 : U ^ 25 ≠ 0 := by positivity
    have hlhs : (d : ℝ) * (2 * U * U ^ A) * U ^ 25 * (U ^ D₁)⁻¹ * (U ^ 25)⁻¹ =
        2 * U * (U ^ D₁)⁻¹ * U ^ A * (d : ℝ) := by field_simp [hne1,hne2]
    have hrhs : U ^ D₁ * (U ^ D₁)⁻¹ * (U ^ 25)⁻¹ = (U ^ 25)⁻¹ := by field_simp [hne1,hne2]
    linarith
  have hγ_dist : ∀ s ∈ Icc 0 τ, ‖γ s - z₀‖ ≤ 1 := fun s hs => by
    have hs1 : s ≤ 1 := hs.2.trans hτ.2
    rw [show γ s - z₀ = s • (w - z₀) by simp [γ],norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans hw_norm
  have hsb : ∀ s ∈ Icc 0 τ, smoothBox {T with z := γ s} q n U := fun s hs => by
    obtain ⟨l,P,u,hg⟩ := hall s hs
    exact (cube_local_smooth hΩ hM_mono hbd hU hMU hρ (hγ_dist s hs) hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀ hg).2
  have hup : ∀ s ∈ Icc 0 τ, ∀ f ∈ outputs {T with z := γ s} q, bounded f (γ s) 1 (U ^ A) :=
    fun s hs f hf => bounded_le_order (by omega)
      ((smoothBox_exponents hd hq hA hU (hsb s hs)).1 f hf)
  have hlip_scalar : ∀ {f : Input d → ℝ},
      (∀ s ∈ Icc 0 τ, ContDiffAt ℝ ∞ f (γ s) ∧ bounded f (γ s) 1 (U ^ A)) →
      ∀ s₁ ∈ Icc 0 τ, ∀ s₂ ∈ Icc 0 τ,
        |f (γ s₂) - f (γ s₁)| ≤ (2 * U * (U ^ D₁)⁻¹ * U ^ A) * |s₂ - s₁| := by
    intro f hfb s₁ hs₁ s₂ hs₂
    have hdiff : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun t => f (γ t))
        (fderiv ℝ f (γ s) (w - z₀)) (Icc 0 τ) s := fun s hs => by
      have hγd : HasDerivAt γ (w - z₀) s := by
        have h1 := (hasDerivAt_id s).smul_const (w - z₀)
        rw [one_smul] at h1; exact h1.const_add z₀
      exact (((hfb s hs).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hγd).hasDerivWithinAt
    have hbd_der : ∀ s ∈ Icc 0 τ, ‖fderiv ℝ f (γ s) (w - z₀)‖ ≤ 2 * U * (U ^ D₁)⁻¹ * U ^ A := by
      intro s hs
      rw [Real.norm_eq_abs]
      have h1 := multilinear_diag_cons_le (j := 0) (e := 0) (v := w - z₀) (hfb s hs).2
      have heq : iteratedFDeriv ℝ 1 f (γ s) (Fin.cons (w - z₀) (fun _ : Fin 0 => (0 : Input d))) =
          fderiv ℝ f (γ s) (w - z₀) := by
        rw [iteratedFDeriv_one_apply]; rfl
      rw [heq,pow_zero,one_mul] at h1
      have hl1' : ∑ t : Fin (d + (d - 1)), |(w - z₀) t| ≤ 2 * U * (U ^ D₁)⁻¹ := by
        simpa [PiLp.sub_apply] using hw_l1
      exact h1.trans (mul_le_mul_of_nonneg_right hl1' (by positivity))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff hbd_der (convex_Icc 0 τ) hs₁ hs₂
    simpa [Real.norm_eq_abs,dist_eq_norm] using hmvt
  have hvec_lip : ∀ {F : Input d → V d},
      (∀ j : Fin d, ∀ s ∈ Icc 0 τ, ContDiffAt ℝ ∞ (fun x => F x j) (γ s) ∧
        bounded (fun x => F x j) (γ s) 1 (U ^ A)) →
      ∀ s₁ ∈ Icc 0 τ, ∀ s₂ ∈ Icc 0 τ, ‖F (γ s₂) - F (γ s₁)‖ ≤ (U ^ 25)⁻¹ * |s₂ - s₁| := by
    intro F hF s₁ hs₁ s₂ hs₂
    have hc : ∀ j : Fin d, |F (γ s₂) j - F (γ s₁) j| ≤ ((U ^ 25)⁻¹ / (d : ℝ)) * |s₂ - s₁| := fun j =>
      (hlip_scalar (hF j) s₁ hs₁ s₂ hs₂).trans
        (mul_le_mul_of_nonneg_right hU_boot (abs_nonneg _))
    have hsq : ‖F (γ s₂) - F (γ s₁)‖ ^ 2 ≤ ((U ^ 25)⁻¹ * |s₂ - s₁|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∀ j : Fin d, ‖(F (γ s₂) - F (γ s₁)) j‖ ^ 2 ≤ (((U ^ 25)⁻¹ / (d : ℝ)) * |s₂ - s₁|) ^ 2 :=
        fun j => by
          rw [Real.norm_eq_abs,PiLp.sub_apply]
          nlinarith [hc j,abs_nonneg (F (γ s₂) j - F (γ s₁) j),
            show 0 ≤ ((U ^ 25)⁻¹ / (d : ℝ)) * |s₂ - s₁| by positivity]
      calc ∑ j : Fin d, ‖(F (γ s₂) - F (γ s₁)) j‖ ^ 2
          ≤ ∑ _j : Fin d, (((U ^ 25)⁻¹ / (d : ℝ)) * |s₂ - s₁|) ^ 2 := Finset.sum_le_sum fun j _ => h1 j
        _ = (d : ℝ) * (((U ^ 25)⁻¹ / (d : ℝ)) * |s₂ - s₁|) ^ 2 := by simp
        _ = (d : ℝ)⁻¹ * ((U ^ 25)⁻¹ * |s₂ - s₁|) ^ 2 := by
            have hd0 : (d : ℝ) ≠ 0 := by positivity
            field_simp [hd0]
        _ ≤ 1 * ((U ^ 25)⁻¹ * |s₂ - s₁|) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
        _ = ((U ^ 25)⁻¹ * |s₂ - s₁|) ^ 2 := one_mul _
    nlinarith [norm_nonneg (F (γ s₂) - F (γ s₁)),show 0 ≤ (U ^ 25)⁻¹ * |s₂ - s₁| by positivity]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hdiv_le : (U ^ 25)⁻¹ / (d : ℝ) ≤ (U ^ 25)⁻¹ := div_le_self (by positivity) hd1
  refine ⟨fun i hi s₁ hs₁ s₂ hs₂ => ?_,fun i hi => hvec_lip fun j s hs => ?_,fun i hi => hvec_lip fun j s hs => ?_⟩
  · have hl_fb : ∀ s ∈ Icc 0 τ, ContDiffAt ℝ ∞ (T.l i) (γ s) ∧ bounded (T.l i) (γ s) 1 (U ^ A) := fun s hs => by
      have hst := (hsb s hs).2.2.2 (i + 1) ⟨Nat.succ_pos _,hi⟩
      rw [Nat.add_sub_cancel] at hst
      exact ⟨hst.2.2.2.2.2.2.2.1,hup s hs (T.l i) (Or.inl ⟨i,hi,rfl⟩)⟩
    exact (hlip_scalar hl_fb s₁ hs₁ s₂ hs₂).trans
      (mul_le_mul_of_nonneg_right (hU_boot.trans hdiv_le) (abs_nonneg _))
  · have hst := (hsb s hs).2.2.2 i hi
    exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp (γ s) hst.2.2.2.2.2.2.2.2.1,
      hup s hs _ (Or.inr (Or.inr (Or.inl ⟨i,hi,j,rfl⟩)))⟩
  · have hu_s : ContDiffAt ℝ ∞ (T.u i) (γ s) := by
      cases i with
      | zero =>
        have hs0 : ContDiffAt ℝ ∞ (fun x => initial (d := d) (Jet.slope d x)) (γ s) := by
          have : (fun x => initial (d := d) (Jet.slope d x)) = fun x => initial (d := d) (slopeMap d x) :=
            funext fun x => by simp [slope_eq]
          rw [this]; exact (initial_smooth (by omega)).contDiffAt.comp (γ s) (slopeMap d).contDiff.contDiffAt
        exact hs0.congr_of_eventuallyEq (hsb s hs).2.2.1
      | succ k => exact ((hsb s hs).2.2.2 (k + 1) ⟨Nat.succ_pos _,hi⟩).2.2.2.2.2.2.2.2.2.1
    exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp (γ s) hu_s,
      hup s hs _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,j,rfl⟩))))⟩

/-- Open-closed 1D continuation from `z₀` to any `w ∈ Q`, yielding `GoodAt w ... (U ^ 25)⁻¹`. -/
private lemma cube_point_good {d q n A : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {M : ℕ → ℕ} {ρ U : ℝ}
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hA : A ∈ exponents d q n)
    (hM_mono : Monotone M)
    (hbd : ∀ x, |sd Ω x| ≤ ρ → ContDiffAt ℝ ∞ (sd Ω) x ∧ ∀ k, bounded (sd Ω) x k (M k))
    (hU : ((100 + d + q + n : ℕ) : ℝ) ≤ U)
    (hMU : (M (n + 2) : ℝ) ≤ U / 10)
    (hρ : 10 / U ≤ ρ)
    {z₀ w : Input d}
    (hw_l1 : ∑ t : Fin (d + (d - 1)), |w t - z₀ t| ≤ 2 * U * (U ^ (10 * A + 10 * n + 100))⁻¹)
    (hw_norm : ‖w - z₀‖ ≤ 1)
    {l₀ : ℕ → ℝ} {P₀ u₀ : ℕ → V d}
    (hc₀ : HitChain Ω q z₀ l₀ P₀ u₀)
    (hpos₀ : ‖position d z₀‖ ≤ U / 10)
    (hsl₀ : ‖Jet.slope d z₀‖ ≤ Real.sqrt d)
    (hP₀ : ∀ i ∈ Icc 1 q, ‖P₀ i‖ ≤ U / 10)
    (hl₀ : ∀ i < q, 10 / U ≤ l₀ i ∧ l₀ i ≤ U / 10)
    (htr₀ : ∀ i ∈ Icc 1 q, 10 / U ≤ |⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫|) :
    let T := cubeBranch Ω q U z₀ l₀ P₀ u₀
    GoodAt Ω q l₀ P₀ u₀ w (fun i => T.l i w) (fun i => T.P i w) (fun i => T.u i w) (U ^ 25)⁻¹ := by
  dsimp only
  let T := cubeBranch Ω q U z₀ l₀ P₀ u₀
  let γ : ℝ → Input d := fun τ => z₀ + τ • (w - z₀)
  have hd : 2 ≤ d := hΩ.1
  have hU100 : (100 : ℝ) ≤ U := le_trans (by exact_mod_cast (show 100 ≤ 100 + d + q + n by omega)) hU
  have hU1 : (1 : ℝ) ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hinv_pos : (0 : ℝ) < 1 / U := by positivity
  have h25_22 : (U ^ 25)⁻¹ < (U ^ 22)⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by linarith) (by decide))
  have h22_21 : (U ^ 22)⁻¹ ≤ (U ^ 21)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hU1 (by decide))
  have h25_20 : (U ^ 25)⁻¹ ≤ (U ^ 20)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hU1 (by decide))
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ_dist : ∀ τ ∈ Icc (0 : ℝ) 1, ‖γ τ - z₀‖ ≤ 1 := fun τ hτ => by
    rw [show γ τ - z₀ = τ • (w - z₀) by simp [γ],norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hw_norm
  let E : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Icc 0 τ, ∃ l P u, GoodAt Ω q l₀ P₀ u₀ (γ s) l P u (U ^ 22)⁻¹}
  have h0E : (0 : ℝ) ∈ E := by
    refine ⟨left_mem_Icc.mpr zero_le_one,fun s hs => ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    refine ⟨l₀,P₀,u₀,by simpa [γ] using hc₀,fun _ _ => by simp; positivity,
      fun _ _ => by simp; positivity,fun _ _ => by simp; positivity⟩
  have hEbdd : BddAbove E := ⟨1,fun _ hx => hx.1.2⟩
  let τs : ℝ := sSup E
  have hτs_in : τs ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hEbdd h0E,csSup_le ⟨0,h0E⟩ fun _ hx => hx.1.2⟩
  have hTz0 : (∀ i < q, T.l i z₀ = l₀ i) ∧ (∀ i ∈ Icc 1 q, T.P i z₀ = P₀ i) ∧
      (∀ i ≤ q, T.u i z₀ = u₀ i) := by
    have hg0 : HasGood Ω q U l₀ P₀ u₀ z₀ := ⟨l₀,P₀,u₀,hc₀,fun _ _ => by simp; positivity,
      fun _ _ => by simp; positivity,fun _ _ => by simp; positivity⟩
    have hz0d : ‖z₀ - z₀‖ ≤ 1 := by simp
    obtain ⟨e1,e2,e3⟩ := cubeBranch_unique hΩ hM_mono hbd hU hMU hρ hz0d hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀ hg0 hc₀
      fun _ _ => by simp; positivity
    exact ⟨fun i hi => (e1 i hi).symm,fun i hi => (e2 i hi).symm,fun i hi => (e3 i hi).symm⟩
  have hτs_good : GoodAt Ω q l₀ P₀ u₀ (γ τs)
      (fun i => T.l i (γ τs)) (fun i => T.P i (γ τs)) (fun i => T.u i (γ τs)) (U ^ 25)⁻¹ ∧
      τs ∈ E := by
    by_cases hτ0 : τs = 0
    · have hg0 : GoodAt Ω q l₀ P₀ u₀ (γ τs)
          (fun i => T.l i (γ τs)) (fun i => T.P i (γ τs)) (fun i => T.u i (γ τs)) (U ^ 25)⁻¹ := by
        rw [hτ0]; simp only [γ,zero_smul,add_zero]
        refine ⟨⟨by dsimp only; rw [hTz0.2.2 0 (Nat.zero_le q)]; exact hc₀.1,fun i hi => ?_⟩,
          fun i hi => by dsimp only; rw [hTz0.1 i hi]; simp; positivity,
          fun i hi => by dsimp only; rw [hTz0.2.1 i hi]; simp; positivity,
          fun i hi => by dsimp only; rw [hTz0.2.2 i hi]; simp; positivity⟩
        dsimp only
        have hi1 : i - 1 < q := by have := hi.1; have := hi.2; omega
        have hst := hc₀.2 i hi
        have hQeq : (if i = 1 then position d z₀ else T.P (i - 1) z₀) =
            (if i = 1 then position d z₀ else P₀ (i - 1)) := by
          split_ifs with h1
          · rfl
          · exact hTz0.2.1 (i - 1) ⟨by have := hi.1; omega,by have := hi.2; omega⟩
        rw [hTz0.2.1 i hi,hQeq,hTz0.1 (i - 1) hi1,hTz0.2.2 (i - 1) (le_of_lt hi1),hTz0.2.2 i hi.2]
        exact hst
      exact ⟨hg0,hτ0 ▸ h0E⟩
    · have hτpos : 0 < τs := lt_of_le_of_ne hτs_in.1 (Ne.symm hτ0)
      have hlt_E : ∀ s ∈ Ico 0 τs, ∃ l P u, GoodAt Ω q l₀ P₀ u₀ (γ s) l P u (U ^ 22)⁻¹ := by
        intro s hs
        obtain ⟨t,htE,hst⟩ := exists_lt_of_lt_csSup ⟨0,h0E⟩ hs.2
        exact htE.2 s ⟨hs.1,hst.le⟩
      let seq : ℕ → ℝ := fun k => τs * (k + 1 : ℝ) / (k + 2 : ℝ)
      have hseq_mem : ∀ k, seq k ∈ Ico 0 τs := fun k => by
        dsimp only [seq]
        have h2 : (0 : ℝ) < k + 2 := by positivity
        refine ⟨by positivity,(div_lt_iff₀ h2).mpr (by nlinarith)⟩
      have hseq_tend : Tendsto seq atTop (𝓝 τs) := by
        have hseq_eq : seq = fun k : ℕ => τs - τs / (k + 2 : ℝ) := funext fun k => by
          dsimp only [seq]; field_simp [show (k + 2 : ℝ) ≠ 0 by positivity]; ring
        rw [hseq_eq]
        have h2 : Tendsto (fun k : ℕ => τs / (k + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h2
      have hseq_lip : ∀ k₁ k₂ : ℕ,
          (∀ i < q, |T.l i (γ (seq k₂)) - T.l i (γ (seq k₁))| ≤ (U ^ 25)⁻¹ * |seq k₂ - seq k₁|) ∧
          (∀ i ∈ Icc 1 q, ‖T.P i (γ (seq k₂)) - T.P i (γ (seq k₁))‖ ≤ (U ^ 25)⁻¹ * |seq k₂ - seq k₁|) ∧
          (∀ i ≤ q, ‖T.u i (γ (seq k₂)) - T.u i (γ (seq k₁))‖ ≤ (U ^ 25)⁻¹ * |seq k₂ - seq k₁|) := by
        intro k₁ k₂
        let m := max (seq k₁) (seq k₂)
        have hm_in : m ∈ Ico 0 τs := ⟨le_trans (hseq_mem k₁).1 (le_max_left _ _),
          max_lt (hseq_mem k₁).2 (hseq_mem k₂).2⟩
        have hm01 : m ∈ Icc 0 1 := ⟨hm_in.1,hm_in.2.le.trans hτs_in.2⟩
        have hboot := cube_segment_lipschitz hΩ hq hn hA hM_mono hbd hU hMU hρ hw_l1 hw_norm
          hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀ hm01 fun s hs => hlt_E s ⟨hs.1,lt_of_le_of_lt hs.2 hm_in.2⟩
        exact ⟨fun i hi => hboot.1 i hi _ ⟨(hseq_mem k₁).1,le_max_left _ _⟩ _ ⟨(hseq_mem k₂).1,le_max_right _ _⟩,
          fun i hi => hboot.2.1 i hi _ ⟨(hseq_mem k₁).1,le_max_left _ _⟩ _ ⟨(hseq_mem k₂).1,le_max_right _ _⟩,
          fun i hi => hboot.2.2 i hi _ ⟨(hseq_mem k₁).1,le_max_left _ _⟩ _ ⟨(hseq_mem k₂).1,le_max_right _ _⟩⟩
      have hseq_cauchy : CauchySeq seq := hseq_tend.cauchySeq
      have hlim_l : ∀ i < q, ∃ Lval : ℝ, Tendsto (fun k => T.l i (γ (seq k))) atTop (𝓝 Lval) := by
        intro i hi
        have hc : CauchySeq (fun k => T.l i (γ (seq k))) := by
          rw [Metric.cauchySeq_iff] at hseq_cauchy ⊢
          intro ε hε
          obtain ⟨N,hN⟩ := hseq_cauchy (ε * U ^ 25) (by positivity)
          refine ⟨N,fun a ha b hb => ?_⟩
          rw [Real.dist_eq]
          have h2 := hN a ha b hb; rw [Real.dist_eq] at h2
          calc |T.l i (γ (seq a)) - T.l i (γ (seq b))|
              ≤ (U ^ 25)⁻¹ * |seq a - seq b| := (hseq_lip b a).1 i hi
            _ < (U ^ 25)⁻¹ * (ε * U ^ 25) := mul_lt_mul_of_pos_left h2 (by positivity)
            _ = ε := by field_simp [show U ^ 25 ≠ 0 by positivity]
        exact cauchySeq_tendsto_of_complete hc
      have hlim_P : ∀ i ∈ Icc 1 q, ∃ Pval : V d, Tendsto (fun k => T.P i (γ (seq k))) atTop (𝓝 Pval) := by
        intro i hi
        have hc : CauchySeq (fun k => T.P i (γ (seq k))) := by
          rw [Metric.cauchySeq_iff] at hseq_cauchy ⊢
          intro ε hε
          obtain ⟨N,hN⟩ := hseq_cauchy (ε * U ^ 25) (by positivity)
          refine ⟨N,fun a ha b hb => ?_⟩
          rw [dist_eq_norm]
          have h2 := hN a ha b hb; rw [Real.dist_eq] at h2
          calc ‖T.P i (γ (seq a)) - T.P i (γ (seq b))‖
              ≤ (U ^ 25)⁻¹ * |seq a - seq b| := (hseq_lip b a).2.1 i hi
            _ < (U ^ 25)⁻¹ * (ε * U ^ 25) := mul_lt_mul_of_pos_left h2 (by positivity)
            _ = ε := by field_simp [show U ^ 25 ≠ 0 by positivity]
        exact cauchySeq_tendsto_of_complete hc
      have hlim_u : ∀ i ≤ q, ∃ Uval : V d, Tendsto (fun k => T.u i (γ (seq k))) atTop (𝓝 Uval) := by
        intro i hi
        have hc : CauchySeq (fun k => T.u i (γ (seq k))) := by
          rw [Metric.cauchySeq_iff] at hseq_cauchy ⊢
          intro ε hε
          obtain ⟨N,hN⟩ := hseq_cauchy (ε * U ^ 25) (by positivity)
          refine ⟨N,fun a ha b hb => ?_⟩
          rw [dist_eq_norm]
          have h2 := hN a ha b hb; rw [Real.dist_eq] at h2
          calc ‖T.u i (γ (seq a)) - T.u i (γ (seq b))‖
              ≤ (U ^ 25)⁻¹ * |seq a - seq b| := (hseq_lip b a).2.2 i hi
            _ < (U ^ 25)⁻¹ * (ε * U ^ 25) := mul_lt_mul_of_pos_left h2 (by positivity)
            _ = ε := by field_simp [show U ^ 25 ≠ 0 by positivity]
        exact cauchySeq_tendsto_of_complete hc
      let l_lim : ℕ → ℝ := fun i => if h : i < q then (hlim_l i h).choose else 0
      let P_lim : ℕ → V d := fun i => if h : i ∈ Icc 1 q then (hlim_P i h).choose else 0
      let u_lim : ℕ → V d := fun i => if h : i ≤ q then (hlim_u i h).choose else 0
      have hl_t : ∀ i < q, Tendsto (fun k => T.l i (γ (seq k))) atTop (𝓝 (l_lim i)) := fun i hi => by
        simp only [l_lim,hi,↓reduceDIte]; exact (hlim_l i hi).choose_spec
      have hP_t : ∀ i ∈ Icc 1 q, Tendsto (fun k => T.P i (γ (seq k))) atTop (𝓝 (P_lim i)) := fun i hi => by
        simp only [P_lim,hi,↓reduceDIte]; exact (hlim_P i hi).choose_spec
      have hu_t : ∀ i ≤ q, Tendsto (fun k => T.u i (γ (seq k))) atTop (𝓝 (u_lim i)) := fun i hi => by
        simp only [u_lim,hi,↓reduceDIte]; exact (hlim_u i hi).choose_spec
      have hγ_t : Tendsto (fun k => γ (seq k)) atTop (𝓝 (γ τs)) :=
        hγ_cont.continuousAt.tendsto.comp hseq_tend
      have hT_chain : ∀ k, HitChain Ω q (γ (seq k)) (fun i => T.l i (γ (seq k)))
          (fun i => T.P i (γ (seq k))) (fun i => T.u i (γ (seq k))) := fun k => by
        obtain ⟨l,P,u,hg⟩ := hlt_E (seq k) (hseq_mem k)
        exact (cubeBranch_good (z₀ := z₀) ⟨l,P,u,hg.1,fun i hi => (hg.2.1 i hi).trans h22_21,
          fun i hi => (hg.2.2.1 i hi).trans h22_21,fun i hi => (hg.2.2.2 i hi).trans h22_21⟩).1
      have hlim_good : GoodAt Ω q l₀ P₀ u₀ (γ τs) l_lim P_lim u_lim (U ^ 25)⁻¹ := by
        have h0_bound : ∀ k,
            (∀ i < q, |T.l i (γ (seq k)) - l₀ i| ≤ (U ^ 25)⁻¹) ∧
            (∀ i ∈ Icc 1 q, ‖T.P i (γ (seq k)) - P₀ i‖ ≤ (U ^ 25)⁻¹) ∧
            (∀ i ≤ q, ‖T.u i (γ (seq k)) - u₀ i‖ ≤ (U ^ 25)⁻¹) := fun k => by
          have hk01 : seq k ∈ Icc 0 1 := ⟨(hseq_mem k).1,(hseq_mem k).2.le.trans hτs_in.2⟩
          have hboot := cube_segment_lipschitz hΩ hq hn hA hM_mono hbd hU hMU hρ hw_l1 hw_norm
            hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀ hk01 fun s hs => hlt_E s ⟨hs.1,lt_of_le_of_lt hs.2 (hseq_mem k).2⟩
          have hseq_le1 : |seq k - 0| ≤ 1 := by
            rw [sub_zero,abs_of_nonneg (hseq_mem k).1]; exact hk01.2
          refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
          · have h1 := hboot.1 i hi 0 (left_mem_Icc.mpr hk01.1) (seq k) (right_mem_Icc.mpr hk01.1)
            have h0 : T.l i (γ 0) = l₀ i := by simp [γ,hTz0.1 i hi]
            rw [h0] at h1
            exact h1.trans (mul_le_of_le_one_right (by positivity) hseq_le1)
          · have h1 := hboot.2.1 i hi 0 (left_mem_Icc.mpr hk01.1) (seq k) (right_mem_Icc.mpr hk01.1)
            have h0 : T.P i (γ 0) = P₀ i := by simp [γ,hTz0.2.1 i hi]
            rw [h0] at h1
            exact h1.trans (mul_le_of_le_one_right (by positivity) hseq_le1)
          · have h1 := hboot.2.2 i hi 0 (left_mem_Icc.mpr hk01.1) (seq k) (right_mem_Icc.mpr hk01.1)
            have h0 : T.u i (γ 0) = u₀ i := by simp [γ,hTz0.2.2 i hi]
            rw [h0] at h1
            exact h1.trans (mul_le_of_le_one_right (by positivity) hseq_le1)
        have hc_lim : HitChain Ω q (γ τs) l_lim P_lim u_lim := by
          refine ⟨?_,fun i hi => ?_⟩
          · have hu0_c : Continuous (fun x : Input d => initial (d := d) (Jet.slope d x)) := by
              have : (fun x : Input d => initial (d := d) (Jet.slope d x)) =
                  fun x => initial (d := d) (slopeMap d x) := funext fun x => by simp [slope_eq]
              rw [this]; exact (initial_smooth (by omega)).continuous.comp (slopeMap d).continuous
            exact tendsto_nhds_unique (hu_t 0 (Nat.zero_le q))
              ((hu0_c.continuousAt.tendsto.comp hγ_t).congr fun k => ((hT_chain k).1).symm)
          · have hi1 : i - 1 < q := by have := hi.1; have := hi.2; omega
            have hsd_lim : sd Ω (P_lim i) = 0 := by
              have hsd_c : Continuous (sd Ω) :=
                (Metric.continuous_infDist_pt Ωᶜ).sub (Metric.continuous_infDist_pt Ω)
              have ht1 := hsd_c.continuousAt.tendsto.comp (hP_t i hi)
              exact tendsto_nhds_unique (ht1.congr fun k => ((hT_chain k).2 i hi).1) tendsto_const_nhds
            have hP_lim_eq : P_lim i = (if i = 1 then position d (γ τs) else P_lim (i - 1)) +
                l_lim (i - 1) • u_lim (i - 1) := by
              have hQt : Tendsto (fun k => if i = 1 then position d (γ (seq k)) else T.P (i - 1) (γ (seq k)))
                  atTop (𝓝 (if i = 1 then position d (γ τs) else P_lim (i - 1))) := by
                split_ifs with h1
                · have hpos_c : Continuous (position d) := by
                    have : position d = posMap d := funext position_eq
                    rw [this]; exact (posMap d).continuous
                  exact hpos_c.continuousAt.tendsto.comp hγ_t
                · exact hP_t (i - 1) ⟨by have := hi.1; omega,by have := hi.2; omega⟩
              have hrhs := hQt.add ((hl_t (i - 1) hi1).smul (hu_t (i - 1) (le_of_lt hi1)))
              exact tendsto_nhds_unique (hP_t i hi)
                (hrhs.congr fun k => ((hT_chain k).2 i hi).2.1.symm)
            have hu_lim_eq : u_lim i = reflect (normal Ω (P_lim i)) (u_lim (i - 1)) := by
              have hPfr : P_lim i ∈ frontier Ω := (sd_eq_zero_iff hΩ).mp hsd_lim
              have hnt := (normal_continuous hΩ hPfr).tendsto.comp (hP_t i hi)
              have hrt : Tendsto (fun k => reflect (normal Ω (T.P i (γ (seq k)))) (T.u (i - 1) (γ (seq k))))
                  atTop (𝓝 (reflect (normal Ω (P_lim i)) (u_lim (i - 1)))) := by
                unfold reflect
                exact (hu_t (i - 1) (le_of_lt hi1)).sub
                  ((tendsto_const_nhds.mul ((hu_t (i - 1) (le_of_lt hi1)).inner hnt)).smul hnt)
              exact tendsto_nhds_unique (hu_t i hi.2)
                (hrt.congr fun k => ((hT_chain k).2 i hi).2.2.symm)
            exact ⟨hsd_lim,hP_lim_eq,hu_lim_eq⟩
        refine ⟨hc_lim,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
        · exact le_of_tendsto (((hl_t i hi).sub tendsto_const_nhds).abs)
            (Eventually.of_forall fun k => (h0_bound k).1 i hi)
        · exact le_of_tendsto (((hP_t i hi).sub tendsto_const_nhds).norm)
            (Eventually.of_forall fun k => (h0_bound k).2.1 i hi)
        · exact le_of_tendsto (((hu_t i hi).sub tendsto_const_nhds).norm)
            (Eventually.of_forall fun k => (h0_bound k).2.2 i hi)
      have hτs_in_E : τs ∈ E := by
        refine ⟨hτs_in,fun s hs => ?_⟩
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact ⟨l_lim,P_lim,u_lim,hlim_good.1,
            fun i hi => (hlim_good.2.1 i hi).trans h25_22.le,
            fun i hi => (hlim_good.2.2.1 i hi).trans h25_22.le,
            fun i hi => (hlim_good.2.2.2 i hi).trans h25_22.le⟩
        · exact hlt_E s ⟨hs.1,hlt⟩
      have hHas : HasGood Ω q U l₀ P₀ u₀ (γ τs) := ⟨l_lim,P_lim,u_lim,hlim_good.1,
        fun i hi => (hlim_good.2.1 i hi).trans (h25_22.le.trans h22_21),
        fun i hi => (hlim_good.2.2.1 i hi).trans (h25_22.le.trans h22_21),
        fun i hi => (hlim_good.2.2.2 i hi).trans (h25_22.le.trans h22_21)⟩
      obtain ⟨e1,e2,e3⟩ := cubeBranch_unique hΩ hM_mono hbd hU hMU hρ (hγ_dist τs hτs_in)
        hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀ hHas hlim_good.1 fun i hi => (hlim_good.2.1 i hi).trans h25_20
      have hTg25 : GoodAt Ω q l₀ P₀ u₀ (γ τs) (fun i => T.l i (γ τs)) (fun i => T.P i (γ τs))
          (fun i => T.u i (γ τs)) (U ^ 25)⁻¹ := by
        refine ⟨⟨by dsimp only; rw [← e3 0 (Nat.zero_le q)]; exact hlim_good.1.1,fun i hi => ?_⟩,
          fun i hi => by dsimp only; rw [← e1 i hi]; exact hlim_good.2.1 i hi,
          fun i hi => by dsimp only; rw [← e2 i hi]; exact hlim_good.2.2.1 i hi,
          fun i hi => by dsimp only; rw [← e3 i hi]; exact hlim_good.2.2.2 i hi⟩
        dsimp only
        have hi1 : i - 1 < q := by have := hi.1; have := hi.2; omega
        have hst := hlim_good.1.2 i hi
        have hQeq : (if i = 1 then position d (γ τs) else T.P (i - 1) (γ τs)) =
            (if i = 1 then position d (γ τs) else P_lim (i - 1)) := by
          split_ifs with h1
          · rfl
          · exact (e2 (i - 1) ⟨by have := hi.1; omega,by have := hi.2; omega⟩).symm
        rw [← e2 i hi,hQeq,← e1 (i - 1) hi1,← e3 (i - 1) (le_of_lt hi1),← e3 i hi.2]
        exact hst
      exact ⟨hTg25,hτs_in_E⟩
  have hτs_eq1 : τs = 1 := by
    by_contra hlt1
    have hlt : τs < 1 := lt_of_le_of_ne hτs_in.2 hlt1
    have hg25 := hτs_good.1
    have hm := cube_margins hΩ hM_mono hbd hU hMU hρ (hγ_dist τs hτs_in) hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀
      ⟨hg25.1,fun i hi => (hg25.2.1 i hi).trans h25_20,
       fun i hi => (hg25.2.2.1 i hi).trans h25_20,fun i hi => (hg25.2.2.2 i hi).trans h25_20⟩
    have htr_ne : ∀ i ∈ Icc 1 q, ⟪T.u (i - 1) (γ τs), gradient (sd Ω) (T.P i (γ τs))⟫ ≠ 0 :=
      fun i hi h0 => by
        have h1 := (hm.2.2 i hi).2.2.2; rw [h0,abs_zero] at h1
        linarith [show 4 / U = 4 * (1 / U) by ring]
    obtain ⟨ll,Pl,ul,hu0l,hll,hPl,hul,hlocl⟩ := local_sd_branch hΩ hg25.1 htr_ne
    have hnear : ∀ᶠ s in 𝓝 τs, ∃ l P u, GoodAt Ω q l₀ P₀ u₀ (γ s) l P u (U ^ 22)⁻¹ := by
      have hl_ev : ∀ᶠ w' in 𝓝 (γ τs), ∀ i < q, |ll i w' - l₀ i| ≤ (U ^ 22)⁻¹ := by
        have hall : ∀ i ∈ (Finset.range q : Set ℕ), ∀ᶠ w' in 𝓝 (γ τs), |ll i w' - l₀ i| < (U ^ 22)⁻¹ := by
          intro i hi; have hi' := Finset.mem_range.mp hi
          have hc : ContinuousAt (fun w' => |ll i w' - l₀ i|) (γ τs) :=
            ((hll i hi').2.continuousAt.sub continuousAt_const).abs
          exact hc.eventually (gt_mem_nhds (by dsimp only; rw [(hll i hi').1]; exact lt_of_le_of_lt (hg25.2.1 i hi') h25_22))
        exact ((Finset.range q).finite_toSet.eventually_all.mpr hall).mono fun w' hw' i hi =>
          (hw' i (Finset.mem_range.mpr hi)).le
      have hP_ev : ∀ᶠ w' in 𝓝 (γ τs), ∀ i ∈ Icc 1 q, ‖Pl i w' - P₀ i‖ ≤ (U ^ 22)⁻¹ := by
        have hall : ∀ i ∈ Icc 1 q, ∀ᶠ w' in 𝓝 (γ τs), ‖Pl i w' - P₀ i‖ < (U ^ 22)⁻¹ := by
          intro i hi
          have hc : ContinuousAt (fun w' => ‖Pl i w' - P₀ i‖) (γ τs) :=
            ((hPl i hi).2.continuousAt.sub continuousAt_const).norm
          exact hc.eventually (gt_mem_nhds (by dsimp only; rw [(hPl i hi).1]; exact lt_of_le_of_lt (hg25.2.2.1 i hi) h25_22))
        exact ((Set.finite_Icc 1 q).eventually_all.mpr hall).mono fun w' hw' i hi => (hw' i hi).le
      have hu_ev : ∀ᶠ w' in 𝓝 (γ τs), ∀ i ≤ q, ‖ul i w' - u₀ i‖ ≤ (U ^ 22)⁻¹ := by
        have hall : ∀ i ∈ Icc 0 q, ∀ᶠ w' in 𝓝 (γ τs), ‖ul i w' - u₀ i‖ < (U ^ 22)⁻¹ := by
          intro i hi
          have hc : ContinuousAt (fun w' => ‖ul i w' - u₀ i‖) (γ τs) :=
            ((hul i hi.2).2.continuousAt.sub continuousAt_const).norm
          exact hc.eventually (gt_mem_nhds (by dsimp only; rw [(hul i hi.2).1]; exact lt_of_le_of_lt (hg25.2.2.2 i hi.2) h25_22))
        exact ((Set.finite_Icc 0 q).eventually_all.mpr hall).mono fun w' hw' i hi =>
          (hw' i ⟨Nat.zero_le _,hi⟩).le
      have hnear_w : ∀ᶠ w' in 𝓝 (γ τs), ∃ l P u, GoodAt Ω q l₀ P₀ u₀ w' l P u (U ^ 22)⁻¹ := by
        filter_upwards [hlocl,hl_ev,hP_ev,hu_ev] with w' h1 h2 h3 h4
        refine ⟨fun i => ll i w',fun i => Pl i w',fun i => ul i w',⟨hu0l w',fun i hi => ?_⟩,h2,h3,h4⟩
        have hst := h1 i hi
        refine ⟨hst.1,hst.2.1,?_⟩
        rw [reflect_normal_eq_grad hΩ ((sd_eq_zero_iff hΩ).mp hst.1)]
        exact hst.2.2
      exact hγ_cont.continuousAt.eventually hnear_w
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hnear
    let τ₁ := min 1 (τs + δ / 2)
    have hτ₁_gt : τs < τ₁ := lt_min hlt (by linarith)
    have hτ₁_E : τ₁ ∈ E := by
      refine ⟨⟨hτs_in.1.trans hτ₁_gt.le,min_le_left _ _⟩,fun s hs => ?_⟩
      by_cases hsle : s ≤ τs
      · exact hτs_good.2.2 s ⟨hs.1,hsle⟩
      · apply hball
        rw [Real.dist_eq,abs_of_pos (by linarith)]
        have : τ₁ ≤ τs + δ / 2 := min_le_right _ _
        linarith [hs.2]
    exact (le_csSup hEbdd hτ₁_E).not_gt hτ₁_gt
  have hfin := hτs_good.1
  rw [hτs_eq1] at hfin
  simpa [γ] using hfin

/-- Main Section 14.5 + 14.6 cube theorem: continues the branch across an entire cube `Q`,
identifies every other nearby-bin center on `Q`, and preserves a large `j`-th directional
derivative of some defect component uniformly on `Q`. -/
theorem cube_branch_continuation {d q n A : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {M : ℕ → ℕ} {ρ U : ℝ}
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hA : A ∈ exponents d q n)
    (hM_mono : Monotone M)
    (hbd : ∀ x, |sd Ω x| ≤ ρ → ContDiffAt ℝ ∞ (sd Ω) x ∧ ∀ k, bounded (sd Ω) x k (M k))
    (hU : ((100 + d + q + n : ℕ) : ℝ) ≤ U)
    (hMU : (M (n + 2) : ℝ) ≤ U / 10)
    (hρ : 10 / U ≤ ρ)
    {a b : Fin (d + (d - 1)) → ℝ}
    (hside : ∀ t, b t - a t ≤ (U ^ (10 * A + 10 * n + 100))⁻¹)
    {z₀ : Input d} (hz₀ : ∀ t, z₀ t ∈ Icc (a t) (b t))
    {l₀ : ℕ → ℝ} {P₀ u₀ : ℕ → V d}
    (hc₀ : HitChain Ω q z₀ l₀ P₀ u₀)
    (hpos₀ : ‖position d z₀‖ ≤ U / 10)
    (hsl₀ : ‖Jet.slope d z₀‖ ≤ Real.sqrt d)
    (hP₀ : ∀ i ∈ Icc 1 q, ‖P₀ i‖ ≤ U / 10)
    (hl₀ : ∀ i < q, 10 / U ≤ l₀ i ∧ l₀ i ≤ U / 10)
    (htr₀ : ∀ i ∈ Icc 1 q, 10 / U ≤ |⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫|)
    (hcl₀ : 10 / U ≤ ⟪P₀ 1 - P₀ q, u₀ q⟫) :
    ∃ (T : Branch d) (j : ℕ) (e : Input d) (i : Fin d) (comp : Bool),
      j ≤ n ∧ ‖e‖ = 1 ∧
      let g : Input d → ℝ := fun w => if comp then (T.defect q w).2 i else (T.defect q w).1 i
      (∀ w, (∀ t, w t ∈ Icc (a t) (b t)) →
        ContDiffAt ℝ ∞ g w ∧
        (U ^ A)⁻¹ / 2 ≤ |iteratedFDeriv ℝ j g w (fun _ => e)| ∧
        ∀ l₁ P₁ u₁, HitChain Ω q w l₁ P₁ u₁ →
          (∀ m < q, |l₁ m - l₀ m| ≤ (U ^ 20)⁻¹) →
          (∀ m < q, l₁ m = T.l m w) ∧
          (∀ m ∈ Icc 1 q, P₁ m = T.P m w) ∧
          (∀ m ≤ q, u₁ m = T.u m w)) := by
  have hd : 2 ≤ d := hΩ.1
  have hU100 : (100 : ℝ) ≤ U := le_trans (by exact_mod_cast (show 100 ≤ 100 + d + q + n by omega)) hU
  have hU1 : (1 : ℝ) ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hm1_le : ((d + (d - 1) : ℕ) : ℝ) ≤ 2 * U := by
    have : d + (d - 1) ≤ 2 * (100 + d + q + n) := by omega
    have h1 : ((d + (d - 1) : ℕ) : ℝ) ≤ 2 * ((100 + d + q + n : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  let D₁ : ℕ := 10 * A + 10 * n + 100
  let Q : Set (Input d) := {w | ∀ t, w t ∈ Icc (a t) (b t)}
  let T := cubeBranch Ω q U z₀ l₀ P₀ u₀
  have h20_1 : 2 * U * (U ^ D₁)⁻¹ ≤ 1 := by
    have hpow : 2 * U ≤ U ^ D₁ := by
      have h1 : 2 * U ≤ U ^ 2 := by nlinarith
      exact h1.trans (pow_le_pow_right₀ hU1 (by dsimp only [D₁]; omega))
    exact (mul_inv_le_iff₀ (by positivity)).mpr (by linarith)
  have hQ_dist : ∀ w ∈ Q, ‖w - z₀‖ ≤ 1 := fun w hw =>
    (cube_l1_norm hUpos hm1_le hside hw hz₀).2.trans h20_1
  have h25_22 : (U ^ 25)⁻¹ ≤ (U ^ 22)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hU1 (by decide))
  have h22_21 : (U ^ 22)⁻¹ ≤ (U ^ 21)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hU1 (by decide))
  have hall_Q : ∀ w ∈ Q, GoodAt Ω q l₀ P₀ u₀ w (fun i => T.l i w) (fun i => T.P i w)
      (fun i => T.u i w) (U ^ 25)⁻¹ := fun w hw =>
    cube_point_good hΩ hq hn hA hM_mono hbd hU hMU hρ
      (cube_l1_norm hUpos hm1_le hside hw hz₀).1 (hQ_dist w hw) hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀
  have hsb_all : ∀ w ∈ Q, smoothBox {T with z := w} q n U := fun w hw => by
    have hg := hall_Q w hw
    exact (cube_local_smooth hΩ hM_mono hbd hU hMU hρ (hQ_dist w hw) hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀
      ⟨hg.1,fun i hi => (hg.2.1 i hi).trans h25_22,
       fun i hi => (hg.2.2.1 i hi).trans h25_22,fun i hi => (hg.2.2.2 i hi).trans h25_22⟩).2
  have hcl_z0 : U⁻¹ ≤ T.closing q z₀ := by
    have hHas : HasGood Ω q U l₀ P₀ u₀ z₀ := ⟨l₀,P₀,u₀,hc₀,fun _ _ => by simp; positivity,
      fun _ _ => by simp; positivity,fun _ _ => by simp; positivity⟩
    obtain ⟨_,e2,e3⟩ := cubeBranch_unique hΩ hM_mono hbd hU hMU hρ (hQ_dist z₀ hz₀)
      hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀ hHas hc₀ fun _ _ => by simp; positivity
    unfold Branch.closing
    rw [← e2 1 ⟨le_rfl,hq⟩,← e2 q ⟨hq,le_rfl⟩,← e3 q le_rfl]
    linarith [show 10 / U = 10 * U⁻¹ by ring,show (0 : ℝ) < U⁻¹ by positivity]
  obtain ⟨j,hj,v,hv,i,hD⟩ := (smoothBox_exponents hd hq hA hU (hsb_all z₀ hz₀)).2 hcl_z0
  let e : Input d := ‖v‖⁻¹ • v
  have hv_ne : v ≠ 0 := hv.1
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hdef_smooth_all : ∀ x ∈ Q, ContDiffAt ℝ ∞ (T.defect q) x := fun x hx => by
    have hsb := hsb_all x hx
    have hu0 : ContDiffAt ℝ ∞ (T.u 0) x := by
      have hs0 : ContDiffAt ℝ ∞ (fun w => initial (d := d) (Jet.slope d w)) x := by
        have : (fun w => initial (d := d) (Jet.slope d w)) = fun w => initial (d := d) (slopeMap d w) :=
          funext fun w => by simp [slope_eq]
        rw [this]; exact (initial_smooth (by omega)).contDiffAt.comp x (slopeMap d).contDiff.contDiffAt
      exact hs0.congr_of_eventuallyEq hsb.2.2.1
    have hP1 : ContDiffAt ℝ ∞ (T.P 1) x := (hsb.2.2.2 1 ⟨le_rfl,hq⟩).2.2.2.2.2.2.2.2.1
    have hPq : ContDiffAt ℝ ∞ (T.P q) x := (hsb.2.2.2 q ⟨hq,le_rfl⟩).2.2.2.2.2.2.2.2.1
    have huq : ContDiffAt ℝ ∞ (T.u q) x := (hsb.2.2.2 q ⟨hq,le_rfl⟩).2.2.2.2.2.2.2.2.2.1
    unfold Branch.defect Branch.closing
    exact (huq.sub hu0).prodMk ((hP1.sub hPq).sub (((hP1.sub hPq).inner ℝ huq).smul huq))
  have hpick : ∃ comp : Bool,
      (U ^ A)⁻¹ ≤ |iteratedFDeriv ℝ j
        (fun w => if comp then (T.defect q w).2 i else (T.defect q w).1 i) z₀ (fun _ => e)| := by
    have hdef_s : ContDiffAt ℝ ∞ (T.defect q) z₀ := hdef_smooth_all z₀ hz₀
    have hc1 : (iteratedFDeriv ℝ j (T.defect q) z₀ (fun _ => e)).1 i =
        iteratedFDeriv ℝ j (fun w => (T.defect q w).1 i) z₀ (fun _ => e) := by
      let L : V d × V d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ (V d) (V d))
      have h1 := L.iteratedFDeriv_comp_left (hdef_s.of_le (by simp)) (i := j) le_rfl
      exact (congrArg (fun M : Input d [×j]→L[ℝ] ℝ => M (fun _ => e)) h1).symm
    have hc2 : (iteratedFDeriv ℝ j (T.defect q) z₀ (fun _ => e)).2 i =
        iteratedFDeriv ℝ j (fun w => (T.defect q w).2 i) z₀ (fun _ => e) := by
      let L : V d × V d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ (V d) (V d))
      have h1 := L.iteratedFDeriv_comp_left (hdef_s.of_le (by simp)) (i := j) le_rfl
      exact (congrArg (fun M : Input d [×j]→L[ℝ] ℝ => M (fun _ => e)) h1).symm
    rcases hD with h1 | h2
    · refine ⟨false,?_⟩; simp only [Bool.false_eq_true,↓reduceIte]; rwa [← hc1]
    · refine ⟨true,?_⟩; simp only [↓reduceIte]; rwa [← hc2]
  obtain ⟨comp,hcomp_lo⟩ := hpick
  refine ⟨T,j,e,i,comp,hj,he_norm,fun w hw => ?_⟩
  let g : Input d → ℝ := fun x => if comp then (T.defect q x).2 i else (T.defect q x).1 i
  have hg_s_all : ∀ x ∈ Q, ContDiffAt ℝ ∞ g x := fun x hx => by
    have hdef_s : ContDiffAt ℝ ∞ (T.defect q) x := hdef_smooth_all x hx
    cases comp
    · simp only [g,Bool.false_eq_true,↓reduceIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hdef_s.fst
    · simp only [g,↓reduceIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hdef_s.snd
  have hg_bd_all : ∀ x ∈ Q, bounded g x (n + 1) (U ^ A) := fun x hx => by
    have hout := (smoothBox_exponents hd hq hA hU (hsb_all x hx)).1
    cases comp
    · simp only [g,Bool.false_eq_true,↓reduceIte]
      exact hout _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))))
    · simp only [g,↓reduceIte]
      exact hout _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)))))
  have hder_w : (U ^ A)⁻¹ / 2 ≤ |iteratedFDeriv ℝ j g w (fun _ => e)| := by
    let γ : ℝ → Input d := fun τ => z₀ + τ • (w - z₀)
    have hγQ : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ Q := by
      intro τ hτ t
      have h1 := hz₀ t; have h2 := hw t
      have heq : (γ τ) t = (1 - τ) * z₀ t + τ * w t := by
        dsimp only [γ]; simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]; ring
      rw [heq]
      have ha1 := mul_le_mul_of_nonneg_left h1.1 (sub_nonneg.mpr hτ.2)
      have ha2 := mul_le_mul_of_nonneg_left h2.1 hτ.1
      have hb1 := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr hτ.2)
      have hb2 := mul_le_mul_of_nonneg_left h2.2 hτ.1
      exact ⟨by linarith,by linarith⟩
    let φ : ℝ → ℝ := fun τ => iteratedFDeriv ℝ j g (γ τ) (fun _ => e)
    have hdiff : ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ (iteratedFDeriv ℝ (j + 1) g (γ τ) (Fin.cons (w - z₀) (fun _ => e)))
          (Icc 0 1) τ := by
      intro τ hτ
      have hgs := hg_s_all (γ τ) (hγQ τ hτ)
      have hγd : HasDerivAt γ (w - z₀) τ := by
        have h1 := (hasDerivAt_id τ).smul_const (w - z₀)
        rw [one_smul] at h1; exact h1.const_add z₀
      have hfd : HasFDerivAt (fun x => iteratedFDeriv ℝ j g x)
          (fderiv ℝ (iteratedFDeriv ℝ j g) (γ τ)) (γ τ) :=
        ((hgs.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).differentiableAt (by simp)).hasFDerivAt
      let ev : (Input d [×j]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Input d) ℝ (fun _ => e)
      have h1 : HasDerivAt φ (ev (fderiv ℝ (iteratedFDeriv ℝ j g) (γ τ) (w - z₀))) τ :=
        (ev.hasFDerivAt.comp (γ τ) hfd).comp_hasDerivAt τ hγd
      have hval : ev (fderiv ℝ (iteratedFDeriv ℝ j g) (γ τ) (w - z₀)) =
          iteratedFDeriv ℝ (j + 1) g (γ τ) (Fin.cons (w - z₀) (fun _ => e)) := by
        rw [iteratedFDeriv_succ_apply_left]; rfl
      rw [hval] at h1
      exact h1.hasDerivWithinAt
    have hsum_e : ∑ t : Fin (d + (d - 1)), |e t| ≤ 2 * U := by
      have h1 : ∀ t, |e t| ≤ 1 := fun t => by
        simpa [Real.norm_eq_abs,he_norm] using PiLp.norm_apply_le e t
      calc ∑ t : Fin (d + (d - 1)), |e t|
          ≤ ∑ _t : Fin (d + (d - 1)), (1 : ℝ) := Finset.sum_le_sum fun t _ => h1 t
        _ = ((d + (d - 1) : ℕ) : ℝ) := by simp
        _ ≤ 2 * U := hm1_le
    have hbd_der : ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ (j + 1) g (γ τ) (Fin.cons (w - z₀) (fun _ => e))‖ ≤ (U ^ A)⁻¹ / 2 := by
      intro τ hτ
      rw [Real.norm_eq_abs]
      have h1 := multilinear_diag_cons_le (j := j) (e := e) (v := w - z₀)
        (bounded_le_order (by omega) (hg_bd_all (γ τ) (hγQ τ hτ)))
      have h2 : (∑ t : Fin (d + (d - 1)), |e t|) ^ j * (∑ t : Fin (d + (d - 1)), |(w - z₀) t|) * U ^ A ≤
          (2 * U) ^ (n + 1) * (U ^ D₁)⁻¹ * U ^ A := by
        have ha : (∑ t : Fin (d + (d - 1)), |e t|) ^ j ≤ (2 * U) ^ j :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_e j
        have hb : (2 * U) ^ j ≤ (2 * U) ^ n := pow_le_pow_right₀ (by linarith) hj
        have hc' : ∑ t : Fin (d + (d - 1)), |(w - z₀) t| ≤ 2 * U * (U ^ D₁)⁻¹ := by
          simpa [PiLp.sub_apply] using (cube_l1_norm hUpos hm1_le hside hw hz₀).1
        calc (∑ t, |e t|) ^ j * (∑ t, |(w - z₀) t|) * U ^ A
            ≤ (2 * U) ^ n * (2 * U * (U ^ D₁)⁻¹) * U ^ A := by
              have hnn : 0 ≤ ∑ t : Fin (d + (d - 1)), |(w - z₀) t| :=
                Finset.sum_nonneg fun _ _ => abs_nonneg _
              gcongr; exact ha.trans hb
          _ = (2 * U) ^ (n + 1) * (U ^ D₁)⁻¹ * U ^ A := by rw [pow_succ]; ring
      have h3 : (2 * U) ^ (n + 1) * (U ^ D₁)⁻¹ * U ^ A ≤ (U ^ A)⁻¹ / 2 := by
        have h2U : (2 * U) ^ (n + 1) ≤ U ^ (2 * (n + 1)) := by
          calc (2 * U) ^ (n + 1) = (2 : ℝ) ^ (n + 1) * U ^ (n + 1) := mul_pow 2 U (n + 1)
            _ ≤ U ^ (n + 1) * U ^ (n + 1) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity)
            _ = U ^ (2 * (n + 1)) := by rw [← pow_add,show (n + 1) + (n + 1) = 2 * (n + 1) by omega]
        have hpow_tot : 2 * (U ^ (2 * (n + 1)) * U ^ A * U ^ A) ≤ U ^ D₁ := by
          have h1' : 2 ≤ U := by linarith
          calc 2 * (U ^ (2 * (n + 1)) * U ^ A * U ^ A)
              ≤ U ^ 1 * (U ^ (2 * (n + 1)) * U ^ A * U ^ A) := by
                rw [pow_one]; exact mul_le_mul_of_nonneg_right h1' (by positivity)
            _ = U ^ (1 + 2 * (n + 1) + A + A) := by rw [← pow_add,← pow_add,← pow_add]; ring_nf
            _ ≤ U ^ D₁ := pow_le_pow_right₀ hU1 (by dsimp only [D₁]; omega)
        have hprod : 2 * ((2 * U) ^ (n + 1) * U ^ A * U ^ A) ≤ U ^ D₁ :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2U (by positivity)) (by positivity)) (by norm_num)).trans hpow_tot
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hmul := mul_le_mul_of_nonneg_right hprod
          (mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ U ^ D₁))
            (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ U ^ A)))
        have hne1 : U ^ D₁ ≠ 0 := by positivity
        have hne2 : U ^ A ≠ 0 := by positivity
        have hlhs : 2 * ((2 * U) ^ (n + 1) * U ^ A * U ^ A) * ((U ^ D₁)⁻¹ * (U ^ A)⁻¹) =
            (2 * U) ^ (n + 1) * (U ^ D₁)⁻¹ * U ^ A * 2 := by field_simp [hne1,hne2]
        have hrhs : U ^ D₁ * ((U ^ D₁)⁻¹ * (U ^ A)⁻¹) = (U ^ A)⁻¹ := by field_simp [hne1,hne2]
        linarith
      exact h1.trans (h2.trans h3)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff hbd_der (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hdiff_le : |φ 1 - φ 0| ≤ (U ^ A)⁻¹ / 2 := by simpa [Real.norm_eq_abs] using hmvt
    have hφ0 : φ 0 = iteratedFDeriv ℝ j g z₀ (fun _ => e) := by simp [φ,γ]
    have hφ1 : φ 1 = iteratedFDeriv ℝ j g w (fun _ => e) := by simp [φ,γ]
    rw [hφ0,hφ1] at hdiff_le
    have htri := abs_sub_abs_le_abs_sub (iteratedFDeriv ℝ j g z₀ (fun _ => e))
      (iteratedFDeriv ℝ j g w (fun _ => e))
    rw [abs_sub_comm] at htri
    linarith
  refine ⟨hg_s_all w hw,hder_w,fun l₁ P₁ u₁ hc₁ hcl₁ => ?_⟩
  have hgw := hall_Q w hw
  have hHas : HasGood Ω q U l₀ P₀ u₀ w := ⟨fun i => T.l i w,fun i => T.P i w,fun i => T.u i w,
    hgw.1,fun i hi => (hgw.2.1 i hi).trans (h25_22.trans h22_21),
    fun i hi => (hgw.2.2.1 i hi).trans (h25_22.trans h22_21),
    fun i hi => (hgw.2.2.2 i hi).trans (h25_22.trans h22_21)⟩
  exact cubeBranch_unique hΩ hM_mono hbd hU hMU hρ (hQ_dist w hw)
    hc₀ hpos₀ hsl₀ hP₀ hl₀ htr₀ hHas hc₁ hcl₁

end Tubes
end Weyl
