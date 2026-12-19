module

public import TwoTermWeylLawLean.ComplexExtension

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal Classical

namespace Weyl
namespace Analytic

open Tubes

/-! ## Real billiard iterates and basic invariants -/

/-- Inward-pointing unit boundary state `(y, u)` on `frontier Ω × S^{d-1}`. -/
def Inward {d : ℕ} (Ω : Set (V d)) (w : V d × V d) : Prop :=
  w.1 ∈ frontier Ω ∧ ‖w.2‖ = 1 ∧ ⟪w.2, normal Ω w.1⟫ < 0

/-- Outward incidence cosine `α(y, u) = -⟪u, normal Ω y⟫` of an inward boundary state. -/
def inc {d : ℕ} (Ω : Set (V d)) (w : V d × V d) : ℝ := -⟪w.2, normal Ω w.1⟫

/-- `q`-fold iterate of the convex billiard map `billiardNext Ω`. -/
def billiardIter {d : ℕ} (Ω : Set (V d)) (q : ℕ) (w : V d × V d) : V d × V d :=
  (billiardNext Ω)^[q] w

lemma inc_pos_of_inward {d : ℕ} {Ω : Set (V d)} {w : V d × V d} (hw : Inward Ω w) :
    0 < inc Ω w := by
  unfold inc; linarith [hw.2.2]

lemma inc_le_one {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) {w : V d × V d} (hw : Inward Ω w) :
    inc Ω w ≤ 1 := by
  unfold inc
  have h1 := abs_real_inner_le_norm w.2 (normal Ω w.1)
  rw [hw.2.1,normal_norm hΩ hw.1,mul_one] at h1
  linarith [(abs_le.mp h1).1]

lemma norm_reflect_eq {d : ℕ} {N u : V d} (hN : ‖N‖ = 1) (hu : ‖u‖ = 1) :
    ‖reflect N u‖ = 1 := by
  have hsq : ‖reflect N u‖ ^ 2 = 1 := by
    unfold reflect
    rw [norm_sub_sq_real,hu,one_pow,norm_smul,Real.norm_eq_abs,hN,mul_one,sq_abs,
      real_inner_smul_right]
    ring
  nlinarith [norm_nonneg (reflect N u)]

lemma inner_reflect_normal {d : ℕ} {N u : V d} (hN : ‖N‖ = 1) :
    ⟪reflect N u, N⟫ = -⟪u, N⟫ := by
  unfold reflect
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hN,one_pow,mul_one]
  ring

lemma inward_billiardNext {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {w : V d × V d} (hw : Inward Ω w) :
    Inward Ω (billiardNext Ω w) ∧
    inc Ω (billiardNext Ω w) = ⟪w.2, normal Ω (billiardNext Ω w).1⟫ := by
  have hsp := chordLen_spec hΩ hconv hw.1 hw.2.1 hw.2.2
  have hN' : ‖normal Ω (billiardNext Ω w).1‖ = 1 := normal_norm hΩ hsp.2.1
  have hu' : ‖(billiardNext Ω w).2‖ = 1 := norm_reflect_eq hN' hw.2.1
  have hin' : ⟪(billiardNext Ω w).2, normal Ω (billiardNext Ω w).1⟫ =
      -⟪w.2, normal Ω (billiardNext Ω w).1⟫ := inner_reflect_normal hN'
  refine ⟨⟨hsp.2.1,hu',?_⟩,?_⟩
  · change ⟪(billiardNext Ω w).2, normal Ω (billiardNext Ω w).1⟫ < 0
    rw [hin']
    exact neg_lt_zero.mpr hsp.2.2.2.2
  · unfold inc; linarith

lemma inward_billiardIter {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {w : V d × V d} (hw : Inward Ω w) : ∀ q : ℕ, Inward Ω (billiardIter Ω q w) := by
  intro q
  induction q with
  | zero => simpa [billiardIter] using hw
  | succ q ih =>
    rw [billiardIter,Function.iterate_succ_apply']
    exact (inward_billiardNext hΩ hconv ih).1

lemma regular_billiardIter {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hconv : Convex ℝ Ω)
    {z : State d} {o : Orbit d} (ho : Regular Ω z o) :
    ∀ q : ℕ, billiardIter Ω q (o.y 0, o.u 0) = (o.y q, o.u q) := by
  intro q
  induction q with
  | zero => simp [billiardIter]
  | succ q ih =>
    rw [billiardIter,Function.iterate_succ_apply']
    change billiardNext Ω (billiardIter Ω q (o.y 0, o.u 0)) = (o.y (q + 1 : ℕ), o.u (q + 1 : ℕ))
    rw [ih,Nat.cast_succ]
    exact (regular_chordLen hΩ hconv ho (q : ℤ)).2

/-! ## Holomorphicity helpers for `ComplexBoundaryData` -/

lemma cd_rC_hol {d : ℕ} {Ω : Set (V d)} (cd : ComplexBoundaryData d Ω)
    {U : Set ℂ} {γ : ℂ → CV d} (hU : IsOpen U)
    (hγ_in : ∀ z ∈ U, ∃ y ∈ frontier Ω, γ z ∈ ball (r2c y) cd.δ_c)
    (hγ_hol : DifferentiableOn ℂ γ U) :
    DifferentiableOn ℂ (fun z => cd.rC (γ z)) U := by
  intro z hz
  have hγd : ∀ w ∈ U, ∀ i : Fin d, HasDerivAt (fun ζ => γ ζ i) (deriv (fun ζ => γ ζ i) w) w :=
    fun w hw i => ((differentiableOn_cv_iff.mp hγ_hol i).differentiableAt (hU.mem_nhds hw)).hasDerivAt
  exact (cd.rC_deriv hU hγ_in hγd z hz).differentiableAt.differentiableWithinAt

lemma cd_gC_hol {d : ℕ} {Ω : Set (V d)} (cd : ComplexBoundaryData d Ω)
    {U : Set ℂ} {γ : ℂ → CV d} (hU : IsOpen U)
    (hγ_in : ∀ z ∈ U, ∃ y ∈ frontier Ω, γ z ∈ ball (r2c y) cd.δ_c)
    (hγ_hol : DifferentiableOn ℂ γ U) :
    DifferentiableOn ℂ (fun z => cd.gC (γ z)) U := by
  rw [differentiableOn_cv_iff]
  intro i z hz
  have hγd : ∀ w ∈ U, ∀ k : Fin d, HasDerivAt (fun ζ => γ ζ k) (deriv (fun ζ => γ ζ k) w) w :=
    fun w hw k => ((differentiableOn_cv_iff.mp hγ_hol k).differentiableAt (hU.mem_nhds hw)).hasDerivAt
  exact (cd.gC_deriv hU hγ_in hγd z hz i).differentiableAt.differentiableWithinAt

/-! ## Complex reflection bound -/

def reflectC {d : ℕ} (n v : CV d) : CV d := v - (2 * cdot v n) • n

private lemma reflectC_r2c {d : ℕ} (N u : V d) :
    reflectC (r2c N) (r2c u) = r2c (reflect N u) := by
  unfold reflectC reflect
  rw [cdot_r2c,r2c_sub,r2c_smul]
  push_cast; rfl

private lemma norm_reflectC_sub_le {d : ℕ} {M : ℝ} (hM : 1 ≤ M)
    {n n₀ v v₀ : CV d} (hn : ‖n‖ ≤ M) (hn₀ : ‖n₀‖ ≤ M) (hv : ‖v‖ ≤ 2) (hv₀ : ‖v₀‖ ≤ 2) :
    ‖reflectC n v - reflectC n₀ v₀‖ ≤
      (1 + 2 * (d : ℝ) * M ^ 2) * ‖v - v₀‖ + (8 * (d : ℝ) * M) * ‖n - n₀‖ := by
  have hsub : reflectC n v - reflectC n₀ v₀ =
      (v - v₀) - (2 * cdot (v - v₀) n) • n - (2 * cdot v₀ (n - n₀)) • n -
        (2 * cdot v₀ n₀) • (n - n₀) := by
    unfold reflectC
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,cdot_sub_left,cdot_sub_right]
    ring
  rw [hsub]
  have h1 : ‖(2 * cdot (v - v₀) n) • n‖ ≤ 2 * (d : ℝ) * M ^ 2 * ‖v - v₀‖ := by
    rw [norm_smul,norm_mul,show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖cdot (v - v₀) n‖ * ‖n‖
        ≤ 2 * ((d : ℝ) * ‖v - v₀‖ * ‖n‖) * ‖n‖ := by gcongr; exact norm_cdot_le _ _
      _ ≤ 2 * ((d : ℝ) * ‖v - v₀‖ * M) * M := by gcongr
      _ = 2 * (d : ℝ) * M ^ 2 * ‖v - v₀‖ := by ring
  have h2 : ‖(2 * cdot v₀ (n - n₀)) • n‖ ≤ 4 * (d : ℝ) * M * ‖n - n₀‖ := by
    rw [norm_smul,norm_mul,show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖cdot v₀ (n - n₀)‖ * ‖n‖
        ≤ 2 * ((d : ℝ) * ‖v₀‖ * ‖n - n₀‖) * ‖n‖ := by gcongr; exact norm_cdot_le _ _
      _ ≤ 2 * ((d : ℝ) * 2 * ‖n - n₀‖) * M := by gcongr
      _ = 4 * (d : ℝ) * M * ‖n - n₀‖ := by ring
  have h3 : ‖(2 * cdot v₀ n₀) • (n - n₀)‖ ≤ 4 * (d : ℝ) * M * ‖n - n₀‖ := by
    rw [norm_smul,norm_mul,show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * ‖cdot v₀ n₀‖ * ‖n - n₀‖
        ≤ 2 * ((d : ℝ) * ‖v₀‖ * ‖n₀‖) * ‖n - n₀‖ := by gcongr; exact norm_cdot_le _ _
      _ ≤ 2 * ((d : ℝ) * 2 * M) * ‖n - n₀‖ := by gcongr
      _ = 4 * (d : ℝ) * M * ‖n - n₀‖ := by ring
  have htri : ‖(v - v₀) - (2 * cdot (v - v₀) n) • n - (2 * cdot v₀ (n - n₀)) • n -
        (2 * cdot v₀ n₀) • (n - n₀)‖ ≤
      ‖v - v₀‖ + ‖(2 * cdot (v - v₀) n) • n‖ + ‖(2 * cdot v₀ (n - n₀)) • n‖ +
        ‖(2 * cdot v₀ n₀) • (n - n₀)‖ := by
    calc _ ≤ ‖(v - v₀) - (2 * cdot (v - v₀) n) • n - (2 * cdot v₀ (n - n₀)) • n‖ +
              ‖(2 * cdot v₀ n₀) • (n - n₀)‖ := norm_sub_le _ _
      _ ≤ ‖(v - v₀) - (2 * cdot (v - v₀) n) • n‖ + ‖(2 * cdot v₀ (n - n₀)) • n‖ +
            ‖(2 * cdot v₀ n₀) • (n - n₀)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
  have _ := hM; have _ := hv
  linarith

/-! ## General one-step holomorphic extension (Section 15.2, non-positive-curvature bound) -/

/-- General one-step holomorphic billiard extension around a real inward state `(y₀, u₀)`.
Input radius scales as `c_in * (α'₀)^2` and output Lipschitz factor scales as `C_step / α'₀`. -/
theorem one_step_complex_general_explicit {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (cd : ComplexBoundaryData d Ω) :
    ∃ (c_in c_t C_step : ℝ), 0 < c_in ∧ 0 < c_t ∧ 1 ≤ C_step ∧
      ∀ {w₀ : V d × V d}, Inward Ω w₀ →
        let w₁ := billiardNext Ω w₀
        let α'₀ := inc Ω w₁
        ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
          DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
          (∀ z ∈ U, ‖y z - r2c w₀.1‖ < c_in * α'₀ ^ 2) →
          (∀ z ∈ U, ‖v z - r2c w₀.2‖ < c_in * α'₀ ^ 2) →
          ∃ (T : ℂ → ℂ) (y' v' : ℂ → CV d),
            DifferentiableOn ℂ T U ∧ DifferentiableOn ℂ y' U ∧ DifferentiableOn ℂ v' U ∧
            (∀ z ∈ U, y' z = y z + T z • v z ∧ v' z = reflectC (cd.nC (y' z)) (v z) ∧
              y' z ∈ ball (r2c w₁.1) cd.δ_c ∧ cd.rC (y' z) = 0 ∧
              T z ∈ closedBall (chordLen Ω w₀.1 w₀.2 : ℂ) (c_t * α'₀)) ∧
            (∀ z ∈ U, ∀ t' ∈ closedBall (chordLen Ω w₀.1 w₀.2 : ℂ) (c_t * α'₀),
              cd.rC (y z + t' • v z) = 0 → t' = T z) ∧
            (∀ z ∈ U, y z = r2c w₀.1 → v z = r2c w₀.2 → T z = (chordLen Ω w₀.1 w₀.2 : ℂ)) ∧
            (∀ z ∈ U, ‖y' z - r2c w₁.1‖ ≤
                (C_step / α'₀) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ ∧
              ‖v' z - r2c w₁.2‖ ≤
                (C_step / α'₀) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖) ∧
            (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
              y z = r2c w.1 → v z = r2c w.2 →
              y' z = r2c (billiardNext Ω w).1 ∧ v' z = r2c (billiardNext Ω w).2) := by
  obtain ⟨k₀,c₁,C₁,c₂,C₂,hk₀,hc₁,hC₁,hc₂,hC₂,hcomp⟩ := chord_comparable_bounds hΩ hconv hana
  obtain ⟨RΩ,hRΩ⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let D : ℝ := max 1 (2 * RΩ)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_diam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := fun x hx y hy => by
    have hcl : closure Ω ⊆ closedBall (0 : V d) RΩ := closure_minimal hRΩ isClosed_closedBall
    have h1 : ‖x‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hx
    have h2 : ‖y‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hy
    exact (norm_sub_le x y).trans (by dsimp only [D]; linarith [le_max_right (1 : ℝ) (2 * RΩ)])
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by have := hΩ.1; omega)
  have hsqd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by have := hΩ.1; omega))
  let M := cd.M_c
  let δ := cd.δ_c
  have hM : 1 ≤ M := cd.hM_c
  have hδ : 0 < δ := cd.hδ_c
  let c_t : ℝ := min (δ / (8 * Real.sqrt d)) (min (1 / (64 * (d : ℝ) * M)) (c₁ / (2 * C₂)))
  have hc_t : 0 < c_t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let c_in : ℝ := min (c_t / (8 * M * (1 + D)))
    (min (δ / (16 * Real.sqrt d * (1 + D))) (min (1 / (128 * (d : ℝ) * M * (1 + D))) (1 / 4)))
  have hc_in : 0 < c_in := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  let C_y : ℝ := 1 + D + 8 * M * (1 + D)
  let C_step : ℝ := max 1 ((1 + 2 * (d : ℝ) * M ^ 2) + (8 * (d : ℝ) * M ^ 2 + 1) * C_y)
  have hC_step : 1 ≤ C_step := le_max_left _ _
  refine ⟨c_in,c_t,C_step,hc_in,hc_t,hC_step,?_⟩
  intro w₀ hw₀ w₁ α'₀ U y v hU hy_hol hv_hol hy_bd hv_bd
  have hw₁_inw : Inward Ω w₁ := (inward_billiardNext hΩ hconv hw₀).1
  have hα'₀_eq : α'₀ = ⟪w₀.2, normal Ω w₁.1⟫ := (inward_billiardNext hΩ hconv hw₀).2
  have hα'₀_pos : 0 < α'₀ := inc_pos_of_inward hw₁_inw
  have hα'₀_le1 : α'₀ ≤ 1 := inc_le_one hΩ hw₁_inw
  have hsp₀ := chordLen_spec hΩ hconv hw₀.1 hw₀.2.1 hw₀.2.2
  let ℓ₀ : ℝ := chordLen Ω w₀.1 w₀.2
  have hℓ₀_pos : 0 < ℓ₀ := hsp₀.1
  have hℓ₀_leD : ℓ₀ ≤ D := by
    have hnorm : ‖w₁.1 - w₀.1‖ = ℓ₀ := by
      change ‖(w₀.1 + ℓ₀ • w₀.2) - w₀.1‖ = ℓ₀
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hℓ₀_pos,hw₀.2.1,mul_one]
    rw [← hnorm]; exact hD_diam w₁.1 hw₁_inw.1.1 w₀.1 hw₀.1.1
  have hcmp₀ := hcomp w₀.1 w₀.2 hw₀.1 hw₀.2.1 hw₀.2.2
  have hℓ₀_ge : (c₁ / C₂) * α'₀ ≤ ℓ₀ := by
    have h1 : c₁ * (-⟪w₀.2, normal Ω w₀.1⟫) ≤ ℓ₀ := hcmp₀.1
    have h2 : α'₀ ≤ C₂ * (-⟪w₀.2, normal Ω w₀.1⟫) := by rw [hα'₀_eq]; exact hcmp₀.2.2.2
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c₁ / C₂)
    have hrhs : c₁ / C₂ * (C₂ * -⟪w₀.2, normal Ω w₀.1⟫) = c₁ * -⟪w₀.2, normal Ω w₀.1⟫ := by
      field_simp [hC₂.ne']
    linarith only [h1,hmul,hrhs]
  let ρ_t : ℝ := c_t * α'₀
  have hρ_t_pos : 0 < ρ_t := mul_pos hc_t hα'₀_pos
  have hρ_t_half : ρ_t ≤ ℓ₀ / 2 := by
    have hct : c_t ≤ c₁ / (2 * C₂) := (min_le_right _ _).trans (min_le_right _ _)
    calc ρ_t = c_t * α'₀ := rfl
      _ ≤ (c₁ / (2 * C₂)) * α'₀ := mul_le_mul_of_nonneg_right hct hα'₀_pos.le
      _ = ((c₁ / C₂) * α'₀) / 2 := by ring
      _ ≤ ℓ₀ / 2 := by linarith only [hℓ₀_ge]
  have hρ_t_δ : ρ_t ≤ δ / (8 * Real.sqrt d) := by
    have hct : c_t ≤ δ / (8 * Real.sqrt d) := min_le_left _ _
    calc ρ_t = c_t * α'₀ := rfl
      _ ≤ (δ / (8 * Real.sqrt d)) * 1 := mul_le_mul hct hα'₀_le1 hα'₀_pos.le (by positivity)
      _ = δ / (8 * Real.sqrt d) := mul_one _
  have hρ_t_dM : 64 * (d : ℝ) * M * ρ_t ≤ α'₀ := by
    have hct : c_t ≤ 1 / (64 * (d : ℝ) * M) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hct hα'₀_pos.le)
      (by positivity : 0 ≤ 64 * (d : ℝ) * M)
    have hlhs : 64 * (d : ℝ) * M * (1 / (64 * (d : ℝ) * M) * α'₀) = α'₀ := by
      field_simp [hd_pos.ne',show M ≠ 0 by linarith]
    linarith only [hmul,hlhs]
  have hρ_t_le1 : ρ_t ≤ 1 / 4 := by
    have h1 : 64 * 1 * 1 * ρ_t ≤ 64 * (d : ℝ) * M * ρ_t := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by have := hΩ.1; omega)
      have hdm : (1 : ℝ) ≤ (d : ℝ) * M := by nlinarith only [hd1,hM]
      nlinarith only [hdm,hρ_t_pos]
    linarith only [h1,hρ_t_dM,hα'₀_le1]
  let ρ_in : ℝ := c_in * α'₀ ^ 2
  have hρ_in_pos : 0 < ρ_in := mul_pos hc_in (pow_pos hα'₀_pos 2)
  have hρ_in_le_quarter : ρ_in ≤ 1 / 4 := by
    have h1 : c_in ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : α'₀ ^ 2 ≤ 1 := by nlinarith
    calc ρ_in = c_in * α'₀ ^ 2 := rfl
      _ ≤ (1 / 4) * 1 := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
      _ = 1 / 4 := mul_one _
  have hρ_in_δ : (1 + D) * ρ_in ≤ δ / (16 * Real.sqrt d) := by
    have h1 : c_in ≤ δ / (16 * Real.sqrt d * (1 + D)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : α'₀ ^ 2 ≤ 1 := by nlinarith
    have h3 : (1 + D) * (δ / (16 * Real.sqrt d * (1 + D))) = δ / (16 * Real.sqrt d) := by
      field_simp [show (1 + D) ≠ 0 by linarith,show Real.sqrt d ≠ 0 by positivity]
    calc (1 + D) * (c_in * α'₀ ^ 2) ≤ (1 + D) * (c_in * 1) := by gcongr
      _ = (1 + D) * c_in := by rw [mul_one]
      _ ≤ (1 + D) * (δ / (16 * Real.sqrt d * (1 + D))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ / (16 * Real.sqrt d) := h3
  have hρ_in_dM : 128 * (d : ℝ) * M * (1 + D) * ρ_in ≤ α'₀ := by
    have h1 : c_in ≤ 1 / (128 * (d : ℝ) * M * (1 + D)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : α'₀ ^ 2 ≤ α'₀ := by nlinarith
    have h3 : 128 * (d : ℝ) * M * (1 + D) * (1 / (128 * (d : ℝ) * M * (1 + D))) = 1 := by
      field_simp [hd_pos.ne',show M ≠ 0 by linarith,show (1 + D) ≠ 0 by linarith]
    calc 128 * (d : ℝ) * M * (1 + D) * (c_in * α'₀ ^ 2)
        ≤ 128 * (d : ℝ) * M * (1 + D) * (c_in * α'₀) := by gcongr
      _ = (128 * (d : ℝ) * M * (1 + D) * c_in) * α'₀ := by ring
      _ ≤ (128 * (d : ℝ) * M * (1 + D) * (1 / (128 * (d : ℝ) * M * (1 + D)))) * α'₀ := by gcongr
      _ = α'₀ := by rw [h3,one_mul]
  have hρ_in_t : 8 * M * (1 + D) * ρ_in ≤ ρ_t * α'₀ := by
    have h1 : c_in ≤ c_t / (8 * M * (1 + D)) := min_le_left _ _
    have h2 : 8 * M * (1 + D) * (c_t / (8 * M * (1 + D))) = c_t := by
      field_simp [show M ≠ 0 by linarith,show (1 + D) ≠ 0 by linarith]
    calc 8 * M * (1 + D) * (c_in * α'₀ ^ 2)
        = (8 * M * (1 + D) * c_in) * (α'₀ * α'₀) := by ring
      _ ≤ (8 * M * (1 + D) * (c_t / (8 * M * (1 + D)))) * (α'₀ * α'₀) := by gcongr
      _ = ρ_t * α'₀ := by rw [h2]; dsimp only [ρ_t]; ring
  -- Point bound: `y z + t • v z` lies inside `ball (r2c w₁.1) (δ / (2 * √d)) ⊆ ball (r2c w₁.1) δ`
  have hp_dist : ∀ z ∈ U, ∀ t ∈ closedBall (ℓ₀ : ℂ) ρ_t,
      ‖(y z + t • v z) - r2c w₁.1‖ ≤ ‖y z - r2c w₀.1‖ + (D + 1) * ‖v z - r2c w₀.2‖ + ‖t - (ℓ₀ : ℂ)‖ ∧
      ‖(y z + t • v z) - r2c w₁.1‖ < δ / (2 * Real.sqrt d) ∧
      ‖v z‖ ≤ 2 := by
    intro z hz t ht
    have hdt : ‖t - (ℓ₀ : ℂ)‖ ≤ ρ_t := by simpa [mem_closedBall,dist_eq_norm] using ht
    have hdy : ‖y z - r2c w₀.1‖ < ρ_in := hy_bd z hz
    have hdv : ‖v z - r2c w₀.2‖ < ρ_in := hv_bd z hz
    have hu0 : ‖r2c w₀.2‖ ≤ 1 := (norm_r2c_le w₀.2).trans hw₀.2.1.le
    have hv_norm : ‖v z‖ ≤ 2 := by
      calc ‖v z‖ = ‖r2c w₀.2 + (v z - r2c w₀.2)‖ := by abel_nf
        _ ≤ ‖r2c w₀.2‖ + ‖v z - r2c w₀.2‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 4 := by linarith only [hu0,hdv,hρ_in_le_quarter]
        _ ≤ 2 := by norm_num
    have hdecomp : (y z + t • v z) - r2c w₁.1 =
        (y z - r2c w₀.1) + (ℓ₀ : ℂ) • (v z - r2c w₀.2) +
          (t - (ℓ₀ : ℂ)) • (v z - r2c w₀.2) + (t - (ℓ₀ : ℂ)) • r2c w₀.2 := by
      have hw1 : r2c w₁.1 = r2c w₀.1 + (ℓ₀ : ℂ) • r2c w₀.2 := by
        change r2c (w₀.1 + ℓ₀ • w₀.2) = _; rw [r2c_add,r2c_smul]
      rw [hw1]; funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    have h1 : ‖(y z + t • v z) - r2c w₁.1‖ ≤
        ‖y z - r2c w₀.1‖ + (D + 1) * ‖v z - r2c w₀.2‖ + ‖t - (ℓ₀ : ℂ)‖ := by
      rw [hdecomp]
      have ha : ‖(ℓ₀ : ℂ) • (v z - r2c w₀.2)‖ ≤ D * ‖v z - r2c w₀.2‖ := by
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hℓ₀_pos]
        exact mul_le_mul_of_nonneg_right hℓ₀_leD (norm_nonneg _)
      have hb : ‖(t - (ℓ₀ : ℂ)) • (v z - r2c w₀.2)‖ ≤ ‖v z - r2c w₀.2‖ := by
        rw [norm_smul]
        calc ‖t - (ℓ₀ : ℂ)‖ * ‖v z - r2c w₀.2‖ ≤ 1 * ‖v z - r2c w₀.2‖ :=
              mul_le_mul_of_nonneg_right (hdt.trans (by linarith only [hρ_t_le1])) (norm_nonneg _)
          _ = ‖v z - r2c w₀.2‖ := one_mul _
      have hc : ‖(t - (ℓ₀ : ℂ)) • r2c w₀.2‖ ≤ ‖t - (ℓ₀ : ℂ)‖ := by
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left hu0 (norm_nonneg _)).trans_eq (mul_one _)
      have htri : ‖(y z - r2c w₀.1) + (ℓ₀ : ℂ) • (v z - r2c w₀.2) +
            (t - (ℓ₀ : ℂ)) • (v z - r2c w₀.2) + (t - (ℓ₀ : ℂ)) • r2c w₀.2‖ ≤
          ‖y z - r2c w₀.1‖ + ‖(ℓ₀ : ℂ) • (v z - r2c w₀.2)‖ +
            ‖(t - (ℓ₀ : ℂ)) • (v z - r2c w₀.2)‖ + ‖(t - (ℓ₀ : ℂ)) • r2c w₀.2‖ := by
        calc _ ≤ ‖(y z - r2c w₀.1) + (ℓ₀ : ℂ) • (v z - r2c w₀.2) +
                (t - (ℓ₀ : ℂ)) • (v z - r2c w₀.2)‖ + ‖(t - (ℓ₀ : ℂ)) • r2c w₀.2‖ := norm_add_le _ _
          _ ≤ ‖(y z - r2c w₀.1) + (ℓ₀ : ℂ) • (v z - r2c w₀.2)‖ +
                ‖(t - (ℓ₀ : ℂ)) • (v z - r2c w₀.2)‖ + ‖(t - (ℓ₀ : ℂ)) • r2c w₀.2‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      linarith only [htri,ha,hb,hc]
    have h2 : ‖(y z + t • v z) - r2c w₁.1‖ < δ / (2 * Real.sqrt d) := by
      have hpos : 0 < δ / (8 * Real.sqrt d) := by positivity
      have hsum : ‖y z - r2c w₀.1‖ + (D + 1) * ‖v z - r2c w₀.2‖ ≤ 2 * (1 + D) * ρ_in := by
        nlinarith only [hdy,hdv,hD1,hρ_in_pos]
      have h8a : δ / (2 * Real.sqrt d) = 4 * (δ / (8 * Real.sqrt d)) := by ring
      have h8b : 2 * (δ / (16 * Real.sqrt d)) = δ / (8 * Real.sqrt d) := by ring
      linarith only [h1,hsum,hdt,hρ_in_δ,hρ_t_δ,hpos,h8a,h8b]
    exact ⟨h1,h2,hv_norm⟩
  have hp_in_δ : ∀ z ∈ U, ∀ t ∈ closedBall (ℓ₀ : ℂ) ρ_t, y z + t • v z ∈ ball (r2c w₁.1) δ := by
    intro z hz t ht
    rw [mem_ball,dist_eq_norm]
    have h2 := (hp_dist z hz t ht).2.1
    have hle : δ / (2 * Real.sqrt d) ≤ δ := div_le_self hδ.le (by linarith only [hsqd])
    exact h2.trans_le hle
  -- Contraction map `G z t := t + (α'₀ : ℂ)⁻¹ * cd.rC (y z + t • v z)`
  let G : ℂ → ℂ → ℂ := fun z t => t + ((α'₀ : ℂ)⁻¹) * cd.rC (y z + t • v z)
  have hG_hol : ∀ τ : ℂ → ℂ, DifferentiableOn ℂ τ U →
      (∀ z ∈ U, τ z ∈ closedBall (ℓ₀ : ℂ) ρ_t) → DifferentiableOn ℂ (fun z => G z (τ z)) U := by
    intro τ hτ_hol hτ_mem
    have hγ_hol : DifferentiableOn ℂ (fun z => y z + τ z • v z) U :=
      hy_hol.add (differentiableOn_cv_smul hτ_hol hv_hol)
    have hr_hol : DifferentiableOn ℂ (fun z => cd.rC (y z + τ z • v z)) U :=
      cd_rC_hol cd hU (fun z hz => ⟨w₁.1,hw₁_inw.1,hp_in_δ z hz (τ z) (hτ_mem z hz)⟩) hγ_hol
    exact hτ_hol.add ((differentiableOn_const _).mul hr_hol)
  have hG_lip : ∀ z ∈ U, ∀ t₁ ∈ closedBall (ℓ₀ : ℂ) ρ_t, ∀ t₂ ∈ closedBall (ℓ₀ : ℂ) ρ_t,
      ‖G z t₁ - G z t₂‖ ≤ (1 / 2) * ‖t₁ - t₂‖ := by
    intro z hz t₁ ht₁ t₂ ht₂
    set p₁ : CV d := y z + t₁ • v z
    set p₂ : CV d := y z + t₂ • v z
    have hp1 : p₁ ∈ ball (r2c w₁.1) δ := hp_in_δ z hz t₁ ht₁
    have hp2 : p₂ ∈ ball (r2c w₁.1) δ := hp_in_δ z hz t₂ ht₂
    have hdiff_p : p₁ - p₂ = (t₁ - t₂) • v z := by
      dsimp only [p₁,p₂]; funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    have hG_eq : G z t₁ - G z t₂ = ((α'₀ : ℂ)⁻¹) *
        ((cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂)) +
          (t₁ - t₂) * ((α'₀ : ℂ) + cdot (cd.gC p₂) (v z))) := by
      have hne : (α'₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα'₀_pos.ne'
      dsimp only [G,p₁,p₂]
      rw [hdiff_p,cdot_smul_right]
      field_simp [hne]; ring
    rw [hG_eq,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hα'₀_pos]
    have hv_bd2 : ‖v z‖ ≤ 2 := (hp_dist z hz t₂ ht₂).2.2
    have hdt12 : ‖t₁ - t₂‖ ≤ 2 * ρ_t := by
      have h1 : ‖t₁ - (ℓ₀ : ℂ)‖ ≤ ρ_t := by simpa [mem_closedBall,dist_eq_norm] using ht₁
      have h2 : ‖t₂ - (ℓ₀ : ℂ)‖ ≤ ρ_t := by simpa [mem_closedBall,dist_eq_norm] using ht₂
      have heq : t₁ - t₂ = (t₁ - (ℓ₀ : ℂ)) - (t₂ - (ℓ₀ : ℂ)) := by ring
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith only [h1,h2])
    have hterm1 : ‖cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂)‖ ≤ (α'₀ / 4) * ‖t₁ - t₂‖ := by
      have htay := rC_taylor_err cd hw₁_inw.1 hp2 hp1
      have hnp : ‖p₁ - p₂‖ ^ 2 = ‖t₁ - t₂‖ ^ 2 * ‖v z‖ ^ 2 := by rw [hdiff_p,norm_smul,mul_pow]
      rw [hnp] at htay
      have h1 : ‖t₁ - t₂‖ ^ 2 * ‖v z‖ ^ 2 ≤ (2 * ρ_t * ‖t₁ - t₂‖) * 4 := by
        have hv4 : ‖v z‖ ^ 2 ≤ 4 := by nlinarith only [hv_bd2,norm_nonneg (v z)]
        have ht2' : ‖t₁ - t₂‖ ^ 2 ≤ (2 * ρ_t) * ‖t₁ - t₂‖ := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hdt12 (norm_nonneg _)
        exact mul_le_mul ht2' hv4 (sq_nonneg _) (by positivity)
      have hpos_t : 0 ≤ (d : ℝ) * M * ρ_t := by positivity
      calc ‖cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂)‖
          ≤ (d : ℝ) * M * (‖t₁ - t₂‖ ^ 2 * ‖v z‖ ^ 2) := htay
        _ ≤ (d : ℝ) * M * ((2 * ρ_t * ‖t₁ - t₂‖) * 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (8 * (d : ℝ) * M * ρ_t) * ‖t₁ - t₂‖ := by ring
        _ ≤ (α'₀ / 4) * ‖t₁ - t₂‖ := mul_le_mul_of_nonneg_right (by linarith only [hρ_t_dM,hpos_t]) (norm_nonneg _)
    have hterm2 : ‖(α'₀ : ℂ) + cdot (cd.gC p₂) (v z)‖ ≤ α'₀ / 4 := by
      have hg1 : cd.gC (r2c w₁.1) = r2c (gradient (sd Ω) w₁.1) :=
        cd.real_gC w₁.1 ⟨w₁.1,hw₁_inw.1,by simpa using hδ⟩
      have hdot1 : cdot (cd.gC (r2c w₁.1)) (r2c w₀.2) = -(α'₀ : ℂ) := by
        rw [hg1,cdot_r2c,hα'₀_eq]
        have : ⟪gradient (sd Ω) w₁.1, w₀.2⟫ = -⟪w₀.2, normal Ω w₁.1⟫ := by
          rw [normal,inner_neg_right,real_inner_comm,neg_neg]
        rw [this,Complex.ofReal_neg]
      have hsplit : (α'₀ : ℂ) + cdot (cd.gC p₂) (v z) =
          cdot (cd.gC p₂ - cd.gC (r2c w₁.1)) (v z) + cdot (cd.gC (r2c w₁.1)) (v z - r2c w₀.2) := by
        rw [cdot_sub_left,cdot_sub_right,hdot1]; ring
      rw [hsplit]
      have ha : ‖cdot (cd.gC p₂ - cd.gC (r2c w₁.1)) (v z)‖ ≤
          2 * (d : ℝ) * M * (2 * (1 + D) * ρ_in + ρ_t) := by
        have hglip : ‖cd.gC p₂ - cd.gC (r2c w₁.1)‖ ≤ M * ‖p₂ - r2c w₁.1‖ :=
          cd.gC_lip w₁.1 hw₁_inw.1 p₂ hp2 (r2c w₁.1) (mem_ball_self hδ)
        have hp2_bd : ‖p₂ - r2c w₁.1‖ ≤ 2 * (1 + D) * ρ_in + ρ_t := by
          have h0 := (hp_dist z hz t₂ ht₂).1
          have hdy := hy_bd z hz
          have hdv := hv_bd z hz
          have hdt2 : ‖t₂ - (ℓ₀ : ℂ)‖ ≤ ρ_t := by simpa [mem_closedBall,dist_eq_norm] using ht₂
          nlinarith only [h0,hdy,hdv,hdt2,hD1,hρ_in_pos]
        calc ‖cdot (cd.gC p₂ - cd.gC (r2c w₁.1)) (v z)‖
            ≤ (d : ℝ) * ‖cd.gC p₂ - cd.gC (r2c w₁.1)‖ * ‖v z‖ := norm_cdot_le _ _
          _ ≤ (d : ℝ) * (M * (2 * (1 + D) * ρ_in + ρ_t)) * 2 := by
              have h1 := hglip.trans (mul_le_mul_of_nonneg_left hp2_bd (by linarith only [hM]))
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hd_pos.le) hv_bd2 (norm_nonneg _) (by positivity)
          _ = 2 * (d : ℝ) * M * (2 * (1 + D) * ρ_in + ρ_t) := by ring
      have hb : ‖cdot (cd.gC (r2c w₁.1)) (v z - r2c w₀.2)‖ ≤ (d : ℝ) * M * ρ_in := by
        have hgb : ‖cd.gC (r2c w₁.1)‖ ≤ M := cd.gC_bd w₁.1 hw₁_inw.1 (r2c w₁.1) (mem_ball_self hδ)
        calc ‖cdot (cd.gC (r2c w₁.1)) (v z - r2c w₀.2)‖
            ≤ (d : ℝ) * ‖cd.gC (r2c w₁.1)‖ * ‖v z - r2c w₀.2‖ := norm_cdot_le _ _
          _ ≤ (d : ℝ) * M * ρ_in := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hgb hd_pos.le) (hv_bd z hz).le
                (norm_nonneg _) (by positivity)
      have hfin : 2 * (d : ℝ) * M * (2 * (1 + D) * ρ_in + ρ_t) + (d : ℝ) * M * ρ_in ≤
          5 * (d : ℝ) * M * (1 + D) * ρ_in + 2 * (d : ℝ) * M * ρ_t := by
        have hpos : 0 ≤ (d : ℝ) * M * ρ_in := by positivity
        nlinarith only [hD1,hpos]
      have hp1 : 0 ≤ (d : ℝ) * M * (1 + D) * ρ_in := by positivity
      have hp2 : 0 ≤ (d : ℝ) * M * ρ_t := by positivity
      exact (norm_add_le _ _).trans (by linarith only [ha,hb,hfin,hρ_in_dM,hρ_t_dM,hp1,hp2])
    have hsum : ‖(cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂)) +
          (t₁ - t₂) * ((α'₀ : ℂ) + cdot (cd.gC p₂) (v z))‖ ≤ (α'₀ / 2) * ‖t₁ - t₂‖ := by
      calc _ ≤ ‖cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂)‖ +
                ‖t₁ - t₂‖ * ‖(α'₀ : ℂ) + cdot (cd.gC p₂) (v z)‖ := by
              simpa [norm_mul] using norm_add_le (cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂))
                ((t₁ - t₂) * ((α'₀ : ℂ) + cdot (cd.gC p₂) (v z)))
        _ ≤ (α'₀ / 4) * ‖t₁ - t₂‖ + ‖t₁ - t₂‖ * (α'₀ / 4) := by gcongr
        _ = (α'₀ / 2) * ‖t₁ - t₂‖ := by ring
    calc α'₀⁻¹ * ‖(cd.rC p₁ - cd.rC p₂ - cdot (cd.gC p₂) (p₁ - p₂)) +
            (t₁ - t₂) * ((α'₀ : ℂ) + cdot (cd.gC p₂) (v z))‖
        ≤ α'₀⁻¹ * ((α'₀ / 2) * ‖t₁ - t₂‖) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hα'₀_pos.le)
      _ = (1 / 2) * ‖t₁ - t₂‖ := by field_simp [hα'₀_pos.ne']
  have hG_init_est : ∀ z ∈ U,
      ‖G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ)‖ ≤
        (2 * M * (1 + D) / α'₀) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ := by
    intro z hz
    have hp0 := hp_in_δ z hz (ℓ₀ : ℂ) (mem_closedBall_self hρ_t_pos.le)
    have hr1 : cd.rC (r2c w₁.1) = 0 := by
      rw [cd.real_rC w₁.1 ⟨w₁.1,hw₁_inw.1,by simpa using hδ⟩,sd_boundary hw₁_inw.1,Complex.ofReal_zero]
    have hdiff : G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ) =
        ((α'₀ : ℂ)⁻¹) * (cd.rC (y z + (ℓ₀ : ℂ) • v z) - cd.rC (r2c w₁.1)) := by
      dsimp only [G]; rw [hr1,sub_zero]; ring
    rw [hdiff,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hα'₀_pos]
    have hlip := cd.rC_lip w₁.1 hw₁_inw.1 (y z + (ℓ₀ : ℂ) • v z) hp0 (r2c w₁.1) (mem_ball_self hδ)
    have hdist0 : ‖(y z + (ℓ₀ : ℂ) • v z) - r2c w₁.1‖ ≤
        2 * (1 + D) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ := by
      have h0 := (hp_dist z hz (ℓ₀ : ℂ) (mem_closedBall_self hρ_t_pos.le)).1
      rw [sub_self,norm_zero,add_zero] at h0
      have hmy : ‖y z - r2c w₀.1‖ ≤ max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ := le_max_left _ _
      have hmv : ‖v z - r2c w₀.2‖ ≤ max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ := le_max_right _ _
      have hm0 : 0 ≤ max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ := le_trans (norm_nonneg _) hmy
      nlinarith only [h0,hmy,hmv,hD1,hm0]
    calc α'₀⁻¹ * ‖cd.rC (y z + (ℓ₀ : ℂ) • v z) - cd.rC (r2c w₁.1)‖
        ≤ α'₀⁻¹ * (M * (2 * (1 + D) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖)) := by
          exact mul_le_mul_of_nonneg_left
            (hlip.trans (mul_le_mul_of_nonneg_left hdist0 (by linarith only [hM]))) (by positivity)
      _ = (2 * M * (1 + D) / α'₀) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ := by ring
  have hG_init : ∀ z ∈ U, ‖G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ)‖ ≤ ρ_t / 2 := fun z hz => by
    have hm : max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ ≤ ρ_in := max_le (hy_bd z hz).le (hv_bd z hz).le
    calc ‖G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ)‖
        ≤ (2 * M * (1 + D) / α'₀) * ρ_in :=
          (hG_init_est z hz).trans (mul_le_mul_of_nonneg_left hm (by positivity))
      _ = (2 * M * (1 + D) * ρ_in) / α'₀ := by ring
      _ ≤ (ρ_t * α'₀ / 2) / α'₀ := by
          have hpos : 0 ≤ M * (1 + D) * ρ_in := by positivity
          exact div_le_div_of_nonneg_right (by linarith only [hρ_in_t,hpos]) hα'₀_pos.le
      _ = ρ_t / 2 := by field_simp [hα'₀_pos.ne']
  obtain ⟨T,hT_hol,hT_mem,hT_fix,hT_dist,hT_uniq⟩ :=
    holomorphic_banach_fixed_point hU hρ_t_pos hG_hol hG_init hG_lip
  let y' : ℂ → CV d := fun z => y z + T z • v z
  let v' : ℂ → CV d := fun z => reflectC (cd.nC (y' z)) (v z)
  have hy'_in : ∀ z ∈ U, y' z ∈ ball (r2c w₁.1) δ := fun z hz => hp_in_δ z hz (T z) (hT_mem z hz)
  have hy'_hol : DifferentiableOn ℂ y' U := hy_hol.add (differentiableOn_cv_smul hT_hol hv_hol)
  have hn'_hol : DifferentiableOn ℂ (fun z => cd.nC (y' z)) U :=
    cd.nC_hol hU (fun z hz => ⟨w₁.1,hw₁_inw.1,hy'_in z hz⟩) hy'_hol
  have hv'_hol : DifferentiableOn ℂ v' U := by
    unfold v' reflectC
    exact hv_hol.sub (differentiableOn_cv_smul ((differentiableOn_const 2).mul (differentiableOn_cdot hv_hol hn'_hol)) hn'_hol)
  have hr'_zero : ∀ z ∈ U, cd.rC (y' z) = 0 := fun z hz => by
    have hfix := hT_fix z hz
    dsimp only [G] at hfix
    have hmul : ((α'₀ : ℂ)⁻¹) * cd.rC (y' z) = 0 := by
      have : T z + ((α'₀ : ℂ)⁻¹) * cd.rC (y' z) = T z + 0 := by simpa using hfix
      exact add_left_cancel this
    have hne : ((α'₀ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hα'₀_pos.ne')
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hdev_bd : ∀ z ∈ U,
      ‖y' z - r2c w₁.1‖ ≤ (C_step / α'₀) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ ∧
      ‖v' z - r2c w₁.2‖ ≤ (C_step / α'₀) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ := by
    intro z hz
    set m := max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖
    have hm_nn : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
    have hT_m : ‖T z - (ℓ₀ : ℂ)‖ ≤ (4 * M * (1 + D) / α'₀) * m := by
      calc ‖T z - (ℓ₀ : ℂ)‖ ≤ 2 * ‖G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ)‖ := hT_dist z hz
        _ ≤ 2 * ((2 * M * (1 + D) / α'₀) * m) := mul_le_mul_of_nonneg_left (hG_init_est z hz) (by norm_num)
        _ = (4 * M * (1 + D) / α'₀) * m := by ring
    have hy'_m : ‖y' z - r2c w₁.1‖ ≤ (C_y / α'₀) * m := by
      have h0 := (hp_dist z hz (T z) (hT_mem z hz)).1
      have h1 : ‖y z - r2c w₀.1‖ + (D + 1) * ‖v z - r2c w₀.2‖ ≤ (2 + D) * m := by
        have hD0 : 0 ≤ D + 1 := by linarith only [hD1]
        nlinarith only [le_max_left ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖,
          le_max_right ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖,hD0]
      have h2 : (2 + D) * m ≤ ((2 + D) / α'₀) * m := by
        have : (2 + D) ≤ (2 + D) / α'₀ := le_div_iff₀ hα'₀_pos |>.mpr (by nlinarith only [hα'₀_le1,hD1])
        exact mul_le_mul_of_nonneg_right this hm_nn
      have h3 : (2 + D) + 4 * M * (1 + D) ≤ C_y := by
        have hMD : (1 : ℝ) ≤ 4 * M * (1 + D) := by nlinarith only [hM,hD1]
        dsimp only [C_y]; linarith only [hMD]
      calc ‖y' z - r2c w₁.1‖
          ≤ (2 + D) * m + (4 * M * (1 + D) / α'₀) * m := by linarith only [h0,h1,hT_m]
        _ ≤ ((2 + D) / α'₀) * m + (4 * M * (1 + D) / α'₀) * m := by linarith only [h2]
        _ = ((2 + D + 4 * M * (1 + D)) / α'₀) * m := by ring
        _ ≤ (C_y / α'₀) * m := by
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 hα'₀_pos.le) hm_nn
    have hCy_le : C_y ≤ C_step := by
      have h1 : C_y ≤ (1 + 2 * (d : ℝ) * M ^ 2) + (8 * (d : ℝ) * M ^ 2 + 1) * C_y := by
        have hCy0 : 0 ≤ C_y := by dsimp only [C_y]; positivity
        have ha : 0 ≤ 2 * (d : ℝ) * M ^ 2 := by positivity
        have hb : 0 ≤ 8 * (d : ℝ) * M ^ 2 * C_y := by positivity
        linarith only [ha,hb]
      exact h1.trans (le_max_right _ _)
    refine ⟨hy'_m.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCy_le hα'₀_pos.le) hm_nn),?_⟩
    have hv1 : r2c w₁.2 = reflectC (cd.nC (r2c w₁.1)) (r2c w₀.2) := by
      rw [cd.real_nC w₁.1 hw₁_inw.1,reflectC_r2c]; rfl
    rw [hv1]
    have hnb1 := cd.nC_bd w₁.1 hw₁_inw.1 (y' z) (hy'_in z hz)
    have hnb0 := cd.nC_bd w₁.1 hw₁_inw.1 (r2c w₁.1) (mem_ball_self hδ)
    have hnlip := cd.nC_lip w₁.1 hw₁_inw.1 (y' z) (hy'_in z hz) (r2c w₁.1) (mem_ball_self hδ)
    have hv0 : ‖r2c w₀.2‖ ≤ 2 := (norm_r2c_le w₀.2).trans (by linarith only [hw₀.2.1])
    have href := norm_reflectC_sub_le hM hnb1 hnb0 (hp_dist z hz (T z) (hT_mem z hz)).2.2 hv0
    have hv_m : ‖v z - r2c w₀.2‖ ≤ m / α'₀ := by
      have h1 : ‖v z - r2c w₀.2‖ ≤ m := le_max_right _ _
      exact h1.trans (le_div_iff₀ hα'₀_pos |>.mpr (by nlinarith only [hm_nn,hα'₀_le1]))
    have h_final : (1 + 2 * (d : ℝ) * M ^ 2) * (m / α'₀) + (8 * (d : ℝ) * M) * (M * ((C_y / α'₀) * m)) =
        (((1 + 2 * (d : ℝ) * M ^ 2) + 8 * (d : ℝ) * M ^ 2 * C_y) / α'₀) * m := by ring
    have hC_ge : (1 + 2 * (d : ℝ) * M ^ 2) + 8 * (d : ℝ) * M ^ 2 * C_y ≤ C_step := by
      have hCy0 : 0 ≤ C_y := by dsimp only [C_y]; positivity
      exact (by linarith only [hCy0] : _ ≤ (1 + 2 * (d : ℝ) * M ^ 2) + (8 * (d : ℝ) * M ^ 2 + 1) * C_y).trans
        (le_max_right _ _)
    calc ‖v' z - reflectC (cd.nC (r2c w₁.1)) (r2c w₀.2)‖
        ≤ (1 + 2 * (d : ℝ) * M ^ 2) * ‖v z - r2c w₀.2‖ + (8 * (d : ℝ) * M) * ‖cd.nC (y' z) - cd.nC (r2c w₁.1)‖ := href
      _ ≤ (1 + 2 * (d : ℝ) * M ^ 2) * (m / α'₀) + (8 * (d : ℝ) * M) * (M * ((C_y / α'₀) * m)) := by
          gcongr; exact hnlip.trans (mul_le_mul_of_nonneg_left hy'_m (by linarith only [hM]))
      _ = (((1 + 2 * (d : ℝ) * M ^ 2) + 8 * (d : ℝ) * M ^ 2 * C_y) / α'₀) * m := h_final
      _ ≤ (C_step / α'₀) * m := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC_ge hα'₀_pos.le) hm_nn
  -- Real agreement via 1D real IVT on `Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t)` + uniqueness `hT_uniq`
  have hreal : ∀ z ∈ U, ∀ w : V d × V d, Inward Ω w → y z = r2c w.1 → v z = r2c w.2 →
      y' z = r2c (billiardNext Ω w).1 ∧ v' z = r2c (billiardNext Ω w).2 := by
    intro z hz w hw hyz hvz
    let gR : ℝ → ℝ := fun t => t + α'₀⁻¹ * sd Ω (w.1 + t • w.2)
    have hR_eq : ∀ t ∈ Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t), (gR t : ℂ) = G z (t : ℂ) := fun t ht => by
      have htC : (t : ℂ) ∈ closedBall (ℓ₀ : ℂ) ρ_t := by
        rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
        exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
      have hdistC := (hp_dist z hz (t : ℂ) htC).2.1
      rw [hyz,hvz,← r2c_smul,← r2c_add,← r2c_sub] at hdistC
      have hdistR : ‖(w.1 + t • w.2) - w₁.1‖ < δ := by
        calc ‖(w.1 + t • w.2) - w₁.1‖
            ≤ Real.sqrt d * ‖r2c ((w.1 + t • w.2) - w₁.1)‖ := norm_le_sqrt_mul_norm_r2c _
          _ < Real.sqrt d * (δ / (2 * Real.sqrt d)) := mul_lt_mul_of_pos_left hdistC (by positivity)
          _ = δ / 2 := by field_simp [show Real.sqrt d ≠ 0 by positivity]
          _ < δ := by linarith only [hδ]
      have hrc := cd.real_rC (w.1 + t • w.2) ⟨w₁.1,hw₁_inw.1,hdistR⟩
      dsimp only [gR,G]
      rw [hyz,hvz,← r2c_smul,← r2c_add,hrc]
      push_cast; rfl
    have hR_maps : ∀ t ∈ Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t), |gR t - ℓ₀| ≤ ρ_t := fun t ht => by
      have htC : (t : ℂ) ∈ closedBall (ℓ₀ : ℂ) ρ_t := by
        rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
        exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
      have h1 : ‖G z (t : ℂ) - (ℓ₀ : ℂ)‖ ≤ ρ_t := by
        have htri : ‖G z (t : ℂ) - (ℓ₀ : ℂ)‖ ≤ ‖G z (t : ℂ) - G z (ℓ₀ : ℂ)‖ + ‖G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (G z (t : ℂ) - G z (ℓ₀ : ℂ)) (G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ))
        have hlip := hG_lip z hz (t : ℂ) htC (ℓ₀ : ℂ) (mem_closedBall_self hρ_t_pos.le)
        have hdt : ‖(t : ℂ) - (ℓ₀ : ℂ)‖ ≤ ρ_t := by simpa [mem_closedBall,dist_eq_norm] using htC
        have hi := hG_init z hz
        linarith only [htri,hlip,hdt,hi]
      rw [← hR_eq t ht,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h1
      exact h1
    have hcont : ContinuousOn (fun t : ℝ => gR t - t) (Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t)) := by
      have hsd_cont : Continuous (sd Ω) :=
        (Metric.continuous_infDist_pt Ωᶜ).sub (Metric.continuous_infDist_pt Ω)
      have hc : Continuous (fun t : ℝ => α'₀⁻¹ * sd Ω (w.1 + t • w.2)) :=
        continuous_const.mul (hsd_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
      exact (hc.congr fun t => by dsimp only [gR]; ring).continuousOn
    have hleft_ge : (0 : ℝ) ≤ gR (ℓ₀ - ρ_t) - (ℓ₀ - ρ_t) := by
      have h := (abs_le.mp (hR_maps (ℓ₀ - ρ_t) ⟨le_rfl,by linarith only [hρ_t_pos]⟩)).1
      linarith only [h]
    have hright_le : gR (ℓ₀ + ρ_t) - (ℓ₀ + ρ_t) ≤ 0 := by
      have h := (abs_le.mp (hR_maps (ℓ₀ + ρ_t) ⟨by linarith only [hρ_t_pos],le_rfl⟩)).2
      linarith only [h]
    obtain ⟨t_r,ht_r_mem,ht_r_zero⟩ := intermediate_value_Icc' (by linarith only [hρ_t_pos] : ℓ₀ - ρ_t ≤ ℓ₀ + ρ_t)
      hcont ⟨hright_le,hleft_ge⟩
    have ht_r_fix : G z (t_r : ℂ) = (t_r : ℂ) := by
      rw [← hR_eq t_r ht_r_mem]; exact_mod_cast (sub_eq_zero.mp ht_r_zero)
    have ht_r_cb : (t_r : ℂ) ∈ closedBall (ℓ₀ : ℂ) ρ_t := by
      rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
      exact ⟨by linarith only [ht_r_mem.1],by linarith only [ht_r_mem.2]⟩
    have hTz : T z = (t_r : ℂ) := (hT_uniq z hz (t_r : ℂ) ht_r_cb ht_r_fix).symm
    have htr_pos : 0 < t_r := by linarith only [ht_r_mem.1,hρ_t_half,hℓ₀_pos]
    have hsd0 : sd Ω (w.1 + t_r • w.2) = 0 := by
      have h1 : α'₀⁻¹ * sd Ω (w.1 + t_r • w.2) = 0 := by
        dsimp only [gR] at ht_r_zero; linarith only [ht_r_zero]
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hα'₀_pos.ne')
    have hfr : w.1 + t_r • w.2 ∈ frontier Ω := (sd_eq_zero_iff hΩ).mp hsd0
    have hcl : chordLen Ω w.1 w.2 = t_r := chordLen_eq_of_hit hΩ hconv hw.1 hw.2.1 hw.2.2 htr_pos hfr
    have hy'_eq : y' z = r2c (billiardNext Ω w).1 := by
      dsimp only [y',billiardNext]
      rw [hyz,hvz,hTz,← hcl,← r2c_smul,← r2c_add]
    refine ⟨hy'_eq,?_⟩
    dsimp only [v']
    rw [hy'_eq,hvz,cd.real_nC (billiardNext Ω w).1 (by dsimp only [billiardNext]; rw [hcl]; exact hfr),reflectC_r2c]
    rfl
  have hT_center : ∀ z ∈ U, y z = r2c w₀.1 → v z = r2c w₀.2 → T z = (ℓ₀ : ℂ) := fun z hz hy0 hv0 => by
    have hr1 : cd.rC (r2c w₁.1) = 0 := by
      rw [cd.real_rC w₁.1 ⟨w₁.1, hw₁_inw.1, by simpa using hδ⟩, sd_boundary hw₁_inw.1, Complex.ofReal_zero]
    have hfix0 : G z (ℓ₀ : ℂ) = (ℓ₀ : ℂ) := by
      dsimp only [G]
      have heq : y z + (ℓ₀ : ℂ) • v z = r2c w₁.1 := by
        rw [hy0, hv0, ← r2c_smul, ← r2c_add]; rfl
      rw [heq, hr1, mul_zero, add_zero]
    exact (hT_uniq z hz (ℓ₀ : ℂ) (mem_closedBall_self hρ_t_pos.le) hfix0).symm
  have hT_root_uniq : ∀ z ∈ U, ∀ t' ∈ closedBall (ℓ₀ : ℂ) ρ_t, cd.rC (y z + t' • v z) = 0 → t' = T z :=
    fun z hz t' ht' hr0 => hT_uniq z hz t' ht' (by dsimp only [G]; rw [hr0, mul_zero, add_zero])
  exact ⟨T, y', v', hT_hol, hy'_hol, hv'_hol, fun z hz => ⟨rfl, rfl, hy'_in z hz, hr'_zero z hz, hT_mem z hz⟩,
    hT_root_uniq, hT_center, hdev_bd, hreal⟩

theorem one_step_complex_general {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (cd : ComplexBoundaryData d Ω) :
    ∃ (c_in C_step : ℝ), 0 < c_in ∧ 1 ≤ C_step ∧
      ∀ {w₀ : V d × V d}, Inward Ω w₀ →
        let w₁ := billiardNext Ω w₀
        let α'₀ := inc Ω w₁
        ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
          DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
          (∀ z ∈ U, ‖y z - r2c w₀.1‖ < c_in * α'₀ ^ 2) →
          (∀ z ∈ U, ‖v z - r2c w₀.2‖ < c_in * α'₀ ^ 2) →
          ∃ y' v' : ℂ → CV d,
            DifferentiableOn ℂ y' U ∧ DifferentiableOn ℂ v' U ∧
            (∀ z ∈ U, cd.rC (y' z) = 0) ∧
            (∀ z ∈ U, ‖y' z - r2c w₁.1‖ ≤
                (C_step / α'₀) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ ∧
              ‖v' z - r2c w₁.2‖ ≤
                (C_step / α'₀) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖) ∧
            (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
              y z = r2c w.1 → v z = r2c w.2 →
              y' z = r2c (billiardNext Ω w).1 ∧ v' z = r2c (billiardNext Ω w).2) := by
  obtain ⟨c_in, _, C_step, hc, _, hC, h⟩ := one_step_complex_general_explicit hΩ hconv hana cd
  refine ⟨c_in, C_step, hc, hC, fun {w₀} hw₀ {U} {y} {v} hU hy hv hyb hvb => ?_⟩
  obtain ⟨_, y', v', _, hy', hv', hprops, _, _, hdev, hreal⟩ := h hw₀ hU hy hv hyb hvb
  exact ⟨y', v', hy', hv', fun z hz => (hprops z hz).2.2.2.1, hdev, hreal⟩

/-! ## Positive-curvature one-step holomorphic extension (uniform radius & Lipschitz bound) -/

/-- Existence of a unit vector orthogonal to a given vector in dimension `d ≥ 2`. -/
lemma exists_unit_ortho {d : ℕ} (hd : 2 ≤ d) (n : V d) :
    ∃ v : V d, ‖v‖ = 1 ∧ ⟪v, n⟫ = 0 := by
  let e₀ : V d := axis ⟨0,by omega⟩
  let e₁ : V d := axis ⟨1,by omega⟩
  have he0 : ‖e₀‖ = 1 := by simp [e₀,axis]
  have he1 : ‖e₁‖ = 1 := by simp [e₁,axis]
  have he01 : ⟪e₀, e₁⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,star_trivial,e₀,e₁,axis,EuclideanSpace.single]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : k = ⟨0,by omega⟩
    · subst hk0; simp
    · simp [Ne.symm hk0]
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨e₀,he0,by simp⟩
  let m : V d := ‖n‖⁻¹ • n
  have hm1 : ‖m‖ = 1 := by
    dsimp only [m]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hn0)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn0)]
  let w₀ : V d := e₀ - ⟪e₀, m⟫ • m
  let w₁ : V d := e₁ - ⟪e₁, m⟫ • m
  have hw0_orth : ⟪w₀, n⟫ = 0 := by
    have h1 : ⟪w₀, m⟫ = 0 := by
      dsimp only [w₀]; rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hm1,one_pow,mul_one,sub_self]
    have hn_eq : n = ‖n‖ • m := by
      dsimp only [m]; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn0),one_smul]
    rw [hn_eq,real_inner_smul_right,h1,mul_zero]
  have hw1_orth : ⟪w₁, n⟫ = 0 := by
    have h1 : ⟪w₁, m⟫ = 0 := by
      dsimp only [w₁]; rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hm1,one_pow,mul_one,sub_self]
    have hn_eq : n = ‖n‖ • m := by
      dsimp only [m]; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn0),one_smul]
    rw [hn_eq,real_inner_smul_right,h1,mul_zero]
  by_cases h0 : w₀ ≠ 0
  · refine ⟨‖w₀‖⁻¹ • w₀,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    · rw [real_inner_smul_left,hw0_orth,mul_zero]
  · have h1 : w₁ ≠ 0 := by
      intro h1z
      have h0z : w₀ = 0 := not_not.mp h0
      have he0m : e₀ = ⟪e₀, m⟫ • m := sub_eq_zero.mp h0z
      have he1m : e₁ = ⟪e₁, m⟫ • m := sub_eq_zero.mp h1z
      have hsq0 : |⟪e₀, m⟫| = 1 := by
        have := congrArg norm he0m
        rw [he0,norm_smul,Real.norm_eq_abs,hm1,mul_one] at this; exact this.symm
      have hsq1 : |⟪e₁, m⟫| = 1 := by
        have := congrArg norm he1m
        rw [he1,norm_smul,Real.norm_eq_abs,hm1,mul_one] at this; exact this.symm
      have hprod : ⟪e₀, e₁⟫ = ⟪e₀, m⟫ * ⟪e₁, m⟫ := by
        calc ⟪e₀, e₁⟫ = ⟪⟪e₀, m⟫ • m, ⟪e₁, m⟫ • m⟫ := by rw [← he0m,← he1m]
          _ = ⟪e₀, m⟫ * (⟪e₁, m⟫ * ⟪m, m⟫) := by
              rw [real_inner_smul_left (x := m),real_inner_smul_right (y := m)]
          _ = ⟪e₀, m⟫ * ⟪e₁, m⟫ := by rw [real_inner_self_eq_norm_sq,hm1,one_pow,mul_one]
      have hzero : ⟪e₀, m⟫ * ⟪e₁, m⟫ = 0 := by linarith
      have habs := congrArg abs hzero
      rw [abs_mul,hsq0,hsq1,mul_one,abs_zero] at habs
      norm_num at habs
    refine ⟨‖w₁‖⁻¹ • w₁,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h1)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
    · rw [real_inner_smul_left,hw1_orth,mul_zero]

private lemma domain_frontier_compact {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    IsCompact (frontier Ω) := by
  obtain ⟨R,hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  exact (isCompact_closedBall (0 : V d) R).of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall))

private lemma domain_frontier_nonempty {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) :
    (frontier Ω).Nonempty := by
  have hd : 2 ≤ d := hΩ.1
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hcl : IsClosed Ω := by
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro x hx
    by_contra hxΩ
    have hfr : x ∈ frontier Ω := ⟨hx,by rw [hΩ.2.2.1.interior_eq]; exact hxΩ⟩
    rw [hempty] at hfr; exact hfr
  have huniv : Ω = Set.univ := isClopen_iff.mp ⟨hcl,hΩ.2.2.1⟩ |>.resolve_left hΩ.2.1.ne_empty
  obtain ⟨R,hR⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  have hmem : (max R 0 + 1) • axis (⟨0,by omega⟩ : Fin d) ∈ closedBall (0 : V d) R :=
    hR (huniv ▸ Set.mem_univ _)
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    show ‖(axis (⟨0,by omega⟩ : Fin d) : V d)‖ = 1 by simp [axis],mul_one] at hmem
  linarith [le_max_left R 0]

private lemma normal_contDiffAt_frontier {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {y : V d} (hy : y ∈ frontier Ω) : ContDiffAt ℝ ∞ (normal Ω) y := by
  have hcd : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy
  have hgr : ContDiffAt ℝ ∞ (gradient (sd Ω)) y :=
    (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp y
      (hcd.fderiv_right (m := ∞) (by simp))
  exact hgr.neg

private lemma shape_continuousAt_frontier {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {p : V d × V d} (hp : p.1 ∈ frontier Ω) :
    ContinuousAt (fun q : V d × V d => shape Ω q.1 q.2) p := by
  have hnc : ContDiffAt ℝ ∞ (normal Ω) p.1 := normal_contDiffAt_frontier hΩ hp
  have hfd_cont : ContinuousAt (fderiv ℝ (normal Ω)) p.1 :=
    (hnc.fderiv_right (m := (0 : ℕ)) (by simp)).continuousAt
  have h1 : ContinuousAt (fun q : V d × V d => fderiv ℝ (normal Ω) q.1 q.2) p :=
    (hfd_cont.comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt
  exact h1.inner (𝕜 := ℝ) continuous_snd.continuousAt

/-- Compactness gives a uniform positive lower bound on the shape operator under `positiveCurvature Ω`. -/
private lemma pos_curv_uniform_lower {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hpc : positiveCurvature Ω) :
    ∃ κ_min : ℝ, 0 < κ_min ∧
      ∀ y ∈ frontier Ω, ∀ v : V d, ‖v‖ = 1 → ⟪v, normal Ω y⟫ = 0 → κ_min ≤ shape Ω y v := by
  have hS_comp : IsCompact (frontier Ω ×ˢ sphere (0 : V d) 1) :=
    (domain_frontier_compact hΩ).prod (isCompact_sphere 0 1)
  have hS_cl : IsClosed (frontier Ω ×ˢ sphere (0 : V d) 1) :=
    isClosed_frontier.prod isClosed_sphere
  have hg_cont : ContinuousOn (fun p : V d × V d => ⟪p.2, normal Ω p.1⟫)
      (frontier Ω ×ˢ sphere (0 : V d) 1) := fun p hp =>
    (continuousAt_snd.inner (𝕜 := ℝ)
      ((normal_contDiffAt_frontier hΩ hp.1).continuousAt.comp continuousAt_fst)).continuousWithinAt
  have hUT_cl : IsClosed ((frontier Ω ×ˢ sphere (0 : V d) 1) ∩
      (fun p : V d × V d => ⟪p.2, normal Ω p.1⟫) ⁻¹' {(0 : ℝ)}) :=
    hg_cont.preimage_isClosed_of_isClosed hS_cl isClosed_singleton
  have hUT_comp : IsCompact ((frontier Ω ×ˢ sphere (0 : V d) 1) ∩
      (fun p : V d × V d => ⟪p.2, normal Ω p.1⟫) ⁻¹' {(0 : ℝ)}) :=
    hS_comp.of_isClosed_subset hUT_cl inter_subset_left
  have hUT_ne : ((frontier Ω ×ˢ sphere (0 : V d) 1) ∩
      (fun p : V d × V d => ⟪p.2, normal Ω p.1⟫) ⁻¹' {(0 : ℝ)}).Nonempty := by
    obtain ⟨y,hy⟩ := domain_frontier_nonempty hΩ
    obtain ⟨v,hv1,hvt⟩ := exists_unit_ortho hΩ.1 (normal Ω y)
    exact ⟨(y,v),⟨hy,mem_sphere_zero_iff_norm.mpr hv1⟩,hvt⟩
  have hsh_cont : ContinuousOn (fun p : V d × V d => shape Ω p.1 p.2)
      ((frontier Ω ×ˢ sphere (0 : V d) 1) ∩
      (fun p : V d × V d => ⟪p.2, normal Ω p.1⟫) ⁻¹' {(0 : ℝ)}) :=
    fun p hp => (shape_continuousAt_frontier hΩ hp.1.1).continuousWithinAt
  obtain ⟨p₀,hp₀_mem,hp₀_min⟩ := hUT_comp.exists_isMinOn hUT_ne hsh_cont
  have hv₀_norm : ‖p₀.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp₀_mem.1.2
  have hv₀_ne : p₀.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₀_norm]; norm_num)
  have hp₀_orth : ⟪p₀.2, normal Ω p₀.1⟫ = 0 := hp₀_mem.2
  refine ⟨shape Ω p₀.1 p₀.2,hpc p₀.1 hp₀_mem.1.1 p₀.2 hv₀_ne hp₀_orth,fun y hy v hv1 hvt => ?_⟩
  exact @hp₀_min (y, v) ⟨⟨hy,mem_sphere_zero_iff_norm.mpr hv1⟩,hvt⟩

/-- Complex quadratic form of the Hessian `cd.hC` at `(w, v)`. -/
private def hessQ {d : ℕ} {Ω : Set (V d)} (cd : ComplexBoundaryData d Ω) (w v : CV d) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, cd.hC w i j * v i * v j

private lemma hessQ_r2c_eq_neg_shape {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (cd : ComplexBoundaryData d Ω) {y : V d} (hy : y ∈ frontier Ω) (v : V d) :
    hessQ cd (r2c y) (r2c v) = (-shape Ω y v : ℂ) := by
  have hax : v = ∑ j : Fin d, v j • axis j := by
    apply ext_inner_right ℝ; intro w
    rw [sum_inner,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,star_trivial,real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,star_trivial,axis,EuclideanSpace.single]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hcd : ContDiffAt ℝ ∞ (sd Ω) y := hΩ.2.2.2.2 y hy
  have hgd : DifferentiableAt ℝ (gradient (sd Ω)) y :=
    ((InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp y
      (hcd.fderiv_right (m := 1) (by simp))).differentiableAt one_ne_zero
  have hfneg : fderiv ℝ (normal Ω) y = -fderiv ℝ (gradient (sd Ω)) y := by
    have h1 : normal Ω = fun x => -gradient (sd Ω) x := rfl
    rw [h1]; exact hgd.hasFDerivAt.neg.fderiv
  have hsh : -shape Ω y v = ⟪fderiv ℝ (gradient (sd Ω)) y v, v⟫ := by
    unfold shape; rw [hfneg]; simp [inner_neg_left]
  rw [← Complex.ofReal_neg,hsh]
  have hfv : fderiv ℝ (gradient (sd Ω)) y v = ∑ j : Fin d, v j • fderiv ℝ (gradient (sd Ω)) y (axis j) := by
    conv_lhs => rw [hax]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul]
  have hinner : ⟪fderiv ℝ (gradient (sd Ω)) y v, v⟫ =
      ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ (gradient (sd Ω)) y (axis j) i * v i * v j := by
    rw [hfv,sum_inner]
    trans ∑ j : Fin d, ∑ i : Fin d, fderiv ℝ (gradient (sd Ω)) y (axis j) i * v i * v j
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left,EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct,star_trivial]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_comm
  rw [hinner,Complex.ofReal_sum]
  unfold hessQ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cd.real_hC y hy i j]
  simp only [r2c,Complex.ofReal_mul]

/-- Complex divided chord function `Q(w, v, t) = ∫_0^1 cdot v (cd.gC (w + (s * t) • v)) ds`. -/
private def chordQ {d : ℕ} {Ω : Set (V d)} (cd : ComplexBoundaryData d Ω) (w v : CV d) (t : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, cdot v (cd.gC (w + ((s : ℂ) * t) • v))

private lemma mul_chordQ_eq_sub {d : ℕ} {Ω : Set (V d)} (cd : ComplexBoundaryData d Ω)
    {y₀ : V d} (hy₀ : y₀ ∈ frontier Ω) {w v : CV d} {t : ℂ}
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, w + ((s : ℂ) * t) • v ∈ ball (r2c y₀) cd.δ_c) :
    t * chordQ cd w v t = cd.rC (w + t • v) - cd.rC w := by
  let γ : ℂ → CV d := fun ζ => w + (ζ * t) • v
  let U : Set ℂ := {ζ : ℂ | γ ζ ∈ ball (r2c y₀) cd.δ_c}
  have hU_open : IsOpen U :=
    isOpen_ball.preimage (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
  have hγd : ∀ ζ ∈ U, ∀ i : Fin d, HasDerivAt (fun z => γ z i) ((t • v) i) ζ := fun ζ _ i => by
    have h1 : HasDerivAt (fun z : ℂ => z * (t * v i)) (t * v i) ζ := by
      simpa using (hasDerivAt_id' ζ).mul_const (t * v i)
    have h2 : (fun z : ℂ => γ z i) = fun z => w i + z * (t * v i) := by
      funext z; simp [γ,mul_assoc]
    rw [h2]; exact h1.const_add (w i)
  have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => cd.rC (w + ((x : ℂ) * t) • v))
        (t * cdot v (cd.gC (w + ((s : ℂ) * t) • v))) s := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    have hdC := cd.rC_deriv hU_open (fun ζ hζ => ⟨y₀,hy₀,hζ⟩) hγd (s : ℂ) (hseg s hs)
    have hR : HasDerivAt (fun x : ℝ => cd.rC (γ (x : ℂ))) (cdot (cd.gC (γ (s : ℂ))) (t • v)) s :=
      hdC.comp_ofReal
    rwa [cdot_smul_right,cdot_comm] at hR
  have hcont_g : ContinuousOn (fun s : ℝ => cdot v (cd.gC (w + ((s : ℂ) * t) • v))) (Icc 0 1) := by
    have hlip : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
        ‖cdot v (cd.gC (w + ((s₁ : ℂ) * t) • v)) - cdot v (cd.gC (w + ((s₂ : ℂ) * t) • v))‖ ≤
          ((d : ℝ) * ‖v‖ * cd.M_c * (‖t‖ * ‖v‖)) * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ => by
      rw [← cdot_sub_right]
      have hg := cd.gC_lip y₀ hy₀ _ (hseg s₁ hs₁) _ (hseg s₂ hs₂)
      have hdiff : (w + ((s₁ : ℂ) * t) • v) - (w + ((s₂ : ℂ) * t) • v) = (((s₁ - s₂ : ℝ) : ℂ) * t) • v := by
        funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; push_cast; ring
      rw [hdiff,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hg
      calc ‖cdot v (cd.gC (w + ((s₁ : ℂ) * t) • v) - cd.gC (w + ((s₂ : ℂ) * t) • v))‖
          ≤ (d : ℝ) * ‖v‖ * ‖cd.gC (w + ((s₁ : ℂ) * t) • v) - cd.gC (w + ((s₂ : ℂ) * t) • v)‖ := norm_cdot_le _ _
        _ ≤ (d : ℝ) * ‖v‖ * (cd.M_c * (|s₁ - s₂| * ‖t‖ * ‖v‖)) := mul_le_mul_of_nonneg_left hg (by positivity)
        _ = ((d : ℝ) * ‖v‖ * cd.M_c * (‖t‖ * ‖v‖)) * |s₁ - s₂| := by ring
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let L := (d : ℝ) * ‖v‖ * cd.M_c * (‖t‖ * ‖v‖) + 1
    have hL : 0 < L := by dsimp only [L]; have := cd.hM_c; positivity
    refine ⟨ε / L,div_pos hε hL,fun s' hs' hdist => ?_⟩
    rw [dist_eq_norm]
    have hd1 : |s' - s| < ε / L := by simpa [Real.dist_eq] using hdist
    calc ‖cdot v (cd.gC (w + ((s' : ℂ) * t) • v)) - cdot v (cd.gC (w + ((s : ℂ) * t) • v))‖
        ≤ ((d : ℝ) * ‖v‖ * cd.M_c * (‖t‖ * ‖v‖)) * |s' - s| := hlip s' hs' s hs
      _ ≤ L * |s' - s| := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hd1 hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hint : IntervalIntegrable (fun s : ℝ => t * cdot v (cd.gC (w + ((s : ℂ) * t) • v))) volume 0 1 :=
    (continuousOn_const.mul hcont_g).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa [chordQ] using hftc

/-- Left-endpoint Riemann sum error for a Lipschitz map `[0, 1] → ℂ`. -/
private lemma riemann_sum_err {g : ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, ‖g s₁ - g s₂‖ ≤ L * |s₁ - s₂|) (N : ℕ) :
    ‖(((N + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1), g ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) -
      ∫ s in (0 : ℝ)..1, g s‖ ≤ L / ((N + 1 : ℕ) : ℝ) := by
  let a : ℕ → ℝ := fun k => (k : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hcont : ContinuousOn g (Icc 0 1) := by
    intro s hs; rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε / (L + 1),div_pos hε (by linarith),fun s' hs' hdist => ?_⟩
    rw [dist_eq_norm]
    have hd1 : |s' - s| < ε / (L + 1) := by simpa [Real.dist_eq] using hdist
    calc ‖g s' - g s‖ ≤ L * |s' - s| := hlip s' hs' s hs
      _ ≤ (L + 1) * |s' - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hd1 (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have ha_in : ∀ k ≤ N + 1, a k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by dsimp only [a]; positivity,(div_le_one hN1).mpr (by exact_mod_cast hk)⟩
  have ha_step : ∀ k : ℕ, a (k + 1) - a k = ((N + 1 : ℕ) : ℝ)⁻¹ := fun k => by
    dsimp only [a]; push_cast; field_simp [hN1.ne']; ring
  have hint_k : ∀ k ∈ Finset.range (N + 1), IntervalIntegrable g volume (a k) (a (k + 1)) := fun k hk => by
    have hk' : k < N + 1 := Finset.mem_range.mp hk
    have hle : a k ≤ a (k + 1) := by linarith [ha_step k,inv_pos.mpr hN1]
    exact (hcont.mono (Icc_subset_Icc (ha_in k hk'.le).1 (ha_in (k + 1) hk').2)).intervalIntegrable_of_Icc hle
  have hsum_int : ∑ k ∈ Finset.range (N + 1), ∫ s in a k..a (k + 1), g s = ∫ s in (0 : ℝ)..1, g s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := g) (a := a) (n := N + 1)
      fun k hk => hint_k k (Finset.mem_range.mpr hk)
    have ha0 : a 0 = 0 := by simp [a]
    have haN : a (N + 1) = 1 := div_self hN1.ne'
    rwa [ha0,haN] at h
  have hS_int : (((N + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1), g (a k) =
      ∑ k ∈ Finset.range (N + 1), ∫ _s in a k..a (k + 1), g (a k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const,Complex.real_smul,ha_step k]
    push_cast; rfl
  change ‖(((N + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1), g (a k) - ∫ s in (0 : ℝ)..1, g s‖ ≤
    L / ((N + 1 : ℕ) : ℝ)
  rw [hS_int,← hsum_int,← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.range (N + 1), ((∫ _s in a k..a (k + 1), g (a k)) - ∫ s in a k..a (k + 1), g s)‖
      ≤ ∑ k ∈ Finset.range (N + 1), ‖(∫ _s in a k..a (k + 1), g (a k)) - ∫ s in a k..a (k + 1), g s‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (N + 1), L / (((N + 1 : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum fun k hk => by
        have hk' : k < N + 1 := Finset.mem_range.mp hk
        rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_k k hk)]
        have hbd : ∀ s ∈ uIoc (a k) (a (k + 1)), ‖g (a k) - g s‖ ≤ L / ((N + 1 : ℕ) : ℝ) := fun s hs => by
          have hle : a k ≤ a (k + 1) := by linarith [ha_step k,inv_pos.mpr hN1]
          rw [uIoc_of_le hle] at hs
          have hs_in : s ∈ Icc (0 : ℝ) 1 := ⟨(ha_in k hk'.le).1.trans hs.1.le,hs.2.trans (ha_in (k + 1) hk').2⟩
          have habs : |a k - s| ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by
            rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hs.1)]
            linarith [hs.2,ha_step k]
          exact (hlip (a k) (ha_in k hk'.le) s hs_in).trans (by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left habs hL)
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        have hsub : |a (k + 1) - a k| = ((N + 1 : ℕ) : ℝ)⁻¹ := by
          rw [ha_step k,abs_of_pos (inv_pos.mpr hN1)]
        rw [hsub] at hni
        exact hni.trans_eq (by rw [sq]; ring)
    _ = L / ((N + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        field_simp [hN1.ne']

private lemma chordQ_term_hol {d : ℕ} {Ω : Set (V d)} (cd : ComplexBoundaryData d Ω)
    {y₀ : V d} (hy₀ : y₀ ∈ frontier Ω) {U : Set ℂ} (hU : IsOpen U)
    {y v : ℂ → CV d} {τ : ℂ → ℂ}
    (hy_hol : DifferentiableOn ℂ y U) (hv_hol : DifferentiableOn ℂ v U) (hτ_hol : DifferentiableOn ℂ τ U)
    (c : ℂ) (hin : ∀ z ∈ U, y z + (c * τ z) • v z ∈ ball (r2c y₀) cd.δ_c) :
    DifferentiableOn ℂ (fun z => cdot (v z) (cd.gC (y z + (c * τ z) • v z))) U := by
  have hγ_hol : DifferentiableOn ℂ (fun z => y z + (c * τ z) • v z) U :=
    hy_hol.add (differentiableOn_cv_smul ((differentiableOn_const c).mul hτ_hol) hv_hol)
  have hg_hol : DifferentiableOn ℂ (fun z => cd.gC (y z + (c * τ z) • v z)) U :=
    cd_gC_hol cd hU (fun z hz => ⟨y₀,hy₀,hin z hz⟩) hγ_hol
  exact differentiableOn_cdot hv_hol hg_hol

/-- Uniform Riemann-sum approximation showing `z ↦ chordQ cd (y z) (v z) (τ z)` is holomorphic. -/
private lemma differentiableOn_chordQ {d : ℕ} {Ω : Set (V d)} (cd : ComplexBoundaryData d Ω)
    {y₀ : V d} (hy₀ : y₀ ∈ frontier Ω) {U : Set ℂ} (hU : IsOpen U)
    {y v : ℂ → CV d} {τ : ℂ → ℂ}
    (hy_hol : DifferentiableOn ℂ y U) (hv_hol : DifferentiableOn ℂ v U) (hτ_hol : DifferentiableOn ℂ τ U)
    (hseg : ∀ z ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, y z + ((s : ℂ) * τ z) • v z ∈ ball (r2c y₀) cd.δ_c)
    (hv_bd : ∀ z ∈ U, ‖v z‖ ≤ 2) (hτ_bd : ∀ z ∈ U, ‖τ z‖ ≤ 1) :
    DifferentiableOn ℂ (fun z => chordQ cd (y z) (v z) (τ z)) U := by
  let S : ℕ → ℂ → ℂ := fun N z =>
    (((N + 1 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
      cdot (v z) (cd.gC (y z + ((((k : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * τ z) • v z))
  have hS_hol : ∀ N : ℕ, DifferentiableOn ℂ (S N) U := fun N => by
    have hsum : DifferentiableOn ℂ (fun z => ∑ k ∈ Finset.range (N + 1),
        cdot (v z) (cd.gC (y z + ((((k : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) * τ z) • v z))) U :=
      DifferentiableOn.fun_sum fun k hk => by
        have hk_in : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast (Finset.mem_range.mp hk).le)⟩
        exact chordQ_term_hol cd hy₀ hU hy_hol hv_hol hτ_hol
          ((((k : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ))
          (fun z hz => hseg z hz ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) hk_in)
    exact (differentiableOn_const (((N + 1 : ℕ) : ℂ)⁻¹)).mul hsum
  let L_s : ℝ := 4 * (d : ℝ) * cd.M_c
  have hLs_nn : 0 ≤ L_s := by dsimp only [L_s]; have := cd.hM_c; positivity
  have hlip_s : ∀ z ∈ U, ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      ‖cdot (v z) (cd.gC (y z + ((s₁ : ℂ) * τ z) • v z)) -
        cdot (v z) (cd.gC (y z + ((s₂ : ℂ) * τ z) • v z))‖ ≤ L_s * |s₁ - s₂| := by
    intro z hz s₁ hs₁ s₂ hs₂
    rw [← cdot_sub_right]
    have hg := cd.gC_lip y₀ hy₀ _ (hseg z hz s₁ hs₁) _ (hseg z hz s₂ hs₂)
    have hdiff : (y z + ((s₁ : ℂ) * τ z) • v z) - (y z + ((s₂ : ℂ) * τ z) • v z) =
        (((s₁ - s₂ : ℝ) : ℂ) * τ z) • v z := by
      funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; push_cast; ring
    rw [hdiff,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hg
    have hvz := hv_bd z hz
    have hτz := hτ_bd z hz
    calc ‖cdot (v z) (cd.gC (y z + ((s₁ : ℂ) * τ z) • v z) - cd.gC (y z + ((s₂ : ℂ) * τ z) • v z))‖
        ≤ (d : ℝ) * ‖v z‖ * ‖cd.gC (y z + ((s₁ : ℂ) * τ z) • v z) -
            cd.gC (y z + ((s₂ : ℂ) * τ z) • v z)‖ := norm_cdot_le _ _
      _ ≤ (d : ℝ) * 2 * (cd.M_c * (|s₁ - s₂| * 1 * 2)) := by
          have h1 : ‖cd.gC (y z + ((s₁ : ℂ) * τ z) • v z) - cd.gC (y z + ((s₂ : ℂ) * τ z) • v z)‖ ≤
              cd.M_c * (|s₁ - s₂| * 1 * 2) := hg.trans (by
            have hM0 : 0 ≤ cd.M_c := by linarith [cd.hM_c]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hτz (abs_nonneg _)) hvz (norm_nonneg _) (by positivity)) hM0)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hvz (Nat.cast_nonneg d)) h1 (norm_nonneg _) (by positivity)
      _ = L_s * |s₁ - s₂| := by dsimp only [L_s]; ring
  have hunif : TendstoUniformlyOn S (fun z => chordQ cd (y z) (v z) (τ z)) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀,hN₀⟩ := exists_nat_gt (L_s / ε)
    filter_upwards [eventually_ge_atTop N₀] with N hN z hz
    rw [dist_comm,dist_eq_norm]
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hgt : L_s / ε < ((N + 1 : ℕ) : ℝ) := hN₀.trans_le (by exact_mod_cast (show N₀ ≤ N + 1 by omega))
    calc ‖S N z - chordQ cd (y z) (v z) (τ z)‖
        ≤ L_s / ((N + 1 : ℕ) : ℝ) := riemann_sum_err hLs_nn (hlip_s z hz) N
      _ < ε := (div_lt_iff₀ hpos).mpr (by have := (div_lt_iff₀ hε).mp hgt; linarith)
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hS_hol) hU

/-- First-order difference estimate for `chordQ` with linear slope `(1 / 2) * hessQ cd (r2c y₀) (r2c u₀)`. -/
private lemma chordQ_diff_approx {d : ℕ} {Ω : Set (V d)} (cd : ComplexBoundaryData d Ω)
    {y₀ u₀ : V d} (hy₀ : y₀ ∈ frontier Ω) (hu₀ : ‖u₀‖ = 1)
    {w v : CV d} {t₁ t₂ : ℂ} {ε_p ε_v : ℝ} (hε_p : 0 ≤ ε_p) (hε_v : 0 ≤ ε_v)
    (hv_bd : ‖v‖ ≤ 2) (hv_close : ‖v - r2c u₀‖ ≤ ε_v)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
      let p := w + ((s : ℂ) * (t₂ + (θ : ℂ) * (t₁ - t₂))) • v
      p ∈ ball (r2c y₀) cd.δ_c ∧ ‖p - r2c y₀‖ ≤ ε_p) :
    ‖chordQ cd w v t₁ - chordQ cd w v t₂ - (1 / 2 : ℂ) * hessQ cd (r2c y₀) (r2c u₀) * (t₁ - t₂)‖ ≤
      ((d : ℝ) ^ 2 * cd.M_c * (4 * ε_p + 3 * ε_v)) * ‖t₁ - t₂‖ := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hM : 1 ≤ cd.M_c := cd.hM_c
  have hu0 : ‖r2c u₀‖ ≤ 1 := (norm_r2c_le u₀).trans hu₀.le
  have hH_err : ∀ p ∈ ball (r2c y₀) cd.δ_c, ‖p - r2c y₀‖ ≤ ε_p →
      ‖hessQ cd p v - hessQ cd (r2c y₀) (r2c u₀)‖ ≤
        (d : ℝ) ^ 2 * cd.M_c * (4 * ε_p + 3 * ε_v) := by
    intro p hp hp_le
    unfold hessQ
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin d, ((∑ j : Fin d, cd.hC p i j * v i * v j) -
            ∑ j : Fin d, cd.hC (r2c y₀) i j * r2c u₀ i * r2c u₀ j)‖
        ≤ ∑ i : Fin d, ∑ j : Fin d, ‖cd.hC p i j * v i * v j - cd.hC (r2c y₀) i j * r2c u₀ i * r2c u₀ j‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, cd.M_c * (4 * ε_p + 3 * ε_v) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have hdecomp : cd.hC p i j * v i * v j - cd.hC (r2c y₀) i j * r2c u₀ i * r2c u₀ j =
                (cd.hC p i j - cd.hC (r2c y₀) i j) * v i * v j +
                cd.hC (r2c y₀) i j * (v i - r2c u₀ i) * v j +
                cd.hC (r2c y₀) i j * r2c u₀ i * (v j - r2c u₀ j) := by ring
            rw [hdecomp]
            have hlip := cd.hC_lip y₀ hy₀ p hp (r2c y₀) (mem_ball_self cd.hδ_c) i j
            have hhb := cd.hC_bd y₀ hy₀ (r2c y₀) (mem_ball_self cd.hδ_c) i j
            have hvi : ‖v i‖ ≤ 2 := (norm_le_pi_norm v i).trans hv_bd
            have hvj : ‖v j‖ ≤ 2 := (norm_le_pi_norm v j).trans hv_bd
            have hu0i : ‖r2c u₀ i‖ ≤ 1 := (norm_le_pi_norm (r2c u₀) i).trans hu0
            have hdi : ‖v i - r2c u₀ i‖ ≤ ε_v := (norm_le_pi_norm (v - r2c u₀) i).trans hv_close
            have hdj : ‖v j - r2c u₀ j‖ ≤ ε_v := (norm_le_pi_norm (v - r2c u₀) j).trans hv_close
            have ha : ‖(cd.hC p i j - cd.hC (r2c y₀) i j) * v i * v j‖ ≤ 4 * cd.M_c * ε_p := by
              rw [norm_mul,norm_mul]
              calc ‖cd.hC p i j - cd.hC (r2c y₀) i j‖ * ‖v i‖ * ‖v j‖
                  ≤ (cd.M_c * ε_p) * 2 * 2 := by
                    gcongr; exact hlip.trans (mul_le_mul_of_nonneg_left hp_le (by linarith))
                _ = 4 * cd.M_c * ε_p := by ring
            have hb : ‖cd.hC (r2c y₀) i j * (v i - r2c u₀ i) * v j‖ ≤ 2 * cd.M_c * ε_v := by
              rw [norm_mul,norm_mul]
              calc ‖cd.hC (r2c y₀) i j‖ * ‖v i - r2c u₀ i‖ * ‖v j‖
                  ≤ cd.M_c * ε_v * 2 := by gcongr
                _ = 2 * cd.M_c * ε_v := by ring
            have hc : ‖cd.hC (r2c y₀) i j * r2c u₀ i * (v j - r2c u₀ j)‖ ≤ cd.M_c * ε_v := by
              rw [norm_mul,norm_mul]
              calc ‖cd.hC (r2c y₀) i j‖ * ‖r2c u₀ i‖ * ‖v j - r2c u₀ j‖
                  ≤ cd.M_c * 1 * ε_v := by gcongr
                _ = cd.M_c * ε_v := by ring
            have htri : ‖(cd.hC p i j - cd.hC (r2c y₀) i j) * v i * v j +
                cd.hC (r2c y₀) i j * (v i - r2c u₀ i) * v j +
                cd.hC (r2c y₀) i j * r2c u₀ i * (v j - r2c u₀ j)‖ ≤
              ‖(cd.hC p i j - cd.hC (r2c y₀) i j) * v i * v j‖ +
              ‖cd.hC (r2c y₀) i j * (v i - r2c u₀ i) * v j‖ +
              ‖cd.hC (r2c y₀) i j * r2c u₀ i * (v j - r2c u₀ j)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            linarith only [htri,ha,hb,hc]
      _ = (d : ℝ) ^ 2 * cd.M_c * (4 * ε_p + 3 * ε_v) := by
          simp [Finset.sum_const,nsmul_eq_mul,sq]; ring
  let H₀ : ℂ := hessQ cd (r2c y₀) (r2c u₀)
  let B : ℝ := (d : ℝ) ^ 2 * cd.M_c * (4 * ε_p + 3 * ε_v)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  -- Pointwise bound for each `s ∈ [0, 1]` via real MVT in `θ ∈ [0, 1]`
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖cdot v (cd.gC (w + ((s : ℂ) * t₁) • v)) - cdot v (cd.gC (w + ((s : ℂ) * t₂) • v)) -
        (s : ℂ) * H₀ * (t₁ - t₂)‖ ≤ B * ‖t₁ - t₂‖ := by
    intro s hs
    let γ : ℂ → CV d := fun ζ => w + ((s : ℂ) * (t₂ + ζ * (t₁ - t₂))) • v
    let U : Set ℂ := {ζ : ℂ | γ ζ ∈ ball (r2c y₀) cd.δ_c}
    have hU_open : IsOpen U :=
      isOpen_ball.preimage (continuous_const.add
        ((continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))).smul continuous_const))
    let dir : CV d := ((s : ℂ) * (t₁ - t₂)) • v
    have hγd : ∀ ζ ∈ U, ∀ i : Fin d, HasDerivAt (fun z => γ z i) (dir i) ζ := fun ζ _ i => by
      have h1 : HasDerivAt (fun z : ℂ => z * (((s : ℂ) * (t₁ - t₂)) * v i)) (((s : ℂ) * (t₁ - t₂)) * v i) ζ := by
        simpa using (hasDerivAt_id' ζ).mul_const (((s : ℂ) * (t₁ - t₂)) * v i)
      have h2 : (fun z : ℂ => γ z i) = fun z => (w i + ((s : ℂ) * t₂) * v i) + z * (((s : ℂ) * (t₁ - t₂)) * v i) := by
        funext z; simp only [γ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
      rw [h2]; exact h1.const_add _
    let ψ : ℝ → ℂ := fun θ => cdot v (cd.gC (γ (θ : ℂ))) - (θ : ℂ) * (s : ℂ) * H₀ * (t₁ - t₂)
    have hψ_deriv : ∀ θ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt ψ ((s : ℂ) * (t₁ - t₂) * (hessQ cd (γ (θ : ℂ)) v - H₀)) (Icc 0 1) θ := by
      intro θ hθ
      have hsum : HasDerivAt (fun z : ℂ => cdot v (cd.gC (γ z)))
          (∑ i : Fin d, v i * ∑ j : Fin d, cd.hC (γ (θ : ℂ)) i j * dir j) (θ : ℂ) := by
        unfold cdot
        exact HasDerivAt.fun_sum fun i _ =>
          (cd.gC_deriv hU_open (fun ζ hζ => ⟨y₀,hy₀,hζ⟩) hγd (θ : ℂ) (hseg s hs θ hθ).1 i).const_mul (v i)
      have hsum_eq : (∑ i : Fin d, v i * ∑ j : Fin d, cd.hC (γ (θ : ℂ)) i j * dir j) =
          (s : ℂ) * (t₁ - t₂) * hessQ cd (γ (θ : ℂ)) v := by
        unfold hessQ dir
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply,smul_eq_mul]; ring
      rw [hsum_eq] at hsum
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * (s : ℂ) * H₀ * (t₁ - t₂))
          ((s : ℂ) * H₀ * (t₁ - t₂)) θ := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const ((s : ℂ) * H₀ * (t₁ - t₂))
        convert h1 using 1
        · funext x; simp only [Complex.ofRealCLM_apply]; ring
        · simp
      have hsub := hsum.comp_ofReal.sub hlin
      convert hsub.hasDerivWithinAt using 1
      ring
    have hψ_bd : ∀ θ ∈ Icc (0 : ℝ) 1,
        ‖(s : ℂ) * (t₁ - t₂) * (hessQ cd (γ (θ : ℂ)) v - H₀)‖ ≤ B * ‖t₁ - t₂‖ := fun θ hθ => by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
      have hH := hH_err (γ (θ : ℂ)) (hseg s hs θ hθ).1 (hseg s hs θ hθ).2
      calc s * ‖t₁ - t₂‖ * ‖hessQ cd (γ (θ : ℂ)) v - H₀‖
          ≤ 1 * ‖t₁ - t₂‖ * B := by gcongr; exact hs.2
        _ = B * ‖t₁ - t₂‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_deriv hψ_bd (convex_Icc 0 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hval : ψ 1 - ψ 0 =
        cdot v (cd.gC (w + ((s : ℂ) * t₁) • v)) - cdot v (cd.gC (w + ((s : ℂ) * t₂) • v)) -
          (s : ℂ) * H₀ * (t₁ - t₂) := by
      dsimp only [ψ,γ]
      have h1 : t₂ + (1 : ℂ) * (t₁ - t₂) = t₁ := by ring
      have h0 : t₂ + (0 : ℂ) * (t₁ - t₂) = t₂ := by ring
      rw [Complex.ofReal_one,Complex.ofReal_zero,h1,h0]
      ring
    rw [hval] at hmvt
    simpa using hmvt
  -- Integrate the pointwise bound over `s ∈ [0, 1]`
  have hcont_t : ∀ t' : ℂ, (∀ s ∈ Icc (0 : ℝ) 1, w + ((s : ℂ) * t') • v ∈ ball (r2c y₀) cd.δ_c) →
      IntervalIntegrable (fun s : ℝ => cdot v (cd.gC (w + ((s : ℂ) * t') • v))) volume 0 1 := by
    intro t' ht'
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun s hs => ?_
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    let L := (d : ℝ) * ‖v‖ * cd.M_c * (‖t'‖ * ‖v‖) + 1
    have hL : 0 < L := by dsimp only [L]; positivity
    refine ⟨ε / L,div_pos hε hL,fun s' hs' hdist => ?_⟩
    rw [dist_eq_norm,← cdot_sub_right]
    have hg := cd.gC_lip y₀ hy₀ _ (ht' s' hs') _ (ht' s hs)
    have hdiff : (w + ((s' : ℂ) * t') • v) - (w + ((s : ℂ) * t') • v) = (((s' - s : ℝ) : ℂ) * t') • v := by
      funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; push_cast; ring
    rw [hdiff,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hg
    have hd1 : |s' - s| < ε / L := by simpa [Real.dist_eq] using hdist
    calc ‖cdot v (cd.gC (w + ((s' : ℂ) * t') • v) - cd.gC (w + ((s : ℂ) * t') • v))‖
        ≤ (d : ℝ) * ‖v‖ * (cd.M_c * (|s' - s| * ‖t'‖ * ‖v‖)) :=
          (norm_cdot_le _ _).trans (mul_le_mul_of_nonneg_left hg (by positivity))
      _ = ((d : ℝ) * ‖v‖ * cd.M_c * (‖t'‖ * ‖v‖)) * |s' - s| := by ring
      _ ≤ L * |s' - s| := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hd1 hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hint1 : IntervalIntegrable (fun s : ℝ => cdot v (cd.gC (w + ((s : ℂ) * t₁) • v))) volume 0 1 :=
    hcont_t t₁ fun s hs => by
      have h := (hseg s hs 1 (right_mem_Icc.mpr zero_le_one)).1
      simpa [add_sub_cancel] using h
  have hint2 : IntervalIntegrable (fun s : ℝ => cdot v (cd.gC (w + ((s : ℂ) * t₂) • v))) volume 0 1 :=
    hcont_t t₂ fun s hs => by
      have h := (hseg s hs 0 (left_mem_Icc.mpr zero_le_one)).1
      simpa using h
  have hint_lin : IntervalIntegrable (fun s : ℝ => (s : ℂ) * H₀ * (t₁ - t₂)) volume 0 1 :=
    ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const).intervalIntegrable 0 1
  have hint_s : ∫ s in (0 : ℝ)..1, (s : ℂ) * H₀ * (t₁ - t₂) = (1 / 2 : ℂ) * H₀ * (t₁ - t₂) := by
    have heq : (fun s : ℝ => (s : ℂ) * H₀ * (t₁ - t₂)) = fun s : ℝ => (s : ℂ) * (H₀ * (t₁ - t₂)) :=
      funext fun s => by ring
    rw [heq,intervalIntegral.integral_mul_const]
    have hs1 : ∫ s in (0 : ℝ)..1, (s : ℂ) = (1 / 2 : ℂ) := by
      have := intervalIntegral.integral_ofReal (μ := volume) (a := (0 : ℝ)) (b := 1) (f := fun s : ℝ => s)
      rw [this]; norm_num
    rw [hs1]; ring
  have hcomb : chordQ cd w v t₁ - chordQ cd w v t₂ - (1 / 2 : ℂ) * H₀ * (t₁ - t₂) =
      ∫ s in (0 : ℝ)..1, (cdot v (cd.gC (w + ((s : ℂ) * t₁) • v)) -
        cdot v (cd.gC (w + ((s : ℂ) * t₂) • v)) - (s : ℂ) * H₀ * (t₁ - t₂)) := by
    unfold chordQ
    rw [← hint_s,← intervalIntegral.integral_sub hint1 hint2,
      ← intervalIntegral.integral_sub (hint1.sub hint2) hint_lin]
  rw [hcomb]
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := B * ‖t₁ - t₂‖) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      exact hpt s ⟨hs.1.le,hs.2⟩
  simpa using hni

/-- Positive-curvature one-step holomorphic billiard extension with UNIFORM `L`-independent radius
and Lipschitz factor (even arbitrarily close to grazing!). -/
theorem one_step_complex_pos_curv {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (hpc : positiveCurvature Ω) (cd : ComplexBoundaryData d Ω) :
    ∃ (r_pc K_pc : ℝ), 0 < r_pc ∧ r_pc ≤ 1 ∧ 1 ≤ K_pc ∧
      ∀ {w₀ : V d × V d}, Inward Ω w₀ →
        let w₁ := billiardNext Ω w₀
        ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
          DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
          (∀ z ∈ U, cd.rC (y z) = 0) →
          (∀ z ∈ U, ‖y z - r2c w₀.1‖ < r_pc) →
          (∀ z ∈ U, ‖v z - r2c w₀.2‖ < r_pc) →
          ∃ y' v' : ℂ → CV d,
            DifferentiableOn ℂ y' U ∧ DifferentiableOn ℂ v' U ∧
            (∀ z ∈ U, cd.rC (y' z) = 0) ∧
            (∀ z ∈ U, ‖y' z - r2c w₁.1‖ ≤ K_pc * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ ∧
              ‖v' z - r2c w₁.2‖ ≤ K_pc * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖) ∧
            (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
              y z = r2c w.1 → v z = r2c w.2 →
              y' z = r2c (billiardNext Ω w).1 ∧ v' z = r2c (billiardNext Ω w).2) := by
  obtain ⟨κ_min,hκ_pos,hκ_lb⟩ := pos_curv_uniform_lower hΩ hpc
  obtain ⟨k₀,c₁,C₁,c₂,C₂,hk₀,hc₁,hC₁,hc₂,hC₂,hcomp⟩ := chord_comparable_bounds hΩ hconv hana
  obtain ⟨c_gen,C_gen,hc_gen,hC_gen,hgen⟩ := one_step_complex_general hΩ hconv hana cd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by have := hΩ.1; omega)
  have hsqd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by have := hΩ.1; omega))
  let M := cd.M_c
  let δ := cd.δ_c
  have hM : 1 ≤ M := cd.hM_c
  have hδ : 0 < δ := cd.hδ_c
  -- Choose small fixed radius `ρ_t` for the quotient contraction on short chords, then `δ_curv ≤ ρ_t / 2`
  let ρ_t : ℝ := min (1 / 4) (min (δ / (16 * Real.sqrt d)) (κ_min / (256 * (d : ℝ) ^ 2 * M)))
  have hρ_t : 0 < ρ_t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let δ_curv : ℝ := min (ρ_t / 2) (min (c₁ / 2) (c₁ * κ_min / (16 * (d : ℝ) ^ 2 * M)))
  have hδ_curv : 0 < δ_curv := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨c_big,hc_big,hbig⟩ := large_chord_incidence_lower hΩ hconv hana hδ_curv
  let K_T : ℝ := 40 * (d : ℝ) * M / κ_min
  have hKT_pos : 0 < K_T := by dsimp only [K_T]; positivity
  let r_small : ℝ := min (1 / 4) (min (ρ_t / (4 * K_T)) (min (δ / (16 * Real.sqrt d))
    (κ_min / (256 * (d : ℝ) ^ 2 * M))))
  have hr_small : 0 < r_small := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let r_pc : ℝ := min 1 (min r_small (c_gen * c_big ^ 2))
  have hr_pc : 0 < r_pc := lt_min one_pos (lt_min hr_small (by positivity))
  have hr_pc_le1 : r_pc ≤ 1 := min_le_left _ _
  let K_y_sm : ℝ := 1 + ρ_t + 2 * K_T
  let K_sm : ℝ := (1 + 2 * (d : ℝ) * M ^ 2) + (8 * (d : ℝ) * M ^ 2 + 1) * K_y_sm
  let K_pc : ℝ := max 1 (max K_sm (C_gen / c_big))
  have hK_pc : 1 ≤ K_pc := le_max_left _ _
  refine ⟨r_pc,K_pc,hr_pc,hr_pc_le1,hK_pc,?_⟩
  intro w₀ hw₀ w₁ U y v hU hy_hol hv_hol hy_r0 hy_bd hv_bd
  have hw₁_inw : Inward Ω w₁ := (inward_billiardNext hΩ hconv hw₀).1
  have hα'₀_eq : inc Ω w₁ = ⟪w₀.2, normal Ω w₁.1⟫ := (inward_billiardNext hΩ hconv hw₀).2
  let ℓ₀ : ℝ := chordLen Ω w₀.1 w₀.2
  have hsp₀ := chordLen_spec hΩ hconv hw₀.1 hw₀.2.1 hw₀.2.2
  have hℓ₀_pos : 0 < ℓ₀ := hsp₀.1
  by_cases hℓ_big : δ_curv ≤ ℓ₀
  · -- Large chord case: `α'₀ ≥ c_big`, directly delegate to `one_step_complex_general`
    have hα'b : c_big ≤ inc Ω w₁ := by
      rw [hα'₀_eq]; exact (hbig w₀.1 w₀.2 hw₀.1 hw₀.2.1 hw₀.2.2 hℓ_big).2
    have hr_le : r_pc ≤ c_gen * (inc Ω w₁) ^ 2 := by
      have h1 : r_pc ≤ c_gen * c_big ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hα'b) hc_gen.le)
    obtain ⟨y',v',hy'_hol,hv'_hol,hr0,hdev,hreal⟩ :=
      hgen hw₀ hU hy_hol hv_hol (fun z hz => (hy_bd z hz).trans_le hr_le)
        (fun z hz => (hv_bd z hz).trans_le hr_le)
    refine ⟨y',v',hy'_hol,hv'_hol,hr0,fun z hz => ?_,hreal⟩
    have hK_ge : C_gen / inc Ω w₁ ≤ K_pc :=
      (div_le_div_of_nonneg_left (by linarith) hc_big hα'b).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hm_nn : 0 ≤ max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    exact ⟨(hdev z hz).1.trans (mul_le_mul_of_nonneg_right hK_ge hm_nn),
      (hdev z hz).2.trans (mul_le_mul_of_nonneg_right hK_ge hm_nn)⟩
  · -- Small chord case (`0 < ℓ₀ < δ_curv ≤ ρ_t / 2`): quotient contraction `chordQ`
    have hℓ_lt : ℓ₀ < δ_curv := not_le.mp hℓ_big
    have hα₀_pos : 0 < inc Ω w₀ := inc_pos_of_inward hw₀
    have hα₀_le : inc Ω w₀ ≤ δ_curv / c₁ := by
      have h1 : c₁ * inc Ω w₀ ≤ ℓ₀ := (hcomp w₀.1 w₀.2 hw₀.1 hw₀.2.1 hw₀.2.2).1
      exact (le_div_iff₀ hc₁).mpr (by linarith only [h1,hℓ_lt])
    have hα₀_half : inc Ω w₀ ≤ 1 / 2 := by
      have h1 : δ_curv ≤ c₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact hα₀_le.trans ((div_le_iff₀ hc₁).mpr (by linarith only [h1]))
    -- Compare `hessQ cd (r2c w₀.1) (r2c w₀.2)` with `-shape Ω w₀.1 v_tang ≤ -κ_min`
    let α₀ : ℝ := inc Ω w₀
    let u_tang : V d := w₀.2 + α₀ • normal Ω w₀.1
    have hu_tang_orth : ⟪u_tang, normal Ω w₀.1⟫ = 0 := by
      dsimp only [u_tang,α₀,inc]
      rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,normal_norm hΩ hw₀.1,one_pow,mul_one]; ring
    have hu_tang_sq : ‖u_tang‖ ^ 2 = 1 - α₀ ^ 2 := by
      dsimp only [u_tang]
      rw [norm_add_sq_real,hw₀.2.1,one_pow,norm_smul,Real.norm_eq_abs,abs_of_pos hα₀_pos,
        normal_norm hΩ hw₀.1,mul_one,real_inner_smul_right]
      have : ⟪w₀.2, normal Ω w₀.1⟫ = -α₀ := by dsimp only [α₀,inc]; ring
      rw [this]; ring
    have hu_tang_ge : 1 / 2 ≤ ‖u_tang‖ := by nlinarith [norm_nonneg u_tang,hα₀_half]
    have hu_tang_le : ‖u_tang‖ ≤ 1 := by nlinarith [norm_nonneg u_tang]
    let v_t : V d := ‖u_tang‖⁻¹ • u_tang
    have hvt1 : ‖v_t‖ = 1 := by
      dsimp only [v_t]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith)]
    have hvt_orth : ⟪v_t, normal Ω w₀.1⟫ = 0 := by
      dsimp only [v_t]; rw [real_inner_smul_left,hu_tang_orth,mul_zero]
    have huv_dist : ‖w₀.2 - v_t‖ ≤ 2 * α₀ := by
      have h1 : 1 - ‖u_tang‖ ≤ α₀ := by nlinarith [hu_tang_sq,hu_tang_ge,hα₀_pos,hα₀_half]
      have h2 : w₀.2 - v_t = -α₀ • normal Ω w₀.1 + (1 - ‖u_tang‖⁻¹) • u_tang := by
        dsimp only [v_t,u_tang]; module
      rw [h2]
      have ha : ‖-α₀ • normal Ω w₀.1‖ = α₀ := by
        rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hα₀_pos,normal_norm hΩ hw₀.1,mul_one]
      have hb : ‖(1 - ‖u_tang‖⁻¹) • u_tang‖ = 1 - ‖u_tang‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        have hneg : 1 - ‖u_tang‖⁻¹ ≤ 0 := by
          have : 1 ≤ ‖u_tang‖⁻¹ := one_le_inv₀ (by linarith) |>.mpr hu_tang_le
          linarith
        rw [abs_of_nonpos hneg]
        have hne : ‖u_tang‖ ≠ 0 := by linarith
        field_simp [hne]; ring
      exact (norm_add_le _ _).trans (by linarith only [ha,hb,h1])
    let σ₀ : ℝ := shape Ω w₀.1 w₀.2
    have hH_u0 : hessQ cd (r2c w₀.1) (r2c w₀.2) = (-σ₀ : ℂ) := hessQ_r2c_eq_neg_shape hΩ cd hw₀.1 w₀.2
    have hσ_lb : κ_min / 2 ≤ σ₀ := by
      have hvt_sh : κ_min ≤ shape Ω w₀.1 v_t := hκ_lb w₀.1 hw₀.1 v_t hvt1 hvt_orth
      have hdiff_H : ‖hessQ cd (r2c w₀.1) (r2c w₀.2) - hessQ cd (r2c w₀.1) (r2c v_t)‖ ≤
          2 * (d : ℝ) ^ 2 * M * ‖w₀.2 - v_t‖ := by
        unfold hessQ
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ i : Fin d, ((∑ j : Fin d, cd.hC (r2c w₀.1) i j * r2c w₀.2 i * r2c w₀.2 j) -
                ∑ j : Fin d, cd.hC (r2c w₀.1) i j * r2c v_t i * r2c v_t j)‖
            ≤ ∑ i : Fin d, ∑ j : Fin d, ‖cd.hC (r2c w₀.1) i j * (r2c w₀.2 i * r2c w₀.2 j - r2c v_t i * r2c v_t j)‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              rw [← Finset.sum_sub_distrib]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq (by congr 1; ring))
          _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, M * (2 * ‖w₀.2 - v_t‖) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                rw [norm_mul]
                have hhb := cd.hC_bd w₀.1 hw₀.1 (r2c w₀.1) (mem_ball_self hδ) i j
                have hsp : r2c w₀.2 i * r2c w₀.2 j - r2c v_t i * r2c v_t j =
                    (r2c w₀.2 i - r2c v_t i) * r2c w₀.2 j + r2c v_t i * (r2c w₀.2 j - r2c v_t j) := by ring
                rw [hsp]
                have hd1 : ‖r2c w₀.2 i - r2c v_t i‖ ≤ ‖w₀.2 - v_t‖ := by
                  have h := (norm_le_pi_norm (r2c (w₀.2 - v_t)) i).trans (norm_r2c_le _)
                  simpa [r2c_sub] using h
                have hd2 : ‖r2c w₀.2 j - r2c v_t j‖ ≤ ‖w₀.2 - v_t‖ := by
                  have h := (norm_le_pi_norm (r2c (w₀.2 - v_t)) j).trans (norm_r2c_le _)
                  simpa [r2c_sub] using h
                have hu1 : ‖r2c w₀.2 j‖ ≤ 1 := (norm_le_pi_norm (r2c w₀.2) j).trans ((norm_r2c_le _).trans hw₀.2.1.le)
                have hv1 : ‖r2c v_t i‖ ≤ 1 := (norm_le_pi_norm (r2c v_t) i).trans ((norm_r2c_le _).trans hvt1.le)
                have hbd2 : ‖(r2c w₀.2 i - r2c v_t i) * r2c w₀.2 j + r2c v_t i * (r2c w₀.2 j - r2c v_t j)‖ ≤
                    2 * ‖w₀.2 - v_t‖ := by
                  calc _ ≤ ‖r2c w₀.2 i - r2c v_t i‖ * ‖r2c w₀.2 j‖ + ‖r2c v_t i‖ * ‖r2c w₀.2 j - r2c v_t j‖ := by
                        simpa [norm_mul] using norm_add_le ((r2c w₀.2 i - r2c v_t i) * r2c w₀.2 j)
                          (r2c v_t i * (r2c w₀.2 j - r2c v_t j))
                    _ ≤ ‖w₀.2 - v_t‖ * 1 + 1 * ‖w₀.2 - v_t‖ := by gcongr
                    _ = 2 * ‖w₀.2 - v_t‖ := by ring
                exact mul_le_mul hhb hbd2 (norm_nonneg _) (by linarith)
          _ = 2 * (d : ℝ) ^ 2 * M * ‖w₀.2 - v_t‖ := by simp [Finset.sum_const,nsmul_eq_mul,sq]; ring
      rw [hH_u0,hessQ_r2c_eq_neg_shape hΩ cd hw₀.1 v_t,← Complex.ofReal_neg,← Complex.ofReal_neg,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hdiff_H
      have hα_sm : 4 * (d : ℝ) ^ 2 * M * α₀ ≤ κ_min / 2 := by
        have h1 : δ_curv ≤ c₁ * κ_min / (16 * (d : ℝ) ^ 2 * M) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h2 : α₀ ≤ κ_min / (16 * (d : ℝ) ^ 2 * M) := hα₀_le.trans (by
          rw [div_le_iff₀ hc₁]
          have heq : κ_min / (16 * (d : ℝ) ^ 2 * M) * c₁ = c₁ * κ_min / (16 * (d : ℝ) ^ 2 * M) := by ring
          linarith only [h1,heq])
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (d : ℝ) ^ 2 * M)
        have hrhs : 4 * (d : ℝ) ^ 2 * M * (κ_min / (16 * (d : ℝ) ^ 2 * M)) = κ_min / 4 := by
          field_simp [hd_pos.ne',show M ≠ 0 by linarith]; ring
        linarith only [h3,hrhs,hκ_pos]
      have habs : |-σ₀ - -shape Ω w₀.1 v_t| ≤ κ_min / 2 :=
        hdiff_H.trans ((mul_le_mul_of_nonneg_left huv_dist (by positivity)).trans (by linarith only [hα_sm]))
      linarith only [(abs_le.mp habs).2,hvt_sh]
    have hσ_pos : 0 < σ₀ := by linarith only [hσ_lb,hκ_pos]
    have hr_le_sm : r_pc ≤ r_small := (min_le_right _ _).trans (min_le_left _ _)
    have hr_le_quarter : r_pc ≤ 1 / 4 := hr_le_sm.trans (min_le_left _ _)
    have hr_le_δ : r_pc ≤ δ / (16 * Real.sqrt d) :=
      hr_le_sm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_le_κ : r_pc ≤ κ_min / (256 * (d : ℝ) ^ 2 * M) :=
      hr_le_sm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hρt_le_quarter : ρ_t ≤ 1 / 4 := min_le_left _ _
    have hρt_le_δ : ρ_t ≤ δ / (16 * Real.sqrt d) := (min_le_right _ _).trans (min_le_left _ _)
    have hρt_le_κ : ρ_t ≤ κ_min / (256 * (d : ℝ) ^ 2 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have hℓ_half_ρt : ℓ₀ ≤ ρ_t / 2 := hℓ_lt.le.trans (min_le_left _ _)
    -- Segment membership in `ball (r2c w₀.1) (δ / (2 * √d))` and distance `≤ ε_p`
    let ε_p : ℝ := r_pc + 3 * ρ_t
    have hseg_cb : ∀ z ∈ U, ∀ t ∈ closedBall (ℓ₀ : ℂ) ρ_t, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(y z + ((s : ℂ) * t) • v z) - r2c w₀.1‖ ≤ ε_p ∧
        y z + ((s : ℂ) * t) • v z ∈ ball (r2c w₀.1) (δ / (2 * Real.sqrt d)) ∧
        ‖v z‖ ≤ 2 ∧ ‖t‖ ≤ 1 := by
      intro z hz t ht s hs
      have hdt : ‖t - (ℓ₀ : ℂ)‖ ≤ ρ_t := by simpa [mem_closedBall,dist_eq_norm] using ht
      have ht_norm : ‖t‖ ≤ 3 / 2 * ρ_t := by
        have h1 : ‖t‖ ≤ ‖(ℓ₀ : ℂ)‖ + ‖t - (ℓ₀ : ℂ)‖ := by
          simpa [add_sub_cancel] using norm_add_le (ℓ₀ : ℂ) (t - (ℓ₀ : ℂ))
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hℓ₀_pos] at h1
        linarith only [h1,hdt,hℓ_half_ρt]
      have ht_le1 : ‖t‖ ≤ 1 := by linarith only [ht_norm,hρt_le_quarter]
      have hu0 : ‖r2c w₀.2‖ ≤ 1 := (norm_r2c_le w₀.2).trans hw₀.2.1.le
      have hv_norm : ‖v z‖ ≤ 2 := by
        calc ‖v z‖ = ‖r2c w₀.2 + (v z - r2c w₀.2)‖ := by abel_nf
          _ ≤ ‖r2c w₀.2‖ + ‖v z - r2c w₀.2‖ := norm_add_le _ _
          _ ≤ 1 + 1 / 4 := by linarith only [hu0,hv_bd z hz,hr_le_quarter]
          _ ≤ 2 := by norm_num
      have hdist : ‖(y z + ((s : ℂ) * t) • v z) - r2c w₀.1‖ ≤ ε_p := by
        have hsub : (y z + ((s : ℂ) * t) • v z) - r2c w₀.1 = (y z - r2c w₀.1) + ((s : ℂ) * t) • v z := by
          funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
        rw [hsub]
        have h2 : ‖((s : ℂ) * t) • v z‖ ≤ 3 * ρ_t := by
          rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
          calc s * ‖t‖ * ‖v z‖ ≤ 1 * (3 / 2 * ρ_t) * 2 := by gcongr; exact hs.2
            _ = 3 * ρ_t := by ring
        exact (norm_add_le _ _).trans (by dsimp only [ε_p]; linarith only [hy_bd z hz,h2])
      have hball : y z + ((s : ℂ) * t) • v z ∈ ball (r2c w₀.1) (δ / (2 * Real.sqrt d)) := by
        rw [mem_ball,dist_eq_norm]
        have hpos : 0 < δ / (16 * Real.sqrt d) := by positivity
        have h8 : 4 * (δ / (16 * Real.sqrt d)) < δ / (2 * Real.sqrt d) := by
          have heq : δ / (2 * Real.sqrt d) = 8 * (δ / (16 * Real.sqrt d)) := by ring
          linarith only [heq,hpos]
        exact hdist.trans_lt (by dsimp only [ε_p]; linarith only [hr_le_δ,hρt_le_δ,h8])
      exact ⟨hdist,hball,hv_norm,ht_le1⟩
    have hball_δ : ∀ w : CV d, w ∈ ball (r2c w₀.1) (δ / (2 * Real.sqrt d)) → w ∈ ball (r2c w₀.1) δ := fun w hw =>
      ball_subset_ball (div_le_self hδ.le (by linarith only [hsqd])) hw
    -- Contraction map `G z t := t + (2 / σ₀ : ℂ) * chordQ cd (y z) (v z) t`
    let G : ℂ → ℂ → ℂ := fun z t => t + ((2 / σ₀ : ℝ) : ℂ) * chordQ cd (y z) (v z) t
    have hG_hol : ∀ τ : ℂ → ℂ, DifferentiableOn ℂ τ U →
        (∀ z ∈ U, τ z ∈ closedBall (ℓ₀ : ℂ) ρ_t) → DifferentiableOn ℂ (fun z => G z (τ z)) U := by
      intro τ hτ_hol hτ_mem
      have hQ_hol := differentiableOn_chordQ cd hw₀.1 hU hy_hol hv_hol hτ_hol
        (fun z hz s hs => hball_δ _ (hseg_cb z hz (τ z) (hτ_mem z hz) s hs).2.1)
        (fun z hz => (hseg_cb z hz (τ z) (hτ_mem z hz) 0 (left_mem_Icc.mpr zero_le_one)).2.2.1)
        (fun z hz => (hseg_cb z hz (τ z) (hτ_mem z hz) 0 (left_mem_Icc.mpr zero_le_one)).2.2.2)
      exact hτ_hol.add ((differentiableOn_const _).mul hQ_hol)
    have hG_lip : ∀ z ∈ U, ∀ t₁ ∈ closedBall (ℓ₀ : ℂ) ρ_t, ∀ t₂ ∈ closedBall (ℓ₀ : ℂ) ρ_t,
        ‖G z t₁ - G z t₂‖ ≤ (1 / 2) * ‖t₁ - t₂‖ := by
      intro z hz t₁ ht₁ t₂ ht₂
      have hG_eq : G z t₁ - G z t₂ = ((2 / σ₀ : ℝ) : ℂ) *
          (chordQ cd (y z) (v z) t₁ - chordQ cd (y z) (v z) t₂ -
            (1 / 2 : ℂ) * hessQ cd (r2c w₀.1) (r2c w₀.2) * (t₁ - t₂)) := by
        dsimp only [G]; rw [hH_u0]
        have hne : (σ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
        push_cast; field_simp [hne]; ring
      rw [hG_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos two_pos hσ_pos)]
      have hconv_seg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
          let p := y z + ((s : ℂ) * (t₂ + (θ : ℂ) * (t₁ - t₂))) • v z
          p ∈ ball (r2c w₀.1) δ ∧ ‖p - r2c w₀.1‖ ≤ ε_p := by
        intro s hs θ hθ
        have htθ : t₂ + (θ : ℂ) * (t₁ - t₂) ∈ closedBall (ℓ₀ : ℂ) ρ_t := by
          have heq : t₂ + (θ : ℂ) * (t₁ - t₂) = (1 - θ) • t₂ + θ • t₁ := by
            simp only [Complex.real_smul]; push_cast; ring
          rw [heq]
          exact convex_closedBall (ℓ₀ : ℂ) ρ_t ht₂ ht₁ (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
        have h := hseg_cb z hz _ htθ s hs
        exact ⟨hball_δ _ h.2.1,h.1⟩
      have happrox := chordQ_diff_approx cd hw₀.1 hw₀.2.1 (by dsimp only [ε_p]; positivity) hr_pc.le
        (hseg_cb z hz t₁ ht₁ 0 (left_mem_Icc.mpr zero_le_one)).2.2.1 (hv_bd z hz).le hconv_seg
      have hfac : (2 / σ₀) * ((d : ℝ) ^ 2 * M * (4 * ε_p + 3 * r_pc)) ≤ 1 / 2 := by
        have h1 : 4 * ε_p + 3 * r_pc = 7 * r_pc + 12 * ρ_t := by dsimp only [ε_p]; ring
        have h2 : (d : ℝ) ^ 2 * M * (7 * r_pc + 12 * ρ_t) ≤ 19 * (κ_min / 256) := by
          have ha := mul_le_mul_of_nonneg_left hr_le_κ (by positivity : 0 ≤ (d : ℝ) ^ 2 * M)
          have hb := mul_le_mul_of_nonneg_left hρt_le_κ (by positivity : 0 ≤ (d : ℝ) ^ 2 * M)
          have heq : (d : ℝ) ^ 2 * M * (κ_min / (256 * (d : ℝ) ^ 2 * M)) = κ_min / 256 := by
            field_simp [hd_pos.ne',show M ≠ 0 by linarith]
          rw [heq] at ha hb
          nlinarith only [ha,hb]
        have h3 : 2 / σ₀ ≤ 4 / κ_min := div_le_div_of_nonneg_left (by norm_num) (by positivity) hσ_lb |>.trans_eq (by ring)
        calc (2 / σ₀) * ((d : ℝ) ^ 2 * M * (4 * ε_p + 3 * r_pc))
            ≤ (4 / κ_min) * (19 * (κ_min / 256)) := by rw [h1]; gcongr
          _ = 19 / 64 := by field_simp [hκ_pos.ne']; ring
          _ ≤ 1 / 2 := by norm_num
      calc (2 / σ₀) * ‖chordQ cd (y z) (v z) t₁ - chordQ cd (y z) (v z) t₂ -
              (1 / 2 : ℂ) * hessQ cd (r2c w₀.1) (r2c w₀.2) * (t₁ - t₂)‖
          ≤ (2 / σ₀) * (((d : ℝ) ^ 2 * M * (4 * ε_p + 3 * r_pc)) * ‖t₁ - t₂‖) :=
            mul_le_mul_of_nonneg_left happrox (by positivity)
        _ = ((2 / σ₀) * ((d : ℝ) ^ 2 * M * (4 * ε_p + 3 * r_pc))) * ‖t₁ - t₂‖ := by ring
        _ ≤ (1 / 2) * ‖t₁ - t₂‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    -- Bound `‖G z ℓ₀ - ℓ₀‖` by `(K_T / 2) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖`
    have hQ0 : chordQ cd (r2c w₀.1) (r2c w₀.2) (ℓ₀ : ℂ) = 0 := by
      have hseg0 : ∀ s ∈ Icc (0 : ℝ) 1, r2c w₀.1 + ((s : ℂ) * (ℓ₀ : ℂ)) • r2c w₀.2 ∈ ball (r2c w₀.1) δ := fun s hs => by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_mul,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hℓ₀_pos]
        have hu0 : ‖r2c w₀.2‖ ≤ 1 := (norm_r2c_le w₀.2).trans hw₀.2.1.le
        have h1 : s * ℓ₀ * ‖r2c w₀.2‖ ≤ ℓ₀ := by
          calc s * ℓ₀ * ‖r2c w₀.2‖ ≤ 1 * ℓ₀ * 1 := by gcongr; exact hs.2
            _ = ℓ₀ := by ring
        have h2 : δ / (16 * Real.sqrt d) ≤ δ := div_le_self hδ.le (by linarith only [hsqd])
        linarith only [h1,hℓ_half_ρt,hρt_le_δ,h2,hδ]
      have hmul := mul_chordQ_eq_sub cd hw₀.1 hseg0
      have hr0 : cd.rC (r2c w₀.1) = 0 := by
        rw [cd.real_rC w₀.1 ⟨w₀.1,hw₀.1,by simpa using hδ⟩,sd_boundary hw₀.1,Complex.ofReal_zero]
      have hr1 : cd.rC (r2c w₀.1 + (ℓ₀ : ℂ) • r2c w₀.2) = 0 := by
        rw [← r2c_smul,← r2c_add]
        have hfr : w₀.1 + ℓ₀ • w₀.2 ∈ frontier Ω := hsp₀.2.1
        rw [cd.real_rC (w₀.1 + ℓ₀ • w₀.2) ⟨w₀.1 + ℓ₀ • w₀.2,hfr,by simpa using hδ⟩,sd_boundary hfr,Complex.ofReal_zero]
      rw [hr1,hr0,sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hℓ₀_pos.ne')
    have hG_init_est : ∀ z ∈ U,
        ‖G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ)‖ ≤ (K_T / 2) * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ := by
      intro z hz
      set m := max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖
      have hm_nn : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
      have hsub : G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ) = ((2 / σ₀ : ℝ) : ℂ) *
          (chordQ cd (y z) (v z) (ℓ₀ : ℂ) - chordQ cd (r2c w₀.1) (r2c w₀.2) (ℓ₀ : ℂ)) := by
        dsimp only [G]; rw [hQ0,sub_zero]; ring
      rw [hsub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos two_pos hσ_pos)]
      have hseg_z : ∀ s ∈ Icc (0 : ℝ) 1, y z + ((s : ℂ) * (ℓ₀ : ℂ)) • v z ∈ ball (r2c w₀.1) δ := fun s hs =>
        hball_δ _ (hseg_cb z hz (ℓ₀ : ℂ) (mem_closedBall_self hρ_t.le) s hs).2.1
      have hseg_0 : ∀ s ∈ Icc (0 : ℝ) 1, r2c w₀.1 + ((s : ℂ) * (ℓ₀ : ℂ)) • r2c w₀.2 ∈ ball (r2c w₀.1) δ := fun s hs => by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_mul,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hℓ₀_pos]
        have hu0 : ‖r2c w₀.2‖ ≤ 1 := (norm_r2c_le w₀.2).trans hw₀.2.1.le
        have h1 : s * ℓ₀ * ‖r2c w₀.2‖ ≤ ℓ₀ := by
          calc s * ℓ₀ * ‖r2c w₀.2‖ ≤ 1 * ℓ₀ * 1 := by gcongr; exact hs.2
            _ = ℓ₀ := by ring
        have h2 : δ / (16 * Real.sqrt d) ≤ δ := div_le_self hδ.le (by linarith only [hsqd])
        linarith only [h1,hℓ_half_ρt,hρt_le_δ,h2,hδ]
      have hcont_fn : ∀ w' v' : CV d, (∀ s ∈ Icc (0 : ℝ) 1, w' + ((s : ℂ) * (ℓ₀ : ℂ)) • v' ∈ ball (r2c w₀.1) δ) →
          IntervalIntegrable (fun s : ℝ => cdot v' (cd.gC (w' + ((s : ℂ) * (ℓ₀ : ℂ)) • v'))) volume 0 1 := by
        intro w' v' hseg'
        refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun s hs => ?_
        rw [Metric.continuousWithinAt_iff]; intro ε hε
        let L := (d : ℝ) * ‖v'‖ * M * (ℓ₀ * ‖v'‖) + 1
        have hL : 0 < L := by dsimp only [L]; positivity
        refine ⟨ε / L,div_pos hε hL,fun s' hs' hdist => ?_⟩
        rw [dist_eq_norm,← cdot_sub_right]
        have hg := cd.gC_lip w₀.1 hw₀.1 _ (hseg' s' hs') _ (hseg' s hs)
        have hdiff : (w' + ((s' : ℂ) * (ℓ₀ : ℂ)) • v') - (w' + ((s : ℂ) * (ℓ₀ : ℂ)) • v') =
            (((s' - s : ℝ) : ℂ) * (ℓ₀ : ℂ)) • v' := by
          funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; push_cast; ring
        rw [hdiff,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hℓ₀_pos] at hg
        have hd1 : |s' - s| < ε / L := by simpa [Real.dist_eq] using hdist
        calc ‖cdot v' (cd.gC (w' + ((s' : ℂ) * (ℓ₀ : ℂ)) • v') - cd.gC (w' + ((s : ℂ) * (ℓ₀ : ℂ)) • v'))‖
            ≤ (d : ℝ) * ‖v'‖ * (M * (|s' - s| * ℓ₀ * ‖v'‖)) :=
              (norm_cdot_le _ _).trans (mul_le_mul_of_nonneg_left hg (by positivity))
          _ = ((d : ℝ) * ‖v'‖ * M * (ℓ₀ * ‖v'‖)) * |s' - s| := by ring
          _ ≤ L * |s' - s| := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _)
          _ < L * (ε / L) := mul_lt_mul_of_pos_left hd1 hL
          _ = ε := mul_div_cancel₀ ε hL.ne'
      have hQ_diff : ‖chordQ cd (y z) (v z) (ℓ₀ : ℂ) - chordQ cd (r2c w₀.1) (r2c w₀.2) (ℓ₀ : ℂ)‖ ≤
          5 * (d : ℝ) * M * m := by
        unfold chordQ
        rw [← intervalIntegral.integral_sub (hcont_fn _ _ hseg_z) (hcont_fn _ _ hseg_0)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 5 * (d : ℝ) * M * m) fun s hs => ?_).trans_eq (by simp)
        rw [uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le,hs.2⟩
        set pz := y z + ((s : ℂ) * (ℓ₀ : ℂ)) • v z
        set p0 := r2c w₀.1 + ((s : ℂ) * (ℓ₀ : ℂ)) • r2c w₀.2
        have hsp : cdot (v z) (cd.gC pz) - cdot (r2c w₀.2) (cd.gC p0) =
            cdot (v z - r2c w₀.2) (cd.gC pz) + cdot (r2c w₀.2) (cd.gC pz - cd.gC p0) := by
          rw [cdot_sub_left,cdot_sub_right]; ring
        rw [hsp]
        have hgpz : ‖cd.gC pz‖ ≤ M := cd.gC_bd w₀.1 hw₀.1 pz (hseg_z s hs')
        have hglip : ‖cd.gC pz - cd.gC p0‖ ≤ M * ‖pz - p0‖ :=
          cd.gC_lip w₀.1 hw₀.1 pz (hseg_z s hs') p0 (hseg_0 s hs')
        have hp_diff : ‖pz - p0‖ ≤ 2 * m := by
          have hdecomp : pz - p0 = (y z - r2c w₀.1) + ((s : ℂ) * (ℓ₀ : ℂ)) • (v z - r2c w₀.2) := by
            dsimp only [pz,p0]; funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
          rw [hdecomp]
          have h1 : ‖((s : ℂ) * (ℓ₀ : ℂ)) • (v z - r2c w₀.2)‖ ≤ ‖v z - r2c w₀.2‖ := by
            rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs'.1,
              Complex.norm_real,Real.norm_eq_abs,abs_of_pos hℓ₀_pos]
            have hsℓ : s * ℓ₀ ≤ 1 := by nlinarith only [hs'.1,hs'.2,hℓ₀_pos,hℓ_half_ρt,hρt_le_quarter]
            calc s * ℓ₀ * ‖v z - r2c w₀.2‖ ≤ 1 * ‖v z - r2c w₀.2‖ :=
                  mul_le_mul_of_nonneg_right hsℓ (norm_nonneg _)
              _ = ‖v z - r2c w₀.2‖ := one_mul _
          exact (norm_add_le _ _).trans (by
            linarith only [h1,le_max_left ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖,
              le_max_right ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖])
        have ha : ‖cdot (v z - r2c w₀.2) (cd.gC pz)‖ ≤ (d : ℝ) * M * m := by
          calc _ ≤ (d : ℝ) * ‖v z - r2c w₀.2‖ * ‖cd.gC pz‖ := norm_cdot_le _ _
            _ ≤ (d : ℝ) * m * M := by gcongr; exact le_max_right _ _
            _ = (d : ℝ) * M * m := by ring
        have hb : ‖cdot (r2c w₀.2) (cd.gC pz - cd.gC p0)‖ ≤ 2 * (d : ℝ) * M * m := by
          have hu0 : ‖r2c w₀.2‖ ≤ 1 := (norm_r2c_le w₀.2).trans hw₀.2.1.le
          calc _ ≤ (d : ℝ) * ‖r2c w₀.2‖ * ‖cd.gC pz - cd.gC p0‖ := norm_cdot_le _ _
            _ ≤ (d : ℝ) * 1 * (M * (2 * m)) := by
                gcongr; exact hglip.trans (mul_le_mul_of_nonneg_left hp_diff (by linarith))
            _ = 2 * (d : ℝ) * M * m := by ring
        exact (norm_add_le _ _).trans (by
          have hnn : 0 ≤ (d : ℝ) * M * m := by positivity
          linarith only [ha,hb,hnn])
      have h3 : 2 / σ₀ ≤ 4 / κ_min :=
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hσ_lb).trans_eq (by ring)
      calc (2 / σ₀) * ‖chordQ cd (y z) (v z) (ℓ₀ : ℂ) - chordQ cd (r2c w₀.1) (r2c w₀.2) (ℓ₀ : ℂ)‖
          ≤ (4 / κ_min) * (5 * (d : ℝ) * M * m) := mul_le_mul h3 hQ_diff (norm_nonneg _) (by positivity)
        _ = (K_T / 2) * m := by dsimp only [K_T]; ring
    have hG_init : ∀ z ∈ U, ‖G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ)‖ ≤ ρ_t / 2 := fun z hz => by
      have hm : max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ ≤ r_pc := max_le (hy_bd z hz).le (hv_bd z hz).le
      have hrKT : r_pc ≤ ρ_t / (4 * K_T) := hr_le_sm.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc ‖G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ)‖ ≤ (K_T / 2) * r_pc :=
            (hG_init_est z hz).trans (mul_le_mul_of_nonneg_left hm (by positivity))
        _ ≤ (K_T / 2) * (ρ_t / (4 * K_T)) := mul_le_mul_of_nonneg_left hrKT (by positivity)
        _ = ρ_t / 8 := by field_simp [hKT_pos.ne']; ring
        _ ≤ ρ_t / 2 := by linarith only [hρ_t]
    obtain ⟨T,hT_hol,hT_mem,hT_fix,hT_dist,hT_uniq⟩ :=
      holomorphic_banach_fixed_point hU hρ_t hG_hol hG_init hG_lip
    let y' : ℂ → CV d := fun z => y z + T z • v z
    let v' : ℂ → CV d := fun z => reflectC (cd.nC (y' z)) (v z)
    have hy'_in_w0 : ∀ z ∈ U, y' z ∈ ball (r2c w₀.1) δ := fun z hz => by
      have h := hball_δ _ (hseg_cb z hz (T z) (hT_mem z hz) 1 (right_mem_Icc.mpr zero_le_one)).2.1
      simpa [y'] using h
    have hy'_hol : DifferentiableOn ℂ y' U := hy_hol.add (differentiableOn_cv_smul hT_hol hv_hol)
    have hn'_hol : DifferentiableOn ℂ (fun z => cd.nC (y' z)) U :=
      cd.nC_hol hU (fun z hz => ⟨w₀.1,hw₀.1,hy'_in_w0 z hz⟩) hy'_hol
    have hv'_hol : DifferentiableOn ℂ v' U := by
      unfold v' reflectC
      exact hv_hol.sub (differentiableOn_cv_smul ((differentiableOn_const 2).mul (differentiableOn_cdot hv_hol hn'_hol)) hn'_hol)
    have hQT_zero : ∀ z ∈ U, chordQ cd (y z) (v z) (T z) = 0 := fun z hz => by
      have hfix := hT_fix z hz
      dsimp only [G] at hfix
      have hmul : ((2 / σ₀ : ℝ) : ℂ) * chordQ cd (y z) (v z) (T z) = 0 := by
        have : T z + ((2 / σ₀ : ℝ) : ℂ) * chordQ cd (y z) (v z) (T z) = T z + 0 := by simpa using hfix
        exact add_left_cancel this
      exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (div_pos two_pos hσ_pos).ne')
    have hr'_zero : ∀ z ∈ U, cd.rC (y' z) = 0 := fun z hz => by
      have hmul := mul_chordQ_eq_sub cd hw₀.1
        (fun s hs => hball_δ _ (hseg_cb z hz (T z) (hT_mem z hz) s hs).2.1)
      rw [hQT_zero z hz,mul_zero,hy_r0 z hz,sub_zero] at hmul
      exact hmul.symm
    -- Output deviation bounds
    have hw1_in_w0 : r2c w₁.1 ∈ ball (r2c w₀.1) δ := by
      change r2c (w₀.1 + ℓ₀ • w₀.2) ∈ ball (r2c w₀.1) δ
      rw [r2c_add,r2c_smul,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hℓ₀_pos]
      have hu0 : ‖r2c w₀.2‖ ≤ 1 := (norm_r2c_le w₀.2).trans hw₀.2.1.le
      have h1 : ℓ₀ * ‖r2c w₀.2‖ ≤ ℓ₀ := by nlinarith only [hℓ₀_pos,hu0]
      have h2 : δ / (16 * Real.sqrt d) ≤ δ := div_le_self hδ.le (by linarith only [hsqd])
      linarith only [h1,hℓ_half_ρt,hρt_le_δ,h2,hδ]
    have hdev_bd : ∀ z ∈ U,
        ‖y' z - r2c w₁.1‖ ≤ K_pc * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ ∧
        ‖v' z - r2c w₁.2‖ ≤ K_pc * max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖ := by
      intro z hz
      set m := max ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖
      have hm_nn : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
      have hT_m : ‖T z - (ℓ₀ : ℂ)‖ ≤ K_T * m := by
        calc ‖T z - (ℓ₀ : ℂ)‖ ≤ 2 * ‖G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ)‖ := hT_dist z hz
          _ ≤ 2 * ((K_T / 2) * m) := mul_le_mul_of_nonneg_left (hG_init_est z hz) (by norm_num)
          _ = K_T * m := by ring
      have hv_norm : ‖v z‖ ≤ 2 := (hseg_cb z hz (T z) (hT_mem z hz) 0 (left_mem_Icc.mpr zero_le_one)).2.2.1
      have hy'_m : ‖y' z - r2c w₁.1‖ ≤ K_y_sm * m := by
        have hdecomp : y' z - r2c w₁.1 =
            (y z - r2c w₀.1) + (ℓ₀ : ℂ) • (v z - r2c w₀.2) + (T z - (ℓ₀ : ℂ)) • v z := by
          have hw1 : r2c w₁.1 = r2c w₀.1 + (ℓ₀ : ℂ) • r2c w₀.2 := by
            change r2c (w₀.1 + ℓ₀ • w₀.2) = _; rw [r2c_add,r2c_smul]
          dsimp only [y']; rw [hw1]; funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
        rw [hdecomp]
        have ha : ‖(ℓ₀ : ℂ) • (v z - r2c w₀.2)‖ ≤ ρ_t * m := by
          rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hℓ₀_pos]
          exact mul_le_mul (by linarith only [hℓ_half_ρt,hρ_t]) (le_max_right _ _) (norm_nonneg _) hρ_t.le
        have hb : ‖(T z - (ℓ₀ : ℂ)) • v z‖ ≤ 2 * K_T * m := by
          rw [norm_smul]
          calc ‖T z - (ℓ₀ : ℂ)‖ * ‖v z‖ ≤ (K_T * m) * 2 := mul_le_mul hT_m hv_norm (norm_nonneg _) (by positivity)
            _ = 2 * K_T * m := by ring
        have htri : ‖(y z - r2c w₀.1) + (ℓ₀ : ℂ) • (v z - r2c w₀.2) + (T z - (ℓ₀ : ℂ)) • v z‖ ≤
            ‖y z - r2c w₀.1‖ + ‖(ℓ₀ : ℂ) • (v z - r2c w₀.2)‖ + ‖(T z - (ℓ₀ : ℂ)) • v z‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        dsimp only [K_y_sm]
        linarith only [htri,ha,hb,le_max_left ‖y z - r2c w₀.1‖ ‖v z - r2c w₀.2‖]
      have hKysm_le : K_y_sm ≤ K_pc := by
        have hKy0 : 0 ≤ K_y_sm := by dsimp only [K_y_sm]; positivity
        have h1 : K_y_sm ≤ K_sm := by
          have ha : 0 ≤ 2 * (d : ℝ) * M ^ 2 := by positivity
          have hb : 0 ≤ 8 * (d : ℝ) * M ^ 2 * K_y_sm := by positivity
          dsimp only [K_sm]; linarith only [ha,hb]
        exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      refine ⟨hy'_m.trans (mul_le_mul_of_nonneg_right hKysm_le hm_nn),?_⟩
      have hv1 : r2c w₁.2 = reflectC (cd.nC (r2c w₁.1)) (r2c w₀.2) := by
        rw [cd.real_nC w₁.1 hw₁_inw.1,reflectC_r2c]; rfl
      rw [hv1]
      have hnb1 := cd.nC_bd w₀.1 hw₀.1 (y' z) (hy'_in_w0 z hz)
      have hnb0 := cd.nC_bd w₀.1 hw₀.1 (r2c w₁.1) hw1_in_w0
      have hnlip := cd.nC_lip w₀.1 hw₀.1 (y' z) (hy'_in_w0 z hz) (r2c w₁.1) hw1_in_w0
      have hv0 : ‖r2c w₀.2‖ ≤ 2 := (norm_r2c_le w₀.2).trans (by linarith only [hw₀.2.1])
      have href := norm_reflectC_sub_le hM hnb1 hnb0 hv_norm hv0
      have hKsm_le : K_sm ≤ K_pc := (le_max_left _ _).trans (le_max_right _ _)
      calc ‖v' z - reflectC (cd.nC (r2c w₁.1)) (r2c w₀.2)‖
          ≤ (1 + 2 * (d : ℝ) * M ^ 2) * ‖v z - r2c w₀.2‖ + (8 * (d : ℝ) * M) * ‖cd.nC (y' z) - cd.nC (r2c w₁.1)‖ := href
        _ ≤ (1 + 2 * (d : ℝ) * M ^ 2) * m + (8 * (d : ℝ) * M) * (M * (K_y_sm * m)) := by
            gcongr
            · exact le_max_right _ _
            · exact hnlip.trans (mul_le_mul_of_nonneg_left hy'_m (by linarith))
        _ = ((1 + 2 * (d : ℝ) * M ^ 2) + 8 * (d : ℝ) * M ^ 2 * K_y_sm) * m := by ring
        _ ≤ K_sm * m := by
            have hKy0 : 0 ≤ K_y_sm := by dsimp only [K_y_sm]; positivity
            exact mul_le_mul_of_nonneg_right (by dsimp only [K_sm]; linarith only [hKy0]) hm_nn
        _ ≤ K_pc * m := mul_le_mul_of_nonneg_right hKsm_le hm_nn
    -- Real agreement: `qR(0) = inc Ω w > 0` and `qR` is strictly decreasing on `Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t)`
    have hreal : ∀ z ∈ U, ∀ w : V d × V d, Inward Ω w → y z = r2c w.1 → v z = r2c w.2 →
        y' z = r2c (billiardNext Ω w).1 ∧ v' z = r2c (billiardNext Ω w).2 := by
      intro z hz w hw hyz hvz
      let qR : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, ⟪w.2, gradient (sd Ω) (w.1 + (s * t) • w.2)⟫
      let gR : ℝ → ℝ := fun t => t + (2 / σ₀) * qR t
      have hseg_R : ∀ t ∈ Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t), ∀ s ∈ Icc (0 : ℝ) 1,
          ‖(w.1 + (s * t) • w.2) - w₀.1‖ < δ := fun t ht s hs => by
        have htC : (t : ℂ) ∈ closedBall (ℓ₀ : ℂ) ρ_t := by
          rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
          exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
        have hb := (hseg_cb z hz (t : ℂ) htC s hs).2.1
        rw [mem_ball,dist_eq_norm,hyz,hvz,← Complex.ofReal_mul,← r2c_smul,← r2c_add,← r2c_sub] at hb
        calc ‖(w.1 + (s * t) • w.2) - w₀.1‖
            ≤ Real.sqrt d * ‖r2c ((w.1 + (s * t) • w.2) - w₀.1)‖ := norm_le_sqrt_mul_norm_r2c _
          _ < Real.sqrt d * (δ / (2 * Real.sqrt d)) := mul_lt_mul_of_pos_left hb (by positivity)
          _ = δ / 2 := by field_simp [show Real.sqrt d ≠ 0 by positivity]
          _ < δ := by linarith only [hδ]
      have hQ_eq : ∀ t ∈ Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t), (qR t : ℂ) = chordQ cd (y z) (v z) (t : ℂ) := fun t ht => by
        dsimp only [qR,chordQ]
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le zero_le_one] at hs
        have hgr := cd.real_gC (w.1 + (s * t) • w.2) ⟨w₀.1,hw₀.1,hseg_R t ht s hs⟩
        rw [hyz,hvz,← Complex.ofReal_mul,← r2c_smul,← r2c_add,hgr,cdot_r2c]
      have hgR_eq : ∀ t ∈ Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t), (gR t : ℂ) = G z (t : ℂ) := fun t ht => by
        dsimp only [gR,G]; rw [← hQ_eq t ht]; push_cast; rfl
      have hgR_lip : ∀ t₁ ∈ Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t), ∀ t₂ ∈ Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t),
          |gR t₁ - gR t₂| ≤ (1 / 2) * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ => by
        have ht1C : (t₁ : ℂ) ∈ closedBall (ℓ₀ : ℂ) ρ_t := by
          rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
          exact ⟨by linarith only [ht₁.1],by linarith only [ht₁.2]⟩
        have ht2C : (t₂ : ℂ) ∈ closedBall (ℓ₀ : ℂ) ρ_t := by
          rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
          exact ⟨by linarith only [ht₂.1],by linarith only [ht₂.2]⟩
        have h := hG_lip z hz (t₁ : ℂ) ht1C (t₂ : ℂ) ht2C
        rw [← hgR_eq t₁ ht₁,← hgR_eq t₂ ht₂,← Complex.ofReal_sub,← Complex.ofReal_sub,
          Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
        exact h
      have hR_maps : ∀ t ∈ Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t), |gR t - ℓ₀| ≤ ρ_t := fun t ht => by
        have htC : (t : ℂ) ∈ closedBall (ℓ₀ : ℂ) ρ_t := by
          rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
          exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
        have h1 : ‖G z (t : ℂ) - (ℓ₀ : ℂ)‖ ≤ ρ_t := by
          have htri : ‖G z (t : ℂ) - (ℓ₀ : ℂ)‖ ≤ ‖G z (t : ℂ) - G z (ℓ₀ : ℂ)‖ + ‖G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ)‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (G z (t : ℂ) - G z (ℓ₀ : ℂ)) (G z (ℓ₀ : ℂ) - (ℓ₀ : ℂ))
          have hlip := hG_lip z hz (t : ℂ) htC (ℓ₀ : ℂ) (mem_closedBall_self hρ_t.le)
          have hdt : ‖(t : ℂ) - (ℓ₀ : ℂ)‖ ≤ ρ_t := by simpa [mem_closedBall,dist_eq_norm] using htC
          linarith only [htri,hlip,hdt,hG_init z hz]
        rw [← hgR_eq t ht,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h1
        exact h1
      have hcont_gR : ContinuousOn (fun t : ℝ => gR t - t) (Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t)) := by
        intro t ht; rw [Metric.continuousWithinAt_iff]; intro ε hε
        refine ⟨ε / 2,by linarith,fun t' ht' hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have h1 : |(gR t' - t') - (gR t - t)| ≤ |gR t' - gR t| + |t' - t| := by
          have : (gR t' - t') - (gR t - t) = (gR t' - gR t) - (t' - t) := by ring
          rw [this]; exact abs_sub _ _
        linarith only [h1,hgR_lip t' ht' t ht,hdist,hε]
      have hleft_ge : (0 : ℝ) ≤ gR (ℓ₀ - ρ_t) - (ℓ₀ - ρ_t) := by
        have h := (abs_le.mp (hR_maps (ℓ₀ - ρ_t) ⟨le_rfl,by linarith only [hρ_t]⟩)).1
        linarith only [h]
      have hright_le : gR (ℓ₀ + ρ_t) - (ℓ₀ + ρ_t) ≤ 0 := by
        have h := (abs_le.mp (hR_maps (ℓ₀ + ρ_t) ⟨by linarith only [hρ_t],le_rfl⟩)).2
        linarith only [h]
      obtain ⟨t_r,ht_r_mem,ht_r_zero⟩ := intermediate_value_Icc' (by linarith only [hρ_t] : ℓ₀ - ρ_t ≤ ℓ₀ + ρ_t)
        hcont_gR ⟨hright_le,hleft_ge⟩
      have ht_r_fix : G z (t_r : ℂ) = (t_r : ℂ) := by
        rw [← hgR_eq t_r ht_r_mem]; exact_mod_cast (sub_eq_zero.mp ht_r_zero)
      have ht_r_cb : (t_r : ℂ) ∈ closedBall (ℓ₀ : ℂ) ρ_t := by
        rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
        exact ⟨by linarith only [ht_r_mem.1],by linarith only [ht_r_mem.2]⟩
      have hTz : T z = (t_r : ℂ) := (hT_uniq z hz (t_r : ℂ) ht_r_cb ht_r_fix).symm
      -- Show `t_r > 0`: `0 ∈ Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t)`, `qR 0 = inc Ω w > 0`, `qR t_r = 0`, and `qR` is decreasing
      have hqR_zero : qR t_r = 0 := by
        have h1 : (2 / σ₀) * qR t_r = 0 := by dsimp only [gR] at ht_r_zero; linarith only [ht_r_zero]
        exact (mul_eq_zero.mp h1).resolve_left (div_pos two_pos hσ_pos).ne'
      have hqR_at0 : qR 0 = inc Ω w := by
        dsimp only [qR,inc]
        simp only [mul_zero,zero_smul,add_zero,intervalIntegral.integral_const,sub_zero,one_smul]
        rw [normal,inner_neg_right,neg_neg]
      have h0_mem : (0 : ℝ) ∈ Icc (ℓ₀ - ρ_t) (ℓ₀ + ρ_t) :=
        ⟨by linarith only [hℓ_half_ρt,hρ_t],by linarith only [hℓ₀_pos,hρ_t]⟩
      have htr_pos : 0 < t_r := by
        by_contra hle
        have hle' : t_r ≤ 0 := not_lt.mp hle
        have hlip0 := (abs_le.mp (hgR_lip 0 h0_mem t_r ht_r_mem)).2
        rw [zero_sub,abs_neg,abs_of_nonpos hle'] at hlip0
        dsimp only [gR] at hlip0
        rw [hqR_at0,hqR_zero,mul_zero,add_zero,zero_add] at hlip0
        have hpos_q : 0 < (2 / σ₀) * inc Ω w := mul_pos (div_pos two_pos hσ_pos) (inc_pos_of_inward hw)
        linarith only [hlip0,hle',hpos_q]
      have hsd0 : sd Ω (w.1 + t_r • w.2) = 0 := by
        have hrc0 := hr'_zero z hz
        dsimp only [y'] at hrc0
        rw [hyz,hvz,hTz,← r2c_smul,← r2c_add] at hrc0
        have hdist_r : ‖(w.1 + t_r • w.2) - w₀.1‖ < δ := by
          simpa using hseg_R t_r ht_r_mem 1 (right_mem_Icc.mpr zero_le_one)
        rw [cd.real_rC (w.1 + t_r • w.2) ⟨w₀.1,hw₀.1,hdist_r⟩] at hrc0
        exact Complex.ofReal_eq_zero.mp hrc0
      have hfr : w.1 + t_r • w.2 ∈ frontier Ω := (sd_eq_zero_iff hΩ).mp hsd0
      have hcl : chordLen Ω w.1 w.2 = t_r := chordLen_eq_of_hit hΩ hconv hw.1 hw.2.1 hw.2.2 htr_pos hfr
      have hy'_eq : y' z = r2c (billiardNext Ω w).1 := by
        dsimp only [y',billiardNext]; rw [hyz,hvz,hTz,← hcl,← r2c_smul,← r2c_add]
      refine ⟨hy'_eq,?_⟩
      dsimp only [v']
      rw [hy'_eq,hvz,cd.real_nC (billiardNext Ω w).1 (by dsimp only [billiardNext]; rw [hcl]; exact hfr),reflectC_r2c]
      rfl
    exact ⟨y',v',hy'_hol,hv'_hol,hr'_zero,hdev_bd,hreal⟩

/-! ## Unified `q`-step complex iteration on the cap `C_L` -/

/-- Generic `q`-step induction given uniform one-step radius `r_step` and Lipschitz factor `K_step`. -/
private lemma iterate_with_step_bounds {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (cd : ComplexBoundaryData d Ω)
    {w₀ : V d × V d} {q : ℕ}
    {r_step K_step : ℝ} (hr_step : 0 < r_step) (hK_step : 1 ≤ K_step)
    (hstep : ∀ j < q,
      let wj := billiardIter Ω j w₀
      let wj1 := billiardNext Ω wj
      ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
        DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
        (∀ z ∈ U, cd.rC (y z) = 0) →
        (∀ z ∈ U, ‖y z - r2c wj.1‖ < r_step) →
        (∀ z ∈ U, ‖v z - r2c wj.2‖ < r_step) →
        ∃ y' v' : ℂ → CV d,
          DifferentiableOn ℂ y' U ∧ DifferentiableOn ℂ v' U ∧
          (∀ z ∈ U, cd.rC (y' z) = 0) ∧
          (∀ z ∈ U, ‖y' z - r2c wj1.1‖ ≤ K_step * max ‖y z - r2c wj.1‖ ‖v z - r2c wj.2‖ ∧
            ‖v' z - r2c wj1.2‖ ≤ K_step * max ‖y z - r2c wj.1‖ ‖v z - r2c wj.2‖) ∧
          (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
            y z = r2c w.1 → v z = r2c w.2 →
            y' z = r2c (billiardNext Ω w).1 ∧ v' z = r2c (billiardNext Ω w).2))
    {U : Set ℂ} {y v : ℂ → CV d} (hU : IsOpen U)
    (hy_hol : DifferentiableOn ℂ y U) (hv_hol : DifferentiableOn ℂ v U)
    (hy_r0 : ∀ z ∈ U, cd.rC (y z) = 0)
    (hy_bd : ∀ z ∈ U, ‖y z - r2c w₀.1‖ < r_step / K_step ^ q)
    (hv_bd : ∀ z ∈ U, ‖v z - r2c w₀.2‖ < r_step / K_step ^ q) :
    ∃ y_q v_q : ℂ → CV d,
      DifferentiableOn ℂ y_q U ∧ DifferentiableOn ℂ v_q U ∧
      (∀ z ∈ U, cd.rC (y_q z) = 0) ∧
      (∀ z ∈ U, ‖y_q z - r2c (billiardIter Ω q w₀).1‖ < r_step ∧
        ‖v_q z - r2c (billiardIter Ω q w₀).2‖ < r_step) ∧
      (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
        y z = r2c w.1 → v z = r2c w.2 →
        y_q z = r2c (billiardIter Ω q w).1 ∧ v_q z = r2c (billiardIter Ω q w).2) := by
  have hK_pos : 0 < K_step := by linarith
  have hiter : ∀ j ≤ q, ∃ yj vj : ℂ → CV d,
      DifferentiableOn ℂ yj U ∧ DifferentiableOn ℂ vj U ∧
      (∀ z ∈ U, cd.rC (yj z) = 0) ∧
      (∀ z ∈ U, ‖yj z - r2c (billiardIter Ω j w₀).1‖ < r_step / K_step ^ (q - j) ∧
        ‖vj z - r2c (billiardIter Ω j w₀).2‖ < r_step / K_step ^ (q - j)) ∧
      (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
        y z = r2c w.1 → v z = r2c w.2 →
        yj z = r2c (billiardIter Ω j w).1 ∧ vj z = r2c (billiardIter Ω j w).2) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨y,v,hy_hol,hv_hol,hy_r0,fun z hz => by simpa [billiardIter] using ⟨hy_bd z hz,hv_bd z hz⟩,
        fun z _ w _ hyz hvz => by simpa [billiardIter] using ⟨hyz,hvz⟩⟩
    | succ j ih =>
      intro hjq
      obtain ⟨yj,vj,hyj_hol,hvj_hol,hyj_r0,hyj_bd,hyj_real⟩ := ih (by omega)
      have hpow_ge : 1 ≤ K_step ^ (q - j) := one_le_pow₀ hK_step
      have hdiv_le : r_step / K_step ^ (q - j) ≤ r_step := div_le_self hr_step.le hpow_ge
      obtain ⟨yj1,vj1,hyj1_hol,hvj1_hol,hyj1_r0,hyj1_bd,hyj1_real⟩ :=
        hstep j (by omega) hU hyj_hol hvj_hol hyj_r0
          (fun z hz => (hyj_bd z hz).1.trans_le hdiv_le)
          (fun z hz => (hyj_bd z hz).2.trans_le hdiv_le)
      have hsub_pow : q - j = (q - (j + 1)) + 1 := by omega
      have hK_mul : K_step * (r_step / K_step ^ (q - j)) = r_step / K_step ^ (q - (j + 1)) := by
        rw [hsub_pow,pow_succ']; field_simp [hK_pos.ne']
      refine ⟨yj1,vj1,hyj1_hol,hvj1_hol,hyj1_r0,fun z hz => ?_,fun z hz w hw hyz hvz => ?_⟩
      · have hm : max ‖yj z - r2c (billiardIter Ω j w₀).1‖ ‖vj z - r2c (billiardIter Ω j w₀).2‖ <
            r_step / K_step ^ (q - j) := max_lt (hyj_bd z hz).1 (hyj_bd z hz).2
        have hlt : K_step * max ‖yj z - r2c (billiardIter Ω j w₀).1‖ ‖vj z - r2c (billiardIter Ω j w₀).2‖ <
            r_step / K_step ^ (q - (j + 1)) := by
          rw [← hK_mul]; exact mul_lt_mul_of_pos_left hm hK_pos
        have hnext : billiardNext Ω (billiardIter Ω j w₀) = billiardIter Ω (j + 1) w₀ := by
          simp [billiardIter,Function.iterate_succ_apply']
        rw [← hnext]
        exact ⟨(hyj1_bd z hz).1.trans_lt hlt,(hyj1_bd z hz).2.trans_lt hlt⟩
      · obtain ⟨hy_r,hv_r⟩ := hyj_real z hz w hw hyz hvz
        have hwj : Inward Ω (billiardIter Ω j w) := inward_billiardIter hΩ hconv hw j
        have hnext : billiardNext Ω (billiardIter Ω j w) = billiardIter Ω (j + 1) w := by
          simp [billiardIter,Function.iterate_succ_apply']
        rw [← hnext]
        exact hyj1_real z hz (billiardIter Ω j w) hwj hy_r hv_r
  obtain ⟨yq,vq,hyq_hol,hvq_hol,hyq_r0,hyq_bd,hyq_real⟩ := hiter q le_rfl
  exact ⟨yq,vq,hyq_hol,hvq_hol,hyq_r0,fun z hz => by simpa using hyq_bd z hz,hyq_real⟩

/-- Main complex neighborhood extension theorem for `F_q = B^q - id` on the cap `C_L` (Section 15.2).
Produces complex radius `r_L = exp(-C_ext * L ^ kappa Ω)` (both `κ = 1` and `κ = 2`!) and uniform
bound `M_bd` independent of `L, q, w₀`. -/
theorem iterate_complex_extension {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y)
    (cd : ComplexBoundaryData d Ω) {K₀ : ℝ} (_hK₀ : 0 < K₀) :
    ∃ (C_ext M_bd : ℝ), 1 ≤ C_ext ∧ 1 ≤ M_bd ∧
      ∀ (L q : ℕ), 1 ≤ L → q ≤ L →
        ∀ {w₀ : V d × V d}, Inward Ω w₀ → Real.exp (-K₀ * (L : ℝ)) ≤ inc Ω w₀ →
        ∀ {U : Set ℂ} {y v : ℂ → CV d}, IsOpen U →
          DifferentiableOn ℂ y U → DifferentiableOn ℂ v U →
          (∀ z ∈ U, cd.rC (y z) = 0) →
          (∀ z ∈ U, ‖y z - r2c w₀.1‖ < Real.exp (-C_ext * (L : ℝ) ^ kappa Ω)) →
          (∀ z ∈ U, ‖v z - r2c w₀.2‖ < Real.exp (-C_ext * (L : ℝ) ^ kappa Ω)) →
          ∃ y_q v_q : ℂ → CV d,
            DifferentiableOn ℂ y_q U ∧ DifferentiableOn ℂ v_q U ∧
            (∀ z ∈ U, ‖y_q z - y z‖ ≤ M_bd ∧ ‖v_q z - v z‖ ≤ M_bd) ∧
            (∀ z ∈ U, ∀ w : V d × V d, Inward Ω w →
              y z = r2c w.1 → v z = r2c w.2 →
              y_q z = r2c (billiardIter Ω q w).1 ∧ v_q z = r2c (billiardIter Ω q w).2) := by
  obtain ⟨RΩ,hRΩ⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let D : ℝ := max 1 (2 * RΩ)
  have hD_diam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := fun x hx y hy => by
    have hcl : closure Ω ⊆ closedBall (0 : V d) RΩ := closure_minimal hRΩ isClosed_closedBall
    have h1 : ‖x‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hx
    have h2 : ‖y‖ ≤ RΩ := by simpa [mem_closedBall_zero_iff] using hcl hy
    exact (norm_sub_le x y).trans (by dsimp only [D]; linarith [le_max_right (1 : ℝ) (2 * RΩ)])
  let M_bd : ℝ := D + 4
  have hM_bd : 1 ≤ M_bd := by dsimp only [M_bd,D]; linarith [le_max_left (1 : ℝ) (2 * RΩ)]
  by_cases hpc : positiveCurvature Ω
  · -- Positive-curvature case: `kappa Ω = 1`
    have hkap : kappa Ω = 1 := by unfold kappa; simp [hpc]
    obtain ⟨r_pc,K_pc,hr_pc,hr_pc1,hK_pc,hstep_pc⟩ := one_step_complex_pos_curv hΩ hconv hana hpc cd
    let A₁ : ℝ := max 1 (max 0 (Real.log r_pc⁻¹) + 1)
    let A₂ : ℝ := max 1 (Real.log K_pc + 1)
    let C_ext : ℝ := A₁ + A₂
    have hC_ext : 1 ≤ C_ext := by
      dsimp only [C_ext,A₁,A₂]
      linarith [le_max_left (1 : ℝ) (max 0 (Real.log r_pc⁻¹) + 1),le_max_left (1 : ℝ) (Real.log K_pc + 1)]
    refine ⟨C_ext,M_bd,hC_ext,hM_bd,fun L q hL hqL w₀ hw₀ _ U y v hU hy_hol hv_hol hy_r0 hy_bd hv_bd => ?_⟩
    rw [hkap,pow_one] at hy_bd hv_bd
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hr_exp : Real.exp (-A₁) ≤ r_pc := by
      have h1 : Real.log r_pc⁻¹ ≤ A₁ := by
        have := le_max_right (0 : ℝ) (Real.log r_pc⁻¹)
        have := le_max_right (1 : ℝ) (max 0 (Real.log r_pc⁻¹) + 1)
        linarith
      calc Real.exp (-A₁) ≤ Real.exp (-Real.log r_pc⁻¹) := Real.exp_le_exp.mpr (by linarith)
        _ = r_pc := by rw [Real.log_inv,neg_neg,Real.exp_log hr_pc]
    have hK_exp : K_pc ≤ Real.exp A₂ := by
      have h1 : Real.log K_pc ≤ A₂ := by
        have := le_max_right (1 : ℝ) (Real.log K_pc + 1); linarith
      calc K_pc = Real.exp (Real.log K_pc) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp A₂ := Real.exp_le_exp.mpr h1
    have hrad_le : Real.exp (-C_ext * (L : ℝ)) ≤ r_pc / K_pc ^ q := by
      have h1 : Real.exp (-A₁) / (Real.exp A₂) ^ q ≤ r_pc / K_pc ^ q :=
        div_le_div₀ hr_pc.le hr_exp (pow_pos (by linarith) q)
          (pow_le_pow_left₀ (by linarith) hK_exp q)
      refine le_trans ?_ h1
      rw [← Real.exp_natCast_mul,← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have hqL' : (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hqL
      have hA1 : 0 ≤ A₁ := by dsimp only [A₁]; linarith [le_max_left (1 : ℝ) (max 0 (Real.log r_pc⁻¹) + 1)]
      have hA2 : 0 ≤ A₂ := by dsimp only [A₂]; linarith [le_max_left (1 : ℝ) (Real.log K_pc + 1)]
      dsimp only [C_ext]; nlinarith
    obtain ⟨yq,vq,hyq_hol,hvq_hol,_,hyq_bd,hyq_real⟩ :=
      iterate_with_step_bounds hΩ hconv cd (w₀ := w₀) hr_pc hK_pc
        (fun j _ U' y' v' hU' hy' hv' hr' hyb hvb =>
          hstep_pc (inward_billiardIter hΩ hconv hw₀ j) hU' hy' hv' hr' hyb hvb)
        hU hy_hol hv_hol hy_r0
        (fun z hz => (hy_bd z hz).trans_le hrad_le)
        (fun z hz => (hv_bd z hz).trans_le hrad_le)
    refine ⟨yq,vq,hyq_hol,hvq_hol,fun z hz => ?_,hyq_real⟩
    have hwq_inw := inward_billiardIter hΩ hconv hw₀ q
    have hrad_lt1 : Real.exp (-C_ext * (L : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hC_ext,hL_ge1])
    have hy_diff : ‖yq z - y z‖ ≤ M_bd := by
      have hsp : yq z - y z = (yq z - r2c (billiardIter Ω q w₀).1) +
          (r2c (billiardIter Ω q w₀).1 - r2c w₀.1) + (r2c w₀.1 - y z) := by abel
      rw [hsp]
      have h1 : ‖yq z - r2c (billiardIter Ω q w₀).1‖ ≤ 1 := (hyq_bd z hz).1.le.trans hr_pc1
      have h2 : ‖r2c (billiardIter Ω q w₀).1 - r2c w₀.1‖ ≤ D := by
        rw [← r2c_sub]; exact (norm_r2c_le _).trans (hD_diam _ hwq_inw.1.1 _ hw₀.1.1)
      have h3 : ‖r2c w₀.1 - y z‖ ≤ 1 := by
        rw [norm_sub_rev]; exact (hy_bd z hz).le.trans hrad_lt1
      have htri : ‖(yq z - r2c (billiardIter Ω q w₀).1) +
            (r2c (billiardIter Ω q w₀).1 - r2c w₀.1) + (r2c w₀.1 - y z)‖ ≤
          ‖yq z - r2c (billiardIter Ω q w₀).1‖ + ‖r2c (billiardIter Ω q w₀).1 - r2c w₀.1‖ +
            ‖r2c w₀.1 - y z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      dsimp only [M_bd]; linarith only [htri,h1,h2,h3]
    have hv_diff : ‖vq z - v z‖ ≤ M_bd := by
      have hsp : vq z - v z = (vq z - r2c (billiardIter Ω q w₀).2) +
          (r2c (billiardIter Ω q w₀).2 - r2c w₀.2) + (r2c w₀.2 - v z) := by abel
      rw [hsp]
      have h1 : ‖vq z - r2c (billiardIter Ω q w₀).2‖ ≤ 1 := (hyq_bd z hz).2.le.trans hr_pc1
      have h2 : ‖r2c (billiardIter Ω q w₀).2 - r2c w₀.2‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [(norm_r2c_le _).trans hwq_inw.2.1.le,(norm_r2c_le _).trans hw₀.2.1.le])
      have h3 : ‖r2c w₀.2 - v z‖ ≤ 1 := by
        rw [norm_sub_rev]; exact (hv_bd z hz).le.trans hrad_lt1
      have htri : ‖(vq z - r2c (billiardIter Ω q w₀).2) +
            (r2c (billiardIter Ω q w₀).2 - r2c w₀.2) + (r2c w₀.2 - v z)‖ ≤
          ‖vq z - r2c (billiardIter Ω q w₀).2‖ + ‖r2c (billiardIter Ω q w₀).2 - r2c w₀.2‖ +
            ‖r2c w₀.2 - v z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      dsimp only [M_bd,D]; linarith only [htri,h1,h2,h3,le_max_left (1 : ℝ) (2 * RΩ)]
    exact ⟨hy_diff,hv_diff⟩
  · -- General convex analytic case: `kappa Ω = 2`
    have hkap : kappa Ω = 2 := by unfold kappa; simp [hpc]
    obtain ⟨k₀,c₁,C₁,c₂,C₂,hk₀,hc₁,hC₁,hc₂,hC₂,hcomp⟩ := chord_comparable_bounds hΩ hconv hana
    obtain ⟨c_in,C_step,hc_in,hC_step,hstep_gen⟩ := one_step_complex_general hΩ hconv hana cd
    let c₂' : ℝ := min 1 c₂
    have hc₂' : 0 < c₂' := lt_min one_pos hc₂
    have hc₂'_le1 : c₂' ≤ 1 := min_le_left _ _
    let K₁ : ℝ := K₀ + max 0 (Real.log c₂'⁻¹) + 1
    let A₁ : ℝ := max 1 (2 * K₁ + max 0 (Real.log c_in⁻¹) + 1)
    let A₂ : ℝ := max 1 (K₁ + Real.log C_step + 1)
    let C_ext : ℝ := A₁ + A₂
    have hC_ext : 1 ≤ C_ext := by
      dsimp only [C_ext,A₁,A₂]
      linarith [le_max_left (1 : ℝ) (2 * K₁ + max 0 (Real.log c_in⁻¹) + 1),le_max_left (1 : ℝ) (K₁ + Real.log C_step + 1)]
    refine ⟨C_ext,M_bd,hC_ext,hM_bd,fun L q hL hqL w₀ hw₀ hinc₀ U y v hU hy_hol hv_hol hy_r0 hy_bd hv_bd => ?_⟩
    rw [hkap] at hy_bd hv_bd
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    -- Lower bound on every iterate incidence `inc Ω (billiardIter Ω m w₀) ≥ exp(-K₁ * L)` for `m ≤ L`
    have hinc_iter : ∀ m : ℕ, c₂' ^ m * inc Ω w₀ ≤ inc Ω (billiardIter Ω m w₀) := by
      intro m
      induction m with
      | zero => simp [billiardIter]
      | succ m ih =>
        have hwm := inward_billiardIter hΩ hconv hw₀ m
        have hnext : billiardIter Ω (m + 1) w₀ = billiardNext Ω (billiardIter Ω m w₀) := by
          simp [billiardIter,Function.iterate_succ_apply']
        rw [hnext,(inward_billiardNext hΩ hconv hwm).2]
        have hcm := (hcomp _ _ hwm.1 hwm.2.1 hwm.2.2).2.2.1
        calc c₂' ^ (m + 1) * inc Ω w₀ = c₂' * (c₂' ^ m * inc Ω w₀) := by rw [pow_succ']; ring
          _ ≤ c₂ * inc Ω (billiardIter Ω m w₀) :=
              mul_le_mul (min_le_right _ _) ih (mul_nonneg (pow_nonneg hc₂'.le m) (inc_pos_of_inward hw₀).le) hc₂.le
          _ ≤ _ := hcm
    have hinc_exp : ∀ m ≤ L, Real.exp (-K₁ * (L : ℝ)) ≤ inc Ω (billiardIter Ω m w₀) := fun m hm => by
      have hc2_pow : Real.exp (-(max 0 (Real.log c₂'⁻¹)) * (L : ℝ)) ≤ c₂' ^ m := by
        have h1 : c₂' ^ L ≤ c₂' ^ m := pow_le_pow_of_le_one hc₂'.le hc₂'_le1 hm
        refine le_trans ?_ h1
        have h2 : c₂' ^ L = Real.exp ((L : ℝ) * Real.log c₂') := by
          rw [← Real.rpow_natCast,Real.rpow_def_of_pos hc₂',mul_comm]
        rw [h2]
        apply Real.exp_le_exp.mpr
        have hlog : -max 0 (Real.log c₂'⁻¹) ≤ Real.log c₂' := by
          rw [Real.log_inv]; linarith [le_max_right (0 : ℝ) (-Real.log c₂')]
        nlinarith [hL_ge1]
      calc Real.exp (-K₁ * (L : ℝ))
          ≤ Real.exp (-(max 0 (Real.log c₂'⁻¹)) * (L : ℝ) + (-K₀ * (L : ℝ))) := by
            apply Real.exp_le_exp.mpr; dsimp only [K₁]; nlinarith [hL_ge1]
        _ = Real.exp (-(max 0 (Real.log c₂'⁻¹)) * (L : ℝ)) * Real.exp (-K₀ * (L : ℝ)) := Real.exp_add _ _
        _ ≤ c₂' ^ m * inc Ω w₀ := mul_le_mul hc2_pow hinc₀ (Real.exp_pos _).le (pow_nonneg hc₂'.le m)
        _ ≤ inc Ω (billiardIter Ω m w₀) := hinc_iter m
    let r_min : ℝ := Real.exp (-A₁ * (L : ℝ))
    let K_max : ℝ := Real.exp (A₂ * (L : ℝ))
    have hr_min_pos : 0 < r_min := Real.exp_pos _
    have hr_min_le1 : r_min ≤ 1 := Real.exp_le_one_iff.mpr (by
      have hA1 : 1 ≤ A₁ := le_max_left _ _; nlinarith [hL_ge1])
    have hK_max_ge1 : 1 ≤ K_max := Real.one_le_exp (by
      have hA2 : 1 ≤ A₂ := le_max_left _ _; nlinarith [hL_ge1])
    have hr_step_ok : ∀ j < q, r_min ≤ c_in * (inc Ω (billiardNext Ω (billiardIter Ω j w₀))) ^ 2 := fun j hj => by
      have hj1 : j + 1 ≤ L := by omega
      have heq : billiardNext Ω (billiardIter Ω j w₀) = billiardIter Ω (j + 1) w₀ := by
        simp [billiardIter,Function.iterate_succ_apply']
      rw [heq]
      have hα := hinc_exp (j + 1) hj1
      have hcin_exp : Real.exp (-(max 0 (Real.log c_in⁻¹)) * (L : ℝ)) ≤ c_in := by
        have h1 : Real.log c_in⁻¹ ≤ max 0 (Real.log c_in⁻¹) * (L : ℝ) := by
          have hnn : 0 ≤ max 0 (Real.log c_in⁻¹) := le_max_left _ _
          nlinarith [le_max_right (0 : ℝ) (Real.log c_in⁻¹),hL_ge1]
        calc Real.exp (-(max 0 (Real.log c_in⁻¹)) * (L : ℝ))
            ≤ Real.exp (-Real.log c_in⁻¹) := Real.exp_le_exp.mpr (by linarith)
          _ = c_in := by rw [Real.log_inv,neg_neg,Real.exp_log hc_in]
      calc r_min = Real.exp (-A₁ * (L : ℝ)) := rfl
        _ ≤ Real.exp (-(max 0 (Real.log c_in⁻¹)) * (L : ℝ) + (-2 * K₁ * (L : ℝ))) := by
            apply Real.exp_le_exp.mpr; dsimp only [A₁]
            have h1 : 2 * K₁ + max 0 (Real.log c_in⁻¹) + 1 ≤ A₁ := le_max_right _ _
            nlinarith [hL_ge1]
        _ = Real.exp (-(max 0 (Real.log c_in⁻¹)) * (L : ℝ)) * Real.exp (-K₁ * (L : ℝ)) ^ 2 := by
            rw [sq,← Real.exp_add,← Real.exp_add]; congr 1; ring
        _ ≤ c_in * (inc Ω (billiardIter Ω (j + 1) w₀)) ^ 2 :=
            mul_le_mul hcin_exp (pow_le_pow_left₀ (Real.exp_pos _).le hα 2) (sq_nonneg _) hc_in.le
    have hK_step_ok : ∀ j < q, C_step / inc Ω (billiardNext Ω (billiardIter Ω j w₀)) ≤ K_max := fun j hj => by
      have hj1 : j + 1 ≤ L := by omega
      have heq : billiardNext Ω (billiardIter Ω j w₀) = billiardIter Ω (j + 1) w₀ := by
        simp [billiardIter,Function.iterate_succ_apply']
      rw [heq]
      have hα := hinc_exp (j + 1) hj1
      have hC_exp : C_step ≤ Real.exp (Real.log C_step * (L : ℝ)) := by
        have hnn : 0 ≤ Real.log C_step := Real.log_nonneg hC_step
        calc C_step = Real.exp (Real.log C_step) := (Real.exp_log (by linarith)).symm
          _ ≤ Real.exp (Real.log C_step * (L : ℝ)) := Real.exp_le_exp.mpr (by nlinarith [hL_ge1])
      calc C_step / inc Ω (billiardIter Ω (j + 1) w₀)
          ≤ Real.exp (Real.log C_step * (L : ℝ)) / Real.exp (-K₁ * (L : ℝ)) :=
            div_le_div₀ (Real.exp_pos _).le hC_exp (Real.exp_pos _) hα
        _ = Real.exp ((Real.log C_step + K₁) * (L : ℝ)) := by rw [← Real.exp_sub]; congr 1; ring
        _ ≤ Real.exp (A₂ * (L : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h1 : K₁ + Real.log C_step + 1 ≤ A₂ := le_max_right _ _
            nlinarith [hL_ge1]
    have hrad_le : Real.exp (-C_ext * (L : ℝ) ^ 2) ≤ r_min / K_max ^ q := by
      dsimp only [r_min,K_max]
      rw [← Real.exp_natCast_mul,← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have hqL' : (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hqL
      have hA1 : 0 ≤ A₁ := by linarith [le_max_left (1 : ℝ) (2 * K₁ + max 0 (Real.log c_in⁻¹) + 1)]
      have hA2 : 0 ≤ A₂ := by linarith [le_max_left (1 : ℝ) (K₁ + Real.log C_step + 1)]
      have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge1]
      have hA1m : A₁ * (L : ℝ) ≤ A₁ * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hLsq hA1
      have hA2m : (q : ℝ) * (A₂ * (L : ℝ)) ≤ A₂ * (L : ℝ) ^ 2 := by
        calc (q : ℝ) * (A₂ * (L : ℝ)) ≤ (L : ℝ) * (A₂ * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hqL' (mul_nonneg hA2 (by linarith only [hL_ge1]))
          _ = A₂ * (L : ℝ) ^ 2 := by ring
      dsimp only [C_ext]; linarith only [hA1m,hA2m]
    obtain ⟨yq,vq,hyq_hol,hvq_hol,_,hyq_bd,hyq_real⟩ :=
      iterate_with_step_bounds hΩ hconv cd (w₀ := w₀) hr_min_pos hK_max_ge1
        (fun j hj U' y' v' hU' hy' hv' _ hyb hvb => by
          have hwj := inward_billiardIter hΩ hconv hw₀ j
          obtain ⟨y1,v1,hy1,hv1,hr1,hdev,hreal⟩ :=
            hstep_gen hwj hU' hy' hv'
              (fun z hz => (hyb z hz).trans_le (hr_step_ok j hj))
              (fun z hz => (hvb z hz).trans_le (hr_step_ok j hj))
          refine ⟨y1,v1,hy1,hv1,hr1,fun z hz => ?_,hreal⟩
          have hm_nn : 0 ≤ max ‖y' z - r2c (billiardIter Ω j w₀).1‖ ‖v' z - r2c (billiardIter Ω j w₀).2‖ :=
            le_trans (norm_nonneg _) (le_max_left _ _)
          exact ⟨(hdev z hz).1.trans (mul_le_mul_of_nonneg_right (hK_step_ok j hj) hm_nn),
            (hdev z hz).2.trans (mul_le_mul_of_nonneg_right (hK_step_ok j hj) hm_nn)⟩)
        hU hy_hol hv_hol hy_r0
        (fun z hz => (hy_bd z hz).trans_le hrad_le)
        (fun z hz => (hv_bd z hz).trans_le hrad_le)
    refine ⟨yq,vq,hyq_hol,hvq_hol,fun z hz => ?_,hyq_real⟩
    have hwq_inw := inward_billiardIter hΩ hconv hw₀ q
    have hrad_lt1 : Real.exp (-C_ext * (L : ℝ) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hC_ext,hL_ge1])
    have hy_diff : ‖yq z - y z‖ ≤ M_bd := by
      have hsp : yq z - y z = (yq z - r2c (billiardIter Ω q w₀).1) +
          (r2c (billiardIter Ω q w₀).1 - r2c w₀.1) + (r2c w₀.1 - y z) := by abel
      rw [hsp]
      have h1 : ‖yq z - r2c (billiardIter Ω q w₀).1‖ ≤ 1 := (hyq_bd z hz).1.le.trans hr_min_le1
      have h2 : ‖r2c (billiardIter Ω q w₀).1 - r2c w₀.1‖ ≤ D := by
        rw [← r2c_sub]; exact (norm_r2c_le _).trans (hD_diam _ hwq_inw.1.1 _ hw₀.1.1)
      have h3 : ‖r2c w₀.1 - y z‖ ≤ 1 := by
        rw [norm_sub_rev]; exact (hy_bd z hz).le.trans hrad_lt1
      have htri : ‖(yq z - r2c (billiardIter Ω q w₀).1) +
            (r2c (billiardIter Ω q w₀).1 - r2c w₀.1) + (r2c w₀.1 - y z)‖ ≤
          ‖yq z - r2c (billiardIter Ω q w₀).1‖ + ‖r2c (billiardIter Ω q w₀).1 - r2c w₀.1‖ +
            ‖r2c w₀.1 - y z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      dsimp only [M_bd]; linarith only [htri,h1,h2,h3]
    have hv_diff : ‖vq z - v z‖ ≤ M_bd := by
      have hsp : vq z - v z = (vq z - r2c (billiardIter Ω q w₀).2) +
          (r2c (billiardIter Ω q w₀).2 - r2c w₀.2) + (r2c w₀.2 - v z) := by abel
      rw [hsp]
      have h1 : ‖vq z - r2c (billiardIter Ω q w₀).2‖ ≤ 1 := (hyq_bd z hz).2.le.trans hr_min_le1
      have h2 : ‖r2c (billiardIter Ω q w₀).2 - r2c w₀.2‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [(norm_r2c_le _).trans hwq_inw.2.1.le,(norm_r2c_le _).trans hw₀.2.1.le])
      have h3 : ‖r2c w₀.2 - v z‖ ≤ 1 := by
        rw [norm_sub_rev]; exact (hv_bd z hz).le.trans hrad_lt1
      have htri : ‖(vq z - r2c (billiardIter Ω q w₀).2) +
            (r2c (billiardIter Ω q w₀).2 - r2c w₀.2) + (r2c w₀.2 - v z)‖ ≤
          ‖vq z - r2c (billiardIter Ω q w₀).2‖ + ‖r2c (billiardIter Ω q w₀).2 - r2c w₀.2‖ +
            ‖r2c w₀.2 - v z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      dsimp only [M_bd,D]; linarith only [htri,h1,h2,h3,le_max_left (1 : ℝ) (2 * RΩ)]
    exact ⟨hy_diff,hv_diff⟩

/-! ## Simultaneous grazing witness for all `1 ≤ q ≤ L` -/

/-- Grazing witness in `C_L`: there exist `K₀ > 0` and `c_w > 0` such that for every `L ≥ 1`
there is a real boundary state `w_*` with `inc Ω w_* = exp(-K₀ * L)` whose `q`-th iterate
has position displacement at least `c_w * exp(-K₀ * L)` simultaneously for all `1 ≤ q ≤ L`. -/
theorem grazing_witness {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hconv : Convex ℝ Ω) (hana : ∀ y ∈ frontier Ω, AnalyticAt ℝ (sd Ω) y) :
    ∃ (K₀ c_w : ℝ), 1 ≤ K₀ ∧ 0 < c_w ∧
      ∀ L : ℕ, 1 ≤ L →
        ∃ w : V d × V d, Inward Ω w ∧ inc Ω w = Real.exp (-K₀ * (L : ℝ)) ∧
          ∀ q : ℕ, 1 ≤ q → q ≤ L →
            c_w * Real.exp (-K₀ * (L : ℝ)) ≤ ‖(billiardIter Ω q w).1 - w.1‖ := by
  obtain ⟨k₀,c₁,C₁,c₂,C₂,hk₀,hc₁,hC₁,hc₂,hC₂,hcomp⟩ := chord_comparable_bounds hΩ hconv hana
  let C₂' : ℝ := max 1 C₂
  have hC₂' : 1 ≤ C₂' := le_max_left _ _
  let K₀ : ℝ := Real.log C₂' + 4
  have hK₀ : 1 ≤ K₀ := by dsimp only [K₀]; linarith [Real.log_nonneg hC₂']
  refine ⟨K₀,c₁ / 2,hK₀,by positivity,fun L hL => ?_⟩
  let b_L : ℝ := Real.exp (-K₀ * (L : ℝ))
  have hbL_pos : 0 < b_L := Real.exp_pos _
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hbL_lt1 : b_L < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  obtain ⟨y₀,hy₀⟩ := domain_frontier_nonempty hΩ
  let N₀ : V d := normal Ω y₀
  have hN₀ : ‖N₀‖ = 1 := normal_norm hΩ hy₀
  obtain ⟨v₀,hv₀1,hv₀_orth⟩ := exists_unit_ortho hΩ.1 N₀
  let u₀ : V d := Real.sqrt (1 - b_L ^ 2) • v₀ - b_L • N₀
  have h1mb : 0 ≤ 1 - b_L ^ 2 := by nlinarith
  have hu₀1 : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      dsimp only [u₀]
      rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hv₀1,mul_one,
        Real.sq_sqrt h1mb,norm_smul,Real.norm_eq_abs,abs_of_pos hbL_pos,hN₀,mul_one,
        real_inner_smul_left,real_inner_smul_right,hv₀_orth]
      ring
    nlinarith [norm_nonneg u₀]
  have hu₀_in : ⟪u₀, N₀⟫ = -b_L := by
    dsimp only [u₀]
    rw [inner_sub_left,real_inner_smul_left,hv₀_orth,mul_zero,zero_sub,
      real_inner_smul_left,real_inner_self_eq_norm_sq,hN₀,one_pow,mul_one]
  let w : V d × V d := (y₀, u₀)
  have hw_inw : Inward Ω w := ⟨hy₀,hu₀1,by dsimp only [w]; change ⟪u₀, N₀⟫ < 0; linarith⟩
  have hw_inc : inc Ω w = b_L := by unfold inc; dsimp only [w]; change -⟪u₀, N₀⟫ = b_L; linarith
  -- Upper bound on iterates' incidences: `inc Ω (billiardIter Ω j w) ≤ C₂' ^ j * b_L`
  have hinc_hi : ∀ j : ℕ, inc Ω (billiardIter Ω j w) ≤ C₂' ^ j * b_L := by
    intro j
    induction j with
    | zero => simpa [billiardIter] using hw_inc.le
    | succ j ih =>
      have hwj := inward_billiardIter hΩ hconv hw_inw j
      have hnext : billiardIter Ω (j + 1) w = billiardNext Ω (billiardIter Ω j w) := by
        simp [billiardIter,Function.iterate_succ_apply']
      rw [hnext,(inward_billiardNext hΩ hconv hwj).2]
      have hcm := (hcomp _ _ hwj.1 hwj.2.1 hwj.2.2).2.2.2
      calc ⟪(billiardIter Ω j w).2, normal Ω (billiardNext Ω (billiardIter Ω j w)).1⟫
          ≤ C₂ * inc Ω (billiardIter Ω j w) := hcm
        _ ≤ C₂' * (C₂' ^ j * b_L) := mul_le_mul (le_max_right _ _) ih (inc_pos_of_inward hwj).le (by linarith)
        _ = C₂' ^ (j + 1) * b_L := by rw [pow_succ']; ring
  -- Cumulative angular drift `‖u_j - u₀‖ ≤ 2 * j * C₂'^L * b_L ≤ 1 / 2` for `j ≤ L`
  have hstep_ang : ∀ j < L,
      ‖(billiardIter Ω (j + 1) w).2 - (billiardIter Ω j w).2‖ ≤ 2 * C₂' ^ L * b_L := by
    intro j hj
    have hwj := inward_billiardIter hΩ hconv hw_inw j
    have hwj1 := inward_billiardIter hΩ hconv hw_inw (j + 1)
    have hnext : billiardIter Ω (j + 1) w = billiardNext Ω (billiardIter Ω j w) := by
      simp [billiardIter,Function.iterate_succ_apply']
    have hdiff : (billiardIter Ω (j + 1) w).2 - (billiardIter Ω j w).2 =
        -(2 * inc Ω (billiardIter Ω (j + 1) w)) • normal Ω (billiardIter Ω (j + 1) w).1 := by
      rw [hnext,(inward_billiardNext hΩ hconv hwj).2]
      dsimp only [billiardNext,reflect]; module
    rw [hdiff,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (mul_pos two_pos (inc_pos_of_inward hwj1)),
      normal_norm hΩ hwj1.1,mul_one]
    have hpow : C₂' ^ (j + 1) ≤ C₂' ^ L := pow_le_pow_right₀ hC₂' (by omega)
    calc 2 * inc Ω (billiardIter Ω (j + 1) w)
        ≤ 2 * (C₂' ^ (j + 1) * b_L) := mul_le_mul_of_nonneg_left (hinc_hi (j + 1)) (by norm_num)
      _ ≤ 2 * (C₂' ^ L * b_L) := by gcongr
      _ = 2 * C₂' ^ L * b_L := by ring
  have hang_drift : ∀ j ≤ L, ‖(billiardIter Ω j w).2 - u₀‖ ≤ 1 / 2 := by
    have hsum_j : ∀ j ≤ L, ‖(billiardIter Ω j w).2 - u₀‖ ≤ (j : ℝ) * (2 * C₂' ^ L * b_L) := by
      intro j
      induction j with
      | zero => intro _; simp [billiardIter,w]
      | succ j ih =>
        intro hjL
        have htri : ‖(billiardIter Ω (j + 1) w).2 - u₀‖ ≤
            ‖(billiardIter Ω (j + 1) w).2 - (billiardIter Ω j w).2‖ + ‖(billiardIter Ω j w).2 - u₀‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le ((billiardIter Ω (j + 1) w).2 - (billiardIter Ω j w).2) ((billiardIter Ω j w).2 - u₀)
        have h1 := hstep_ang j (by omega)
        have h2 := ih (by omega)
        push_cast; linarith only [htri,h1,h2]
    intro j hjL
    have hCb : C₂' ^ L * b_L = Real.exp (-4 * (L : ℝ)) := by
      have h1 : C₂' ^ L = Real.exp ((L : ℝ) * Real.log C₂') := by
        rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by linarith),mul_comm]
      dsimp only [b_L,K₀]
      rw [h1,← Real.exp_add]; congr 1; ring
    have hexp4 : 4 * (L : ℝ) ≤ Real.exp (4 * (L : ℝ)) := by linarith [Real.add_one_le_exp (4 * (L : ℝ))]
    have h2L : 2 * (L : ℝ) * Real.exp (-4 * (L : ℝ)) ≤ 1 / 2 := by
      rw [show (-4 : ℝ) * (L : ℝ) = -(4 * (L : ℝ)) by ring,Real.exp_neg,← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      linarith only [hexp4]
    calc ‖(billiardIter Ω j w).2 - u₀‖
        ≤ (j : ℝ) * (2 * C₂' ^ L * b_L) := hsum_j j hjL
      _ ≤ (L : ℝ) * (2 * C₂' ^ L * b_L) := by gcongr
      _ = 2 * (L : ℝ) * Real.exp (-4 * (L : ℝ)) := by rw [← hCb]; ring
      _ ≤ 1 / 2 := h2L
  -- Every direction `u_j` (`j ≤ L`) has inner product `≥ 1 / 2` with `u₀`
  have hinner_ge : ∀ j ≤ L, (1 / 2 : ℝ) ≤ ⟪(billiardIter Ω j w).2, u₀⟫ := fun j hj => by
    have h1 : ⟪(billiardIter Ω j w).2, u₀⟫ = 1 + ⟪(billiardIter Ω j w).2 - u₀, u₀⟫ := by
      rw [inner_sub_left,real_inner_self_eq_norm_sq,hu₀1,one_pow]; ring
    have h2 := abs_real_inner_le_norm ((billiardIter Ω j w).2 - u₀) u₀
    rw [hu₀1,mul_one] at h2
    linarith only [h1,(abs_le.mp (h2.trans (hang_drift j hj))).1]
  -- Telescope position displacement `⟪y_q - y₀, u₀⟫ ≥ ℓ₀ / 2 ≥ (c₁ / 2) * b_L`
  refine ⟨w,hw_inw,hw_inc,fun q hq1 hqL => ?_⟩
  have hproj_sum : ∀ m ≤ L, 1 ≤ m →
      (c₁ / 2) * b_L ≤ ⟪(billiardIter Ω m w).1 - y₀, u₀⟫ := by
    intro m hmL hm1
    induction m with
    | zero => omega
    | succ m ih =>
      have hwm := inward_billiardIter hΩ hconv hw_inw m
      have hnext : billiardIter Ω (m + 1) w = billiardNext Ω (billiardIter Ω m w) := by
        simp [billiardIter,Function.iterate_succ_apply']
      have hstep_pos : (billiardIter Ω (m + 1) w).1 - (billiardIter Ω m w).1 =
          chordLen Ω (billiardIter Ω m w).1 (billiardIter Ω m w).2 • (billiardIter Ω m w).2 := by
        rw [hnext]; dsimp only [billiardNext]; module
      have hsplit : ⟪(billiardIter Ω (m + 1) w).1 - y₀, u₀⟫ =
          ⟪(billiardIter Ω m w).1 - y₀, u₀⟫ +
            chordLen Ω (billiardIter Ω m w).1 (billiardIter Ω m w).2 * ⟪(billiardIter Ω m w).2, u₀⟫ := by
        have : (billiardIter Ω (m + 1) w).1 - y₀ =
            ((billiardIter Ω m w).1 - y₀) + ((billiardIter Ω (m + 1) w).1 - (billiardIter Ω m w).1) := by abel
        rw [this,inner_add_left,hstep_pos,real_inner_smul_left]
      rw [hsplit]
      have hℓ_pos : 0 < chordLen Ω (billiardIter Ω m w).1 (billiardIter Ω m w).2 :=
        (chordLen_spec hΩ hconv hwm.1 hwm.2.1 hwm.2.2).1
      have hterm_nn : 0 ≤ chordLen Ω (billiardIter Ω m w).1 (billiardIter Ω m w).2 *
          ⟪(billiardIter Ω m w).2, u₀⟫ :=
        mul_nonneg hℓ_pos.le (by linarith only [hinner_ge m (by omega)])
      by_cases hm0 : m = 0
      · subst hm0
        simp only [billiardIter,Function.iterate_zero,id_eq,w,sub_self,inner_zero_left,zero_add]
        have hℓ0 : c₁ * b_L ≤ chordLen Ω y₀ u₀ := by
          have := (hcomp y₀ u₀ hw_inw.1 hw_inw.2.1 hw_inw.2.2).1
          rwa [show -⟪u₀, normal Ω y₀⟫ = b_L from hw_inc] at this
        have hu00 : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu₀1,one_pow]
        have hpos_cb : 0 < c₁ * b_L := mul_pos hc₁ hbL_pos
        rw [hu00,mul_one]; linarith only [hℓ0,hpos_cb]
      · linarith only [ih (by omega) (by omega),hterm_nn]
  have h1 := hproj_sum q hqL hq1
  have h2 := real_inner_le_norm ((billiardIter Ω q w).1 - y₀) u₀
  rw [hu₀1,mul_one] at h2
  exact h1.trans h2

end Analytic
end Weyl
