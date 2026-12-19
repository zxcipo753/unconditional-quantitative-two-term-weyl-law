module

public import TwoTermWeylLawLean.Upgrade58.ImpactMoment
public import TwoTermWeylLawLean.Upgrade58.Angular
public import TwoTermWeylLawLean.DirichletFourier

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {s p : ℝ}

/-- Directions lost because of excessive impact count in either time direction. -/
def excess (Ω : Set (V d)) (L : ℕ) (T : ℝ) (z : State d) : Prop :=
  ∃ w, (w = z ∨ w = reverse z) ∧ ∃ o, Regular Ω w o ∧ ∃ n : ℕ, L < n ∧ o.t n ≤ 5*T

def goodDirections (Ω : Set (V d)) (B : ℕ → Set (State d)) (L : ℕ)
    (T : ℝ) (x : V d) : Set (Dir d) :=
  {v | (x,v) ∉ B L ∧ ¬excess Ω L T (x,v)}

theorem section_majorant (hΩ : Domain Ω) {B : ℕ → Set (State d)} {C : ℝ}
    (hB : ∀ L, MeasurableSet (B L))
    (hb : ∀ L : ℕ, 1 ≤ L → (liouville Ω).real (B L) ≤ C / (L:ℝ)^7) :
    ∃ A : V d → ℝ, Integrable A (dx Ω) ∧ ∀ᵐ x ∂dx Ω, 0 ≤ A x ∧
      ∀ L : ℕ, ∀ p : ℝ, p ≤ 3 → 1 ≤ L →
        (L:ℝ)^p * (directions d).real (Prod.mk x ⁻¹' B L) ≤ A x := by
  have : IsFiniteMeasure (dx Ω) := Dirichlet.finite_dx hΩ.2.2.2.1
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  let f := fun L => (B L).indicator (fun _ => (1:ℝ))
  have hi (L) : Integrable (f L) ((dx Ω).prod (directions d)) :=
    (integrable_const _).indicator (hB L)
  have he (L : ℕ) (x : V d) : (∫ v, f L (x,v) ∂directions d) =
      (directions d).real (Prod.mk x ⁻¹' B L) := by
    rw [← integral_indicator_one (measurable_prodMk_left (hB L))]
    rfl
  refine exceptional_majorant (B := fun L x => (directions d).real (Prod.mk x ⁻¹' B L))
    ?_ (fun _ _ => measureReal_nonneg) (C := C) ?_
  · intro L
    simp_rw [← he]
    exact (hi L).integral_prod_left
  · intro L hL
    simp_rw [← he]
    rw [← integral_prod _ (hi L)]
    unfold f
    rw [integral_indicator (hB L),setIntegral_const,smul_eq_mul,mul_one]
    exact hb L hL

/-- The angular estimate of §16.4 has one conull set of base points for
all integer scales and all real follow times. The excluded sets need only
satisfy the volume bound, since measurable supersets retain the same cost. -/
theorem good_mass (hΩ : Domain Ω) (hs : 0 < s) (hp : 2 < p) (hp' : p < 3)
    {B : ℕ → Set (State d)} {C : ℝ}
    (hb : ∀ L : ℕ, 1 ≤ L → (liouville Ω).real (B L) ≤ C / (L:ℝ)^7) :
    ∃ A : V d → ℝ, Integrable A (dx Ω) ∧ ∀ᵐ x ∂dx Ω, 1 ≤ A x ∧
      ∀ L : ℕ, 1 ≤ L → ∀ T : ℝ, s ≤ T →
        (directions d).real (goodDirections Ω B L T x)ᶜ ≤ A x * (T / L)^p := by
  have : IsFiniteMeasure (dx Ω) := Dirichlet.finite_dx hΩ.2.2.2.1
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  let F := fun L => toMeasurable (liouville Ω) (B L)
  have hF : ∀ L : ℕ, 1 ≤ L → (liouville Ω).real (F L) ≤ C / (L:ℝ)^7 := by
    intro L hL
    simpa [F,measureReal_def] using hb L hL
  obtain ⟨A,hA,ha⟩ := section_majorant hΩ (fun _ => measurableSet_toMeasurable _ _) hF
  obtain ⟨G,_,hi,hn,he⟩ := impact_moment hΩ hp hp'
  unfold liouville at hi he
  let H := fun x => ∫ v, G (x,v) ∂directions d
  let K := 5 + 1/s
  have hk : 0 < K := by unfold K; positivity
  have hh : Integrable H (dx Ω) := hi.integral_prod_left
  refine ⟨fun x => 1 + (A x + H x) * K^p,(integrable_const _).add ((hA.add hh).mul_const _),?_⟩
  filter_upwards [ha,hi.prod_right_ae,Measure.ae_ae_of_ae_prod he] with x hx hg h
  have hH : 0 ≤ H x := integral_nonneg fun _ => hn _
  refine ⟨le_add_of_nonneg_right (mul_nonneg (add_nonneg hx.1 hH) (by positivity)),?_⟩
  intro L hL T ht
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have ht' := hs.trans_le ht
  have hkt : 5*T+1 ≤ K*T := by
    unfold K
    rw [add_mul,one_div]
    exact add_le_add le_rfl ((inv_mul_cancel₀ hs.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left ht (by positivity)))
  have h₁ : 1 ≤ K*T := by linarith
  let U := (Prod.mk x ⁻¹' F L) ∪ {v | ((L:ℝ)/(K*T))^p ≤ G (x,v)}
  have hm : (directions d).real (goodDirections Ω B L T x)ᶜ ≤ (directions d).real U := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [h] with v hv
    intro hv'
    by_cases hvB : (x,v) ∈ B L
    · exact Or.inl (subset_toMeasurable _ _ hvB)
    have hq : excess Ω L T (x,v) := by
      by_contra hn'
      exact hv' ⟨hvB,hn'⟩
    obtain ⟨w,hw,o,ho,n,hn',htn⟩ := hq
    refine Or.inr (le_trans ?_ (hv w hw o ho (5*T) (by positivity) n htn))
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    exact div_le_div₀ (by positivity) (by exact_mod_cast hn'.le) (by positivity) hkt
  have hu : (directions d).real U ≤ (A x + H x) * (K*T / L)^p := by
    simpa only [compl_compl] using angular_loss (G := Uᶜ) hL' h₁ (by linarith : 0 ≤ p)
      hg (fun _ => hn _) (hx.2 L p hp'.le hL) (by rw [compl_compl])
  refine (hm.trans hu).trans ?_
  rw [mul_div_assoc,Real.mul_rpow hk.le (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end Weyl.Upgrade58
