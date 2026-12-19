module
public import TwoTermWeylLawLean.R10SplitWeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


open Riesz
variable {w : V d → ℝ}

/-- Split a trace-zero weight into an interior term and an arbitrarily small
bulk term of uniformly bounded Dirichlet cost. -/
theorem split_zero (hΩ : Domain Ω) (hw : ContDiff ℝ ∞ w)
    (hz : ∀ y ∈ frontier Ω, w y = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → ∃ u v : V d → ℝ,
      ContDiff ℝ ∞ u ∧ tsupport u ⊆ Ω ∧ ContDiff ℝ ∞ v ∧
      (∀ y ∈ frontier Ω, v y = 0) ∧ (∀ x ∈ Ω, w x = u x+v x) ∧
      mass Ω (realCut v) ≤ η ∧ (∑ i, mass Ω (partialAt i (realCut v))) ≤ B := by
  obtain ⟨g,hg,hc,he⟩ := saturation
  obtain ⟨C,hC⟩ := hg.continuous.bounded_above_of_compact_support hc
  obtain ⟨A,hA⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv ℝ)
  obtain ⟨L,hL,hl⟩ := sup_slope hΩ hw
  have hV : 0 ≤ vol Ω := measureReal_nonneg
  refine ⟨d*(|A| * L)^2*vol Ω,by positivity,fun η hη => ?_⟩
  let r := Real.sqrt (η/(vol Ω*C^2+1))
  have hr : 0 < r := by unfold r; positivity
  let f := fun x => r⁻¹*w x
  let v := fun x => r*g (f x)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hw
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul (hg.comp hf)
  have hv' (x) (hx : |w x| ≤ r) : v x = w x := by
    have hh : |f x| ≤ 1 := by
      rw [show f x = r⁻¹*w x from rfl,abs_mul,abs_inv,abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ r⁻¹)).trans_eq (inv_mul_cancel₀ hr.ne')
    unfold v
    rw [he _ hh]
    unfold f
    field_simp
  obtain ⟨u,hu,hs,hadd⟩ := interior_part hΩ hw hz hv hr hv'
  refine ⟨u,v,hu,hs,hv,fun y hy => (hv' y (by rw [hz y hy,abs_zero]; exact hr.le)).trans
    (hz y hy),hadd,?_,derivative_cost hΩ hv ?_⟩
  · have := finite_dx hΩ.2.2.2.1
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const ((r*C)^2)) (Eventually.of_forall fun x => ?_)).trans ?_
    · change ‖(v x:ℂ)‖^2 ≤ _
      rw [Complex.norm_real,show v x = r*g (f x) from rfl,norm_mul,Real.norm_of_nonneg hr.le]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hC _) hr.le) 2
    rw [integral_const,smul_eq_mul,show (dx Ω).real univ = vol Ω by
      simp [dx,vol,Measure.real],mul_pow]
    have hq : r^2*(vol Ω*C^2+1) = η := by
      unfold r
      rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
    linarith only [hq,sq_nonneg r]
  intro i x hx
  have h₁ : HasFDerivAt f (r⁻¹ • fderiv ℝ w x) x :=
    (hw.differentiable (by simp) x).hasFDerivAt.const_smul (r⁻¹)
  have h₂ := ((hg.differentiable (by simp) (f x)).hasFDerivAt.comp x h₁).const_smul r
  unfold Upgrade58.NonlocalRobinTraceNorm.slope
  change |fderiv ℝ (r • (g ∘ f)) x (axis i)| ≤ _
  rw [h₂.fderiv]
  change |r * fderiv ℝ g (f x) (r⁻¹ • fderiv ℝ w x (axis i))| ≤ _
  rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ hr.ne',← Real.norm_eq_abs]
  exact ((fderiv ℝ g (f x)).le_opNorm _).trans
    (mul_le_mul ((hA _).trans (le_abs_self _)) (hl i x hx) (norm_nonneg _) (abs_nonneg _))


end Weyl.Fringe
