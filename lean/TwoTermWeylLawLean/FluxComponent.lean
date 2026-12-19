module
public import TwoTermWeylLawLean.FluxOblique

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

namespace Flux

theorem recover {μ : Measure (V d)} {f g : Func d} {c b M : ℝ} (hb : 0 < b)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ a : ℝ, |a| = b → (∫ x, ‖(c:ℂ) * f x + (a:ℂ) * g x‖^2 ∂μ) ≤ M) :
    (∫ x, ‖g x‖^2 ∂μ) ≤ M / b^2 := by
  let F := fun (a : ℝ) x => (c:ℂ)*f x + (a:ℂ)*g x
  have hi (a) : MemLp (F a) 2 μ := (hf.const_mul _).add (hg.const_mul _)
  rw [le_div_iff₀ (by positivity),← integral_mul_const]
  have aux : (∫ x, ‖g x‖^2*b^2 ∂μ) ≤
      ∫ x, (‖F b x‖^2 + ‖F (-b) x‖^2)/2 ∂μ := by
    apply integral_mono (hg.norm.integrable_sq.mul_const _)
      (((hi b).norm.integrable_sq.add (hi (-b)).norm.integrable_sq).div_const _)
    intro x
    have he : F b x - F (-b) x = 2*(b:ℂ)*g x := by simp only [F,Complex.ofReal_neg]; ring
    have hn := norm_sub_le (F b x) (F (-b) x)
    rw [he,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_of_nonneg hb.le] at hn
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (‖F b x‖ - ‖F (-b) x‖),
      pow_le_pow_left₀ (by positivity) hn 2]
  rw [integral_div,integral_add (hi b).norm.integrable_sq (hi (-b)).norm.integrable_sq] at aux
  unfold F at aux
  linarith [h b (abs_of_pos hb),h (-b) (by rw [abs_neg,abs_of_pos hb])]


def Control (Ω U : Set (V d)) (j : Fin d) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : VectorField d, (∀ i, H1 Ω (u.entry i)) → ∀ t : ℝ, 1 ≤ t →
    (∫ x in U, ‖(u.entry j).tr x‖^2 ∂area Ω) ≤ C * (strain Ω u/t + t*velocityMass Ω u)

theorem component (hΩ : Domain Ω) {y : V d} (hy : y ∈ frontier Ω) (j : Fin d) :
    ∃ U ∈ 𝓝[frontier Ω] y, Control Ω U j := by
  obtain ⟨i,hi⟩ : ∃ i, normal Ω y i ≠ 0 := by
    by_contra! h
    have hz : normal Ω y = 0 := by ext k; exact h k
    simpa [hz] using normal_norm hΩ hy
  let b := |normal Ω y i|/2
  have hb : 0 < b := half_pos (abs_pos.mpr hi)
  have hn (a : ℝ) (ha : |a| = b) :
      inner ℝ (normal Ω y) (direction i j 1 a) ≠ 0 := by
    simp [direction,inner_add_right,inner_smul_right,axis,
      EuclideanSpace.inner_single_right]
    intro he
    have hl : |normal Ω y j| ≤ 1 := (PiLp.norm_apply_le _ _).trans_eq (normal_norm hΩ hy)
    have hm : |normal Ω y i| ≤ b := by
      rw [eq_neg_of_add_eq_zero_left he,abs_neg,abs_mul,ha]
      exact mul_le_of_le_one_right hb.le hl
    unfold b at *
    linarith
  obtain ⟨U,hU,C,hC,h⟩ := combined hΩ hy i j 1 b (hn _ (abs_of_pos hb))
  obtain ⟨V,hV,K,hK,h'⟩ := combined hΩ hy i j 1 (-b) (hn _ (by rw [abs_neg,abs_of_pos hb]))
  refine ⟨U ∩ V,inter_mem hU hV,(C+K)/b^2,by positivity,fun u hu t ht => ?_⟩
  rw [div_mul_eq_mul_div]
  have hm (k) := (hu k).2.1
  apply recover (c := 1) hb ((hm i).restrict _) ((hm j).restrict _)
  intro a ha
  have hi' : MemLp (fun x => ((1:ℝ):ℂ)*(u.entry i).tr x + (a:ℂ)*(u.entry j).tr x)
      2 (area Ω) := ((hm i).const_mul _).add ((hm j).const_mul _)
  have hp := strain_nonneg Ω u
  have hv := velocity_nonneg Ω u
  have ht' : 0 < t := by linarith
  rcases (abs_eq hb.le).mp ha with rfl|rfl
  · refine (integral_mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
      (Eventually.of_forall fun _ => sq_nonneg _) hi'.norm.integrable_sq.restrict).trans ?_
    exact (h u hu t ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hK.le) (by positivity))
  · refine (integral_mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
      (Eventually.of_forall fun _ => sq_nonneg _) hi'.norm.integrable_sq.restrict).trans ?_
    exact (h' u hu t ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (by positivity))

end Flux

end Weyl.Strain
