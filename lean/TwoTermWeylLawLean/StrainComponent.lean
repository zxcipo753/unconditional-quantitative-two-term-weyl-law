module
public import TwoTermWeylLawLean.StrainDirection
public import TwoTermWeylLawLean.StrainCone

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

theorem recover {f g : Func d} {c b M : ℝ} (hb : 0 < b)
    (hf : MemLp f 2 (dx U)) (hg : MemLp g 2 (dx U))
    (h : ∀ a : ℝ, |a| = b → (∫ x in U, ‖(c:ℂ) * f x + (a:ℂ) * g x‖^2) ≤ M) :
    (∫ x in U, ‖g x‖^2) ≤ M / b^2 := by
  let F := fun (a : ℝ) x => (c:ℂ)*f x + (a:ℂ)*g x
  have hi (a) : MemLp (F a) 2 (dx U) := (hf.const_mul _).add (hg.const_mul _)
  rw [le_div_iff₀ (by positivity),← integral_mul_const]
  have aux : (∫ x in U, ‖g x‖^2*b^2) ≤
      ∫ x in U, (‖F b x‖^2 + ‖F (-b) x‖^2)/2 := by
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
  unfold dx at hi
  rw [integral_div,integral_add (hi b).norm.integrable_sq (hi (-b)).norm.integrable_sq] at aux
  unfold F at aux
  linarith [h b (abs_of_pos hb),h (-b) (by rw [abs_neg,abs_of_pos hb])]

def Controls (Ω U : Set (V d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ (w : Fin d → bulk Ω) (v : Fin d → Space Ω) (A B : ℝ),
      (∀ k, ‖v k‖ ≤ A) → (∀ k l, ‖symm w k l‖ ≤ B) →
      (∀ k, ∀ᵐ x ∂dx Ω, t ≤ sd Ω x → v k x = inc Ω (w k) x) →
      ∀ j, (∫ x in U, ‖inc Ω (w j) x‖^2 ∂dx Ω) ≤ C * (A^2 + t^2 * B^2)

theorem local_control (hΩ : Domain Ω) {y : V d} (hy : y ∈ closure Ω) :
    ∃ W ∈ 𝓝 y, Controls Ω W := by
  obtain ⟨i,c,r,p,U,ho,hs,hu,hr,hp,hd⟩ := shift_depth hΩ hy
  obtain ⟨W,hw,hw'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  let b := p/4
  let m := |c| + b
  let n := m^2 * (2/p)
  have hb : 0 < b := by unfold b; positivity
  have hm : 0 < m := by unfold m; positivity
  refine ⟨W,hw,2*(m^2+n^2)/b^2,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show 0 < r*p/2 by positivity)] with t ht
  intro w v A B ha hB hv j
  have ht' : 0 < t := ht.1
  have h₁ : 2*t/p ≤ r := (div_le_iff₀ hp).mpr (by linarith [ht.2])
  have h₂ : 0 < 2*t/p := by positivity
  have hc (a : ℝ) (ha' : |a| = b) (s) (h : s ∈ Ioc 0 (2*t/p)) (x) (hx : x ∈ closure U) :
      p/2*s ≤ sd Ω (x + s • (c • axis i + a • axis j)) :=
    cone ha'.le h.1 i j c (hd s ⟨h.1,h.2.trans h₁⟩ x hx)
  have hu' (k) : MemLp (inc Ω (w k)) 2 (dx U) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono hs le_rfl)
  unfold dx
  rw [Measure.restrict_restrict' hΩ.2.2.1.measurableSet]
  refine (integral_mono_measure (Measure.restrict_mono hw' le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) (hu' j).norm.integrable_sq).trans ?_
  refine (recover (c := c) (M := (m*A+m^2*B*(2*t/p))^2) hb (hu' i) (hu' j) ?_).trans ?_
  · intro a ha'
    have hin (s) (h : s ∈ Ioc 0 (2*t/p)) (x) (hx : x ∈ closure U) :
        x + s • (c • axis i + a • axis j) ∈ Ω :=
      (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mp
        ((mul_pos (half_pos hp) h.1).trans_le (hc a ha' s h x hx))
    unfold m
    rw [← ha']
    apply combined_bound w v hΩ ho hs i j c a h₂ hin _ ha hB
    intro k
    filter_upwards [hv k] with x hx
    rintro ⟨z,hz,rfl⟩
    apply hx
    exact le_trans (by field_simp; exact le_rfl : t ≤ p/2*(2*t/p))
      (hc a ha' _ ⟨h₂,le_rfl⟩ z hz)
  · rw [div_mul_eq_mul_div,show m^2*B*(2*t/p) = n*(t*B) by unfold n; ring]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [sq_nonneg (m*A-n*(t*B)),sq_nonneg (n*A),sq_nonneg (m*(t*B))]

end Weyl.Strain
