module
public import TwoTermWeylLawLean.FluxChart

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

namespace Flux

def DataAt (Ω : Set (V d)) (i : Fin d) (f : Func d) (P Q : ℝ) : Prop :=
  0 ≤ P ∧ 0 ≤ Q ∧ ∀ φ : Func d, ContDiff ℝ ∞ φ →
    ‖∫ x, f x * φ x * weight Ω i x ∂area Ω‖^2 ≤
      2 * (P * ‖test Ω φ‖^2 + Q * ‖test Ω (partialAt i φ)‖^2)

theorem flux_pair {S : Set (V d)} (hΩ : Domain Ω) {i : Fin d} {f : Func d} {P Q : ℝ}
    (hf : DataAt Ω i f P Q) {φ g : Func d} (hφ : ContDiff ℝ ∞ φ)
    (hg : Continuous g) (hm : MeasurableSet S) (hs : tsupport φ ⊆ S) {A : ℝ}
    (h1 : ∀ x, ‖φ x‖ ≤ ‖g x‖) (h2 : ∀ x, ‖partialAt i φ x‖ ≤ A * ‖g x‖) :
    ‖∫ x, f x * φ x * weight Ω i x ∂area Ω‖^2 ≤
      2 * (P + A^2 * Q) * ∫ x in S, ‖g x‖^2 ∂dx Ω := by
  have ha := test_sq hΩ hφ hg hm hs (A := 1) (by simpa using h1)
  have hb := test_sq hΩ (smooth_partial hφ i) hg hm
    ((tsupport_fderiv_apply_subset ℝ (axis i)).trans hs) h2
  rw [one_pow,one_mul] at ha
  refine (hf.2.2 φ hφ).trans ?_
  rw [mul_assoc,add_mul,mul_comm (A^2),mul_assoc Q]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ha hf.1) (mul_le_mul_of_nonneg_left hb hf.2.1)) (by norm_num)

variable {n : ℕ} {Ω K : Set (V (n+1))} {i : Fin (n+1)} {y : V (n+1)}

theorem axis_test (hΩ : Domain Ω) (hk : IsCompact K) (hj : InjOn (proj i) K)
    (hs : K ⊆ frontier Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (he : frontier Ω ∩ closedBall y ρ ⊆ K) (hp : proj i '' closedBall y ρ ⊆ proj i '' K) :
    ∃ (k : Func (n+1)) (C : ℝ), ContDiff ℝ ∞ k ∧ (∀ x ∈ closedBall y (ρ/2), k x = 1) ∧
      0 < C ∧ ∀ (f : Func (n+1)) (P Q : ℝ), DataAt Ω i f P Q → ∀ t : ℝ, 1 ≤ t →
        ∀ g : Plane n → ℂ, ContDiff ℝ ∞ g →
        ‖∫ x in K, (f x * k x * weight Ω i x) * conj (g (proj i x)) ∂area Ω‖ ^ 2 ≤
          C * (P / t + t * Q) *
            ∫ x in K, ‖g (proj i x)‖ ^ 2 ∂area Ω := by
  let B : ContDiffBump y := ⟨ρ/2,ρ,by positivity,by linarith⟩
  obtain ⟨k,A,hA,hk',hks,hk1,hkn,hkd⟩ := smooth_cut B
  obtain ⟨D,hD,hd⟩ := thin_cut i hk hj
  obtain ⟨M,hM,hm⟩ := strip_sq hΩ i hk hs
  refine ⟨k,2*M*(1+(A+D)^2),hk',hk1,by positivity,fun f P Q hf t ht g hg => ?_⟩
  have hp₀ := hf.1
  have hq₀ := hf.2.1
  have ht' : 0 < t := by linarith
  obtain ⟨H,b,hH,hb,hb1,hbn,hbd,hbs⟩ := hd t⁻¹ (by positivity)
  let G : Func (n+1) := Complex.conjCLE.toContinuousLinearMap ∘ g ∘ proj i
  have hG : ContDiff ℝ ∞ G :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hg.comp (proj i).contDiff)
  let φ := (k * b) * G
  have hφ : ContDiff ℝ ∞ φ := (hk'.mul hb).mul hG
  have hsub : tsupport φ ⊆ strip i K H t⁻¹ := by
    apply closure_minimal
    · intro x hx
      have h : k x * b x * G x ≠ 0 := hx
      have hxk := hks (subset_tsupport k (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
      have hxb := hbs x (subset_tsupport b (right_ne_zero_of_mul (left_ne_zero_of_mul h)))
      exact ⟨hp (mem_image_of_mem _ hxk),hxb⟩
    · exact (hk.image (proj i).continuous).isClosed.preimage (proj i).continuous |>.inter
        (isClosed_le (show Continuous fun x : V (n+1) => |x i - H (proj i x)| by fun_prop)
          continuous_const)
  have h1 (x) : ‖φ x‖ ≤ ‖G x‖ := by
    simp only [φ,Pi.mul_apply,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hkn _)).trans (hbn _))
  have h2 (x) : ‖partialAt i φ x‖ ≤ ((A+D)*t) * ‖G x‖ := by
    have hz : fderiv ℝ G x (axis i) = 0 := by
      unfold G
      rw [fderiv_comp x (Complex.conjCLE.toContinuousLinearMap.differentiableAt)
        ((hg.comp (proj i).contDiff).differentiable (by simp) _),
        fderiv_comp x (hg.differentiable (by simp) _) (proj i).differentiableAt,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
        (proj i).fderiv,proj_axis,map_zero,map_zero]
    have h₀ := (hk'.differentiable (by simp) x).hasFDerivAt.mul
      (hb.differentiable (by simp) x).hasFDerivAt
    rw [partialAt,(h₀.mul (hG.differentiable (by simp) x).hasFDerivAt).fderiv]
    change ‖k x * b x * fderiv ℝ G x (axis i) +
      G x * (k x * partialAt i b x + b x * partialAt i k x)‖ ≤ _
    rw [hz,mul_zero,zero_add,norm_mul,mul_comm ‖G x‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have ha : ‖partialAt i k x‖ ≤ A := by
      simpa [partialAt,axis] using ((fderiv ℝ k x).le_opNorm (axis i)).trans
        (mul_le_mul_of_nonneg_right (hkd x) (norm_nonneg _))
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have hd' := (inv_mul_le_iff₀ ht').mp (hbd x)
    refine (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hkn _))
      (mul_le_of_le_one_left (norm_nonneg _) (hbn _))).trans ?_
    nlinarith
  have h := flux_pair hΩ hf hφ hG.continuous (strip_meas i hk hH _) hsub h1 h2
  have heq : (∫ x in K, (f x * k x * weight Ω i x) * conj (g (proj i x)) ∂area Ω) =
      ∫ x, f x * φ x * weight Ω i x ∂area Ω := by
    rw [← integral_indicator hk.measurableSet]
    apply integral_congr_ae
    filter_upwards [wall_ae Ω] with x hx
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
      change _ = f x * (k x * b x * conj (g (proj i x))) * _
      rw [hb1 x h]; ring
    · have hz : k x = 0 := by
        by_contra hn
        exact h (he ⟨hx,hks (subset_tsupport k hn)⟩)
      simp [h,φ,hz]
  rw [heq]
  refine h.trans ?_
  simp only [G,Function.comp_apply,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,
    Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_left (hm H hH t⁻¹ (by positivity) g hg.continuous)
    (by positivity : 0 ≤ 2 * (P + ((A+D)*t)^2 * Q))).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  calc
    _ = 2*M*(P / t + (A+D)^2 * (t * Q)) := by
      field_simp
    _ ≤ _ := by
      rw [mul_assoc (2*M),mul_add (1 + _)]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem axis_local {Ω : Set (V (n+1))} (hΩ : Domain Ω)
    {y : V (n+1)} (hy : y ∈ frontier Ω) (hi : normal Ω y i ≠ 0) :
    ∃ U ∈ 𝓝[frontier Ω] y, ∃ C : ℝ, 0 < C ∧ ∀ (w : Func (n+1)) (P Q : ℝ),
      MemLp w 2 (area Ω) → DataAt Ω i w P Q → ∀ t : ℝ, 1 ≤ t →
      (∫ x in U, ‖w x‖^2 ∂area Ω) ≤ C * (P/t + t*Q) := by
  obtain ⟨K,a,ρ,hk,hs,ha,hρ,hj,hw,he,hp⟩ := axis_chart hΩ hy hi
  obtain ⟨k,C,hk',hk1,hC,h⟩ := axis_test hΩ hk hj hs hρ he hp
  let U := frontier Ω ∩ closedBall y (ρ/2)
  have hu : U ⊆ K := fun _ hx =>
    he ⟨hx.1,closedBall_subset_closedBall (half_le_self hρ.le) hx.2⟩
  have hm : MeasurableSet U := isClosed_frontier.measurableSet.inter measurableSet_closedBall
  refine ⟨U,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds y (half_pos hρ))),C/a^2,by positivity,fun w P Q hmem hw₀ t ht => ?_⟩
  have hp₀ := hw₀.1
  have hq₀ := hw₀.2.1
  let f := fun x => w x * k x * weight Ω i x
  have hf : MemLp f 2 (area Ω) := by
    obtain ⟨M,hM⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      hk'.continuous.continuousOn
    apply MemLp.of_le_mul (hmem)
      (((hmem).aestronglyMeasurable.mul
        hk'.continuous.aestronglyMeasurable).mul (weight_meas Ω i).aestronglyMeasurable) (c := M)
    filter_upwards [wall_ae Ω,weight_bound hΩ i] with x hx hw'
    change ‖w x * k x * weight Ω i x‖ ≤ _
    rw [norm_mul,norm_mul,mul_comm M]
    exact (mul_le_of_le_one_right (by positivity) hw').trans
      (mul_le_mul_of_nonneg_left (hM x hx.1) (norm_nonneg _))
  have hh := dual_estimate hΩ hk hj (hf.restrict K) (D :=
    C * (P / t + t * Q)) (by positivity) (h w P Q hw₀ t ht)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← integral_mul_const]
  refine le_trans ?_ hh
  refine le_trans (b := ∫ x in U, ‖f x‖ ^ 2 ∂area Ω) ?_
    (integral_mono_measure (Measure.restrict_mono hu le_rfl)
      (Eventually.of_forall fun _ => sq_nonneg _) hf.norm.integrable_sq.restrict)
  refine integral_mono_ae ((hmem).norm.integrable_sq.restrict.mul_const _)
    hf.norm.integrable_sq.restrict ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  dsimp only [f]
  rw [hk1 x hx.2,mul_one,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (hw x (hu hx)) 2) (sq_nonneg _)


end Flux
end Weyl.Strain
