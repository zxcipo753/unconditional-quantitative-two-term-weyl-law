module

public import TwoTermWeylLawLean.TraceBound

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {d n : ℕ}


def piece {Ω : Set (V d)} (S : Set (V d)) (v : Space Ω) : Space Ω := by
  classical
  exact if h : MeasurableSet S then ((Lp.memLp v).indicator h.nullMeasurableSet).toLp _ else 0

theorem piece_eq {Ω S : Set (V d)} (hm : MeasurableSet S) (v : Space Ω) :
    ⇑(piece S v) =ᵐ[dx Ω] S.indicator ⇑v := by
  rw [piece,dite_eq_left hm]
  exact ((Lp.memLp v).indicator hm.nullMeasurableSet).coeFn_toLp

theorem piece_sq {Ω S : Set (V d)} (hm : MeasurableSet S) (v : Space Ω) :
    ‖piece S v‖^2 = ∫ x in S, ‖v x‖^2 ∂dx Ω := by
  rw [← L2_sq,← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [piece_eq hm v] with x hx
  by_cases h : x ∈ S <;> simp [hx,h]

theorem restrict_test {Ω S : Set (V d)} (hΩ : Domain Ω)
    {φ : Func d} (hφ : ContDiff ℝ ∞ φ) (hm : MeasurableSet S)
    (hs : tsupport φ ⊆ S) (v : Space Ω) :
    ⟪test Ω φ,v⟫ = ⟪test Ω φ,piece S v⟫ := by
  have ht := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hφ.continuous
  rw [test_eq ht,test_eq ht]
  apply integral_congr_ae
  filter_upwards [piece_eq hm v] with x hx
  by_cases h : x ∈ S
  · simp [hx,h]
  · simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) h)]

theorem bound_strip_pair {Ω S : Set (V d)} (hΩ : Domain Ω) (u : traceGraph Ω)
    (i : Fin d) {φ g : Func d} (hφ : ContDiff ℝ ∞ φ)
    (hg : Continuous g) (hm : MeasurableSet S) (hs : tsupport φ ⊆ S) {A : ℝ}
    (h1 : ∀ x, ‖φ x‖ ≤ ‖g x‖) (h2 : ∀ x, ‖partialAt i φ x‖ ≤ A * ‖g x‖) :
    ‖∫ x, u.val.2 x * φ x * weight Ω i x ∂area Ω‖^2 ≤
      2 * (‖u.val.1‖^2 + A^2 * ‖piece S (u.val.1 none)‖^2) *
        ∫ x in S, ‖g x‖^2 ∂dx Ω := by
  have ha := test_sq hΩ hφ hg hm hs (A := 1) (by simpa using h1)
  have hb := test_sq hΩ (smooth_partial hφ i) hg hm
    ((tsupport_fderiv_apply_subset ℝ (axis i)).trans hs) h2
  rw [one_pow,one_mul] at ha
  have hc := PiLp.norm_apply_le u.val.1 (some i)
  rw [← wallTest_eq hΩ i hφ.continuous,← u.property i φ hφ,
    restrict_test hΩ (smooth_partial hφ i) hm
      ((tsupport_fderiv_apply_subset ℝ (axis i)).trans hs)]
  let a := ‖test Ω φ‖ * ‖u.val.1 (some i)‖
  let b := ‖test Ω (partialAt i φ)‖ * ‖piece S (u.val.1 none)‖
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))) 2).trans ?_
  refine le_trans (b := 2 * (a^2 + b^2)) (by change (a+b)^2 ≤ _; nlinarith [sq_nonneg (a-b)]) ?_
  unfold a b
  rw [mul_pow,mul_pow, mul_assoc (2:ℝ) (_ + _),add_mul,mul_comm (‖u.val.1‖^2),
    mul_right_comm (A^2)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _) ((sq_nonneg _).trans ha))
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))) (by norm_num)

variable {Ω K : Set (V (n+1))} {i : Fin (n+1)} {y : V (n+1)}

theorem strip_test (hΩ : Domain Ω) (hk : IsCompact K) (hj : InjOn (proj i) K)
    (hs : K ⊆ frontier Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (he : frontier Ω ∩ closedBall y ρ ⊆ K) (hp : proj i '' closedBall y ρ ⊆ proj i '' K) :
    ∃ (k : Func (n+1)) (C : ℝ), ContDiff ℝ ∞ k ∧ (∀ x ∈ closedBall y (ρ/2), k x = 1) ∧
      0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∃ S : Set (V (n+1)), MeasurableSet S ∧
      (dx Ω).real S ≤ C / t ∧ ∀ u : traceGraph Ω,
        ∀ g : Plane n → ℂ, ContDiff ℝ ∞ g →
        ‖∫ x in K, (u.val.2 x * k x * weight Ω i x) * conj (g (proj i x)) ∂area Ω‖ ^ 2 ≤
          C * (‖u.val.1‖^2 / t + t * ‖piece S (u.val.1 none)‖^2) *
            ∫ x in K, ‖g (proj i x)‖ ^ 2 ∂area Ω := by
  let B : ContDiffBump y := ⟨ρ/2,ρ,by positivity,by linarith⟩
  obtain ⟨k,A,hA,hk',hks,hk1,hkn,hkd⟩ := smooth_cut B
  obtain ⟨D,hD,hd⟩ := thin_cut i hk hj
  obtain ⟨M,hM,hm⟩ := strip_sq hΩ i hk hs
  let L := 2*M*(1+(A+D)^2)
  let C := max L (M * (area Ω).real K)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨k,C,hk',hk1,hL.trans_le (le_max_left _ _),fun t ht => ?_⟩
  have ht' : 0 < t := by linarith
  obtain ⟨H,b,hH,hb,hb1,hbn,hbd,hbs⟩ := hd t⁻¹ (by positivity)
  let S := strip i K H t⁻¹
  refine ⟨S,strip_meas i hk hH _,?_,fun u g hg => ?_⟩
  · have hv := hm H hH t⁻¹ (by positivity) (fun _ => 1) continuous_const
    simp only [norm_one,one_pow,setIntegral_const,smul_eq_mul,mul_one] at hv
    refine hv.trans ?_
    rw [mul_right_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_max_right _ _) ht'.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show L ≤ C from le_max_left _ _) (by positivity))
      (integral_nonneg fun _ => sq_nonneg _))
  unfold L
  let G := Complex.conjCLE.toContinuousLinearMap ∘ g ∘ proj i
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
  have h := bound_strip_pair hΩ u i hφ hG.continuous (strip_meas i hk hH _) hsub h1 h2
  have heq : (∫ x in K, (u.val.2 x * k x * weight Ω i x) * conj (g (proj i x)) ∂area Ω) =
      ∫ x, u.val.2 x * φ x * weight Ω i x ∂area Ω := by
    rw [← integral_indicator hk.measurableSet]
    apply integral_congr_ae
    filter_upwards [wall_ae Ω] with x hx
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
      change _ = u.val.2 x * (k x * b x * conj (g (proj i x))) * _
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
    (by positivity : 0 ≤ 2 * (‖u.val.1‖^2 + ((A+D)*t)^2 * ‖piece S (u.val.1 none)‖^2))).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  calc
    _ = 2*M*(‖u.val.1‖^2 / t + (A+D)^2 * (t * ‖piece S (u.val.1 none)‖^2)) := by
      field_simp
    _ ≤ _ := by
      rw [mul_assoc (2*M),mul_add (1 + _)]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end Weyl.Boundary
