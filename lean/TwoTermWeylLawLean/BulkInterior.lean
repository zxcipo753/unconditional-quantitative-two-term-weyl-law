module

public import TwoTermWeylLawLean.BulkDual

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet

variable {d : ℕ} {Ω : Set (V d)}

theorem mul_op (hΩ : Domain Ω) {k : Func d} (hk : Continuous k) :
    ∃ M : Space Ω →L[ℂ] Space Ω, ∀ u : Space Ω, ⇑(M u) =ᵐ[dx Ω] k * ⇑u := by
  obtain ⟨C,hC⟩ := hΩ.2.2.2.1.isCompact_closure.exists_bound_of_continuousOn hk.continuousOn
  have ha (u : Space Ω) : ∀ᵐ x ∂dx Ω, ‖(k * ⇑u) x‖ ≤ C * ‖u x‖ := by
    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)
  have hm (u : Space Ω) : MemLp (k * ⇑u) 2 (dx Ω) :=
    MemLp.of_le_mul (Lp.memLp u) (hk.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable)
      (ha u)
  let f := fun u => (hm u).toLp _
  have hf (u) : ⇑(f u) =ᵐ[dx Ω] k * ⇑u := (hm u).coeFn_toLp
  let L : Space Ω →ₗ[ℂ] Space Ω :=
    { toFun := f
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hf (u+v),Lp.coeFn_add u v,Lp.coeFn_add (f u) (f v),hf u,hf v]
          with x a b c e g
        rw [a,c,Pi.add_apply,e,g,Pi.mul_apply,b,Pi.add_apply,mul_add]; rfl
      map_smul' := by
        intro z u
        apply Lp.ext
        change ⇑(f (z • u)) =ᵐ[dx Ω] ⇑(z • f u)
        filter_upwards [hf (z • u),Lp.coeFn_smul z u,Lp.coeFn_smul z (f u),hf u] with x a b c e
        simp [a,c,e,b,mul_left_comm] }
  have hl (u) : ‖L u‖ ≤ C * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hf u,ha u] with x hx hh
    exact (congrArg norm hx).le.trans hh
  exact ⟨L.mkContinuous C hl,hf⟩

theorem localize (hΩ : Domain Ω) {k : Func d} (hk : ContDiff ℝ ∞ k)
    (hz : ∀ x ∈ frontier Ω, k x = 0) :
    ∃ L : bulk Ω →L[ℂ] graph Ω, ∀ u, ⇑(incl Ω (L u)) =ᵐ[dx Ω] k * ⇑(inc Ω u) := by
  obtain ⟨M,hM⟩ := mul_op hΩ hk.continuous
  choose N hN using fun i => mul_op hΩ (smooth_partial hk i).continuous
  let B : Option (Fin d) → bulk Ω →L[ℂ] Space Ω
    | none => M.comp (inc Ω)
    | some i => (M.comp ((PiLp.proj 2 _ (some i)).comp (bulk Ω).subtypeL)) +
        (N i).comp (inc Ω)
  let L : bulk Ω →L[ℂ] Data Ω :=
    { toFun := fun u => WithLp.toLp 2 fun j => B j u
      map_add' := by intro u v; ext1 j; exact map_add (B j) u v
      map_smul' := by intro a u; ext1 j; exact map_smul (B j) a u
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (B j).continuous) }
  have hl (u : bulk Ω) : L u ∈ graph Ω := by
    intro i φ hφ
    let v := u.val (some i)
    let w := inc Ω u
    have hh := bulk_test hΩ u i (φ := k * φ) (hk.mul hφ) (fun x hx => by simp [hz x hx])
    have he {g : Func d} (hg : ContDiff ℝ ∞ g) := bounded_memLp hΩ.2.2.1
      hΩ.2.2.2.1 hg.continuous
    have ht : partialAt i (k * φ) = k * partialAt i φ + partialAt i k * φ := by
      ext x
      rw [partialAt,((hk.differentiable (by simp) x).hasFDerivAt.mul
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
      change k x * partialAt i φ x + φ x * partialAt i k x = _
      simp [mul_comm]
    rw [test_eq (φ := k * φ) (he (hk.mul hφ)),ht,test_eq (φ := k * partialAt i φ + partialAt i k * φ) (he ((hk.mul (smooth_partial hφ i)).add
      ((smooth_partial hk i).mul hφ)))] at hh
    change ⟪test Ω φ,M v + N i w⟫ + ⟪test Ω (partialAt i φ),M w⟫ = _
    have ha : Integrable (fun x => (M v + N i w) x * φ x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he hφ)
    have hb : Integrable (fun x => M w x * partialAt i φ x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he (smooth_partial hφ i))
    have hc : Integrable (fun x => u.val (some i) x * (k*φ) x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he (hk.mul hφ))
    have hd : Integrable (fun x => inc Ω u x *
        (k * partialAt i φ + partialAt i k * φ) x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he ((hk.mul (smooth_partial hφ i)).add
        ((smooth_partial hk i).mul hφ)))
    rw [← integral_add hc hd] at hh
    rw [test_eq (he hφ),test_eq (he (smooth_partial hφ i)),← integral_add ha hb,← hh]
    apply integral_congr_ae
    filter_upwards [hM v,hN i w,hM w,Lp.coeFn_add (M v) (N i w)] with x hv hn hw hadd
    rw [hadd,Pi.add_apply,hv,hn,hw]
    simp only [v,w,Pi.mul_apply,Pi.add_apply]
    ring
  exact ⟨L.codRestrict _ hl,fun u => hM (inc Ω u)⟩

theorem interior_limit (hΩ : Domain Ω) [CompleteSpace (bulk Ω)] (u : ℕ → bulk Ω)
    (hu : ∀ n, ‖u n‖ ≤ 2)
    (hw : ∀ z : bulk Ω, Tendsto (fun n => ⟪z,u n⟫) atTop (𝓝 0))
    {K : Set (V d)} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ L : bulk Ω →L[ℂ] graph Ω,
      (∀ v : bulk Ω, ∀ᵐ x ∂dx Ω, x ∈ K → incl Ω (L v) x = inc Ω v x) ∧
      Tendsto (fun n => ‖incl Ω (L (u n))‖) atTop (𝓝 0) := by
  obtain ⟨k,hk',_,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hΩ.2.2.1 hk.isClosed hs
  obtain ⟨L,hL⟩ := localize hΩ (Complex.ofRealCLM.contDiff.comp hk') (by
    intro x hx
    have hh : x ∉ Function.support k := by rw [he]; exact outside_frontier hΩ.2.2.1 hx
    simp [Function.notMem_support.mp hh])
  refine ⟨L,fun v => ?_,?_⟩
  · filter_upwards [hL v] with x hx h
    simp [hx,(h1 x).mp h]
  let a : ℂ := (1 + ‖L‖ : ℝ)
  have ha : ‖a‖ = 1 + ‖L‖ := by rw [show a = _ from rfl,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hp : 0 < ‖a‖ := by rw [ha]; positivity
  have ht := strong_of_weak hΩ.2.2.1 hΩ.2.2.2.1 (fun j => a⁻¹ • L (u j))
    (fun j => by
      rw [norm_smul,norm_inv,inv_mul_le_iff₀ hp,ha]
      exact (L.le_opNorm _).trans (by nlinarith [hu j,norm_nonneg L]))
    (fun z => by
      have ht := (hw (L.adjoint z)).const_mul a⁻¹
      rw [mul_zero] at ht
      exact ht.congr' (Eventually.of_forall fun j => by
        change a⁻¹ * ⟪L.adjoint z,u j⟫ = ⟪z,a⁻¹ • L (u j)⟫
        rw [ContinuousLinearMap.adjoint_inner_left]
        exact (inner_smul_right z (L (u j)) a⁻¹).symm))
  have ht' := ht.norm.const_mul ‖a‖
  simpa only [map_smul,norm_smul,norm_inv,← mul_assoc,mul_inv_cancel₀ hp.ne',
    one_mul,norm_zero,mul_zero] using ht'

end Weyl.Boundary
