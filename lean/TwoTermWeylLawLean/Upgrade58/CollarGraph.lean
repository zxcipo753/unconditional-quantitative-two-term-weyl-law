module
public import TwoTermWeylLawLean.Upgrade58.NaturalWeighted
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem cut_graph (hΩ : Domain Ω) {k : Func d} (hk : ContDiff ℝ ∞ k)
    (h1 : ∀ y ∈ frontier Ω, k y = 1) (hb : ∀ y, ‖k y‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : traceGraph Ω, ∃ w : traceGraph Ω,
      w.val.2 = u.val.2 ∧ ⇑(w.val.1 none) =ᵐ[dx Ω] k * ⇑(u.val.1 none) ∧
      ‖w.val.1‖^2 ≤ 2*‖u.val.1‖^2 + B*‖u.val.1 none‖^2 := by
  obtain ⟨M,hM⟩ := mul_op hΩ hk.continuous
  choose N hN using fun i => mul_op hΩ (smooth_partial hk i).continuous
  have hm (x : Space Ω) : ‖M x‖ ≤ ‖x‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hM x] with y hy
    rw [hy,Pi.mul_apply,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb y)
  refine ⟨∑ i, 2*‖N i‖^2, Finset.sum_nonneg fun _ _ => by positivity,fun u => ?_⟩
  let w := u.val.1 none
  let v := fun i => u.val.1 (some i)
  let a : Data Ω := WithLp.toLp 2 (fun j => match j with
    | none => M w
    | some i => M (v i) + N i w)
  have ha : (a,u.val.2) ∈ traceGraph Ω := by
    intro i φ hφ
    have he {g : Func d} (hg : ContDiff ℝ ∞ g) := bounded_memLp hΩ.2.2.1
      hΩ.2.2.2.1 hg.continuous
    have hh := graph_eq hΩ u i (hk.mul hφ)
    have ht : partialAt i (k * φ) = k * partialAt i φ + partialAt i k * φ := by
      ext x
      rw [partialAt,((hk.differentiable (by simp) x).hasFDerivAt.mul
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
      change k x * partialAt i φ x + φ x * partialAt i k x = _
      simp [mul_comm]
    change ⟪test Ω φ,M (v i) + N i w⟫ + ⟪test Ω (partialAt i φ),M w⟫ =
      ⟪wallTest Ω i φ,u.val.2⟫
    have ha : Integrable (fun x => (M (v i) + N i w) x * φ x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he hφ)
    have hb : Integrable (fun x => M w x * partialAt i φ x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he (smooth_partial hφ i))
    have hc : Integrable (fun x => v i x * (k x * φ x)) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he (hk.mul hφ))
    have hd : Integrable (fun x => w x * partialAt i (k * φ) x) (dx Ω) :=
      (Lp.memLp _).integrable_mul (he (smooth_partial (hk.mul hφ) i))
    rw [test_eq (he hφ),test_eq (he (smooth_partial hφ i)),wallTest_eq hΩ i hφ.continuous,
      ← integral_add ha hb]
    change (∫ x, v i x * (k x * φ x) ∂dx Ω) + (∫ x, w x * partialAt i (k * φ) x ∂dx Ω) = _ at hh
    rw [← integral_add hc hd,ht] at hh
    refine Eq.trans ?_ (hh.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hM (v i),hN i w,hM w,Lp.coeFn_add (M (v i)) (N i w)]
        with x hv hn hw hadd
      rw [hadd,Pi.add_apply,hv,hn,hw]
      simp only [v,w,Pi.mul_apply,Pi.add_apply]
      ring
    · apply integral_congr_ae
      filter_upwards [wall_ae Ω] with y hy
      rw [h1 y hy,one_mul]
  refine ⟨⟨_,ha⟩,rfl,hM w,?_⟩
  change ‖a‖^2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_option,
    mul_add,add_assoc,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine add_le_add ((pow_le_pow_left₀ (norm_nonneg _) (hm w) 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))) (Finset.sum_le_sum fun i _ => ?_)
  change ‖M (v i) + N i w‖^2 ≤ 2*‖v i‖^2 + 2*‖N i‖^2*‖w‖^2
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add (hm _) ((N i).le_opNorm w))) 2).trans ?_
  nlinarith [sq_nonneg (‖v i‖-‖N i‖*‖w‖)]

end Weyl.Upgrade58.NonlocalRobinTraceNorm

