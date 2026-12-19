module
public import TwoTermWeylLawLean.R7DefectMean

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

theorem double_root (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 1 ≤ t → ∀ (ξ : V d) (I : Finset ℕ),
      (∀ j ∈ I, (S.μ j ≤ t^2 ∧ t ≤ rho ξ) ∨ (t^2 ≤ S.μ j ∧ rho ξ ≤ t)) →
      √(power h φ ξ I) ≤ C * (kernel d (radius t) ‖ξ‖)^2 := by
  let n := (d-1+2)*2
  obtain ⟨C,hC,hc⟩ := decay hΩ h n hp hs
  have hm : 0 ≤ mass Ω φ := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2^n * √(C + mass Ω φ),by positivity,fun t ht ξ I he => ?_⟩
  let w := |‖ξ‖-radius t|
  have hw : 0 ≤ w := abs_nonneg _
  have hn : 0 ≤ power h φ ξ I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold kernel
  rw [div_pow,one_pow,← pow_mul,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
  change (1+w)^n * √(power h φ ξ I) ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hn,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ C + mass Ω φ),
    ← pow_mul (1+w) n 2,Nat.mul_comm n 2,pow_mul (1+w) 2 n,
    ← pow_mul (2:ℝ) n 2,Nat.mul_comm n 2,pow_mul (2:ℝ) 2 n]
  rcases le_total w 1 with hw'|hw'
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith : (1+w)^2 ≤ (2:ℝ)^2) _)
      ((power_le hΩ h hp ξ I).trans (le_add_of_nonneg_left hC)) hn (by positivity)
  have hg := hc ξ I w hw (fun j hj => (mul_le_mul_of_nonneg_right
    (distance_le ξ t) (add_nonneg zero_le_one (rho_nonneg ξ))).trans
      (crossing (rho_nonneg ξ) ht (he j hj)))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by nlinarith : (1+w)^2 ≤ 2^2*w^2) n) hn).trans ?_
  rw [mul_pow (2^2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.trans (le_add_of_nonneg_right hm)) (by positivity)

theorem cross_square (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Func d, ContDiff ℝ ∞ ψ →
      ∀ (c : Cut) (t : ℝ), 1 ≤ t → ∀ ξ,
        |defect h (φ+ψ) c t ξ - defect h (φ-ψ) c t ξ| ≤
          4 * (C * √(mass Ω ψ)) * (kernel d (radius t) ‖ξ‖)^2 := by
  obtain ⟨C,hC,hc⟩ := double_root hΩ h hp hs
  refine ⟨C,hC,fun ψ hq c t ht ξ => ?_⟩
  have hcross (I : Finset ℕ) (hi : ∀ j ∈ I, (S.μ j ≤ t^2 ∧ t ≤ rho ξ) ∨ (t^2 ≤ S.μ j ∧ rho ξ ≤ t)) :
      |power h (φ+ψ) ξ I - power h (φ-ψ) ξ I| ≤
        4 * (C * √(mass Ω ψ)) * (kernel d (radius t) ‖ξ‖)^2 :=
    (power_cross hΩ h hp hq ξ I).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hc t ht ξ I hi) (Real.sqrt_nonneg _)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
        (by ring))
  let L := (finite_below h c t).toFinset
  by_cases hi : ξ ∈ ball (0 : V d) (radius t)
  · have lim (f : Func d) (hf : ContDiff ℝ ∞ f) :
        Tendsto (fun I : Finset ℕ => power h f ξ (I \ L)) atTop (𝓝 (-defect h f c t ξ)) := by
      have ha : Tendsto (power h f ξ) atTop (𝓝 (mass Ω f)) := packet_sum hΩ h hf ξ
      rw [defect,flat,indicator_of_mem hi,neg_sub]
      refine (ha.sub_const (power h f ξ L)).congr' ?_
      filter_upwards [eventually_ge_atTop L] with I hI
      exact sub_eq_of_eq_add (Finset.sum_sdiff (show L ⊆ I from hI)
        (f:=fun j => ‖locF (vec h j) f ξ‖^2)).symm
    have hl := ((lim (φ+ψ) (hp.add hq)).sub (lim (φ-ψ) (hp.sub hq))).abs
    rw [neg_sub_neg,abs_sub_comm] at hl
    refine le_of_tendsto hl (Eventually.of_forall fun I => hcross _ ?_)
    rw [mem_ball,dist_zero_right] at hi
    have hr : rho ξ ≤ t := by
      simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hi.le
        (by positivity : 0 ≤ 2*Real.pi)
    intro j hj
    have hn := (Finset.mem_sdiff.mp hj).2
    refine Or.inr ⟨?_,hr⟩
    cases c <;> simp only [L,Set.Finite.mem_toFinset,below,mem_ofPred_eq,Cut.test] at hn <;> linarith
  simp only [defect,flat,indicator_of_notMem hi,sub_zero]
  rw [mem_ball,dist_zero_right,not_lt] at hi
  have hr : t ≤ rho ξ := by
    simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ 2*Real.pi)
  apply hcross
  intro j hj
  refine Or.inl ⟨?_,hr⟩
  have hj' := (finite_below h c t).mem_toFinset.mp hj
  cases c <;> simp only [below,mem_ofPred_eq,Cut.test] at hj' <;> linarith

end Weyl.Packets
