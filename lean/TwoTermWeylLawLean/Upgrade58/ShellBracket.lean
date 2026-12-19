module
public import TwoTermWeylLawLean.Upgrade58.SmallShell
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


set_option maxHeartbeats 1200000 in
/-- A finite-rank estimate with the actual trace mass of a common shell.
The shell depends on the operator and domain but not on the shift. -/
theorem shell_bracket (hΩ : Domain Ω) (ht : U.IsSymmetric)
    (hS : Realization Ω D (constantOp Ω 0) S) (hR : Realization Ω D U R) :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ r : ℝ in atTop, ∃ F, shell S r z F ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ c : Cut,
        r*t*(count R.μ c 1 r - count S.μ .closed 1 (r+t)) ≤ 2*‖U‖ * bandMass hS F ∧
        r*t*(count S.μ .closed 1 (r-t) - count R.μ c 1 r) ≤ 2*‖U‖ * bandMass hS F := by
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  obtain ⟨C,hC,htrace⟩ := multiplicative_trace hΩ
  obtain ⟨a,A,ha,hA,hc⟩ := mixed_form hΩ hg D U ht
  have := mixed_complete hΩ G D
  let J := entry G D
  let Q := wallMap G D
  let u := fun i => insertField hΩ hg (hS.1 i).1.choose
  let v := fun i => insertField hΩ hg (hR.1 i).1.choose
  have hq (i) : Q (u i) = wallVector hS i := hg.field hΩ (hS.1 i).1.choose.1
  have htr (x) : ‖Q x‖^2 ≤ C * ‖x‖ * ‖J x‖ := htrace ⟨_,hg (toBulk G D x)⟩
  have hs := hS.decomposition hΩ hg
    (show MixedForm G D (constantOp Ω 0) 1 (ContinuousLinearMap.id ℂ _) from by
      intro x y; simp [constantOp])
  have hv := hR.decomposition hΩ hg ha
  have hen (x) (hx : ‖J x‖ = 1) :
      |⟪x,A x⟫.re - ‖x‖^2 - (a-1)| ≤ ‖U‖ * ‖Q x‖^2 := by
    have h : ⟪x,A x⟫ = ⟪x,x⟫ + ⟪Q x,U (Q x)⟫ + ((a-1:ℝ):ℂ) * ⟪J x,J x⟫ := ha x x
    rw [h,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hx,
      RCLike.ofReal_one,one_pow,mul_one,← RCLike.ofReal_pow]
    change |(((‖x‖^2:ℝ):ℂ) + ⟪Q x,U (Q x)⟫ + ((a-1:ℝ):ℂ)).re - _ - _| ≤ _
    rw [Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
      show ‖x‖^2 + ⟪Q x,U (Q x)⟫.re + (a-1) - ‖x‖^2 - (a-1) = ⟪Q x,U (Q x)⟫.re by ring]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg _)
  let K := 2*‖U‖*C+1
  have hk : 1 ≤ K := by unfold K; exact le_add_of_nonneg_left (by positivity)
  have hk' : 0 < K := zero_lt_one.trans_le hk
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (K+2)] with r hr
  let I₀ := lowSet hS .closed (r+(K+2)) \ lowSet hS .closed (r-(K+2))
  refine ⟨I₀,fun i hi => ?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
    exact ⟨lt_of_not_ge fun h => h₂ ((hS.finite .closed _).mem_toFinset.mpr h),
      in_low hS _ _ h₁⟩
  intro t ht ht' c
  have hr₀ : 0 < r := by linarith
  have mass (s : ℝ) (hs : r-(K+2) < s) (hs' : s+K ≤ r+(K+2)) (F : Finset ℕ)
      (hf : ∀ i ∈ F, s^2 ≤ S.μ i ∧ S.μ i ≤ (s+K)^2) :
      2*‖U‖ * bandMass hS F ≤ 2*‖U‖ * bandMass hS I₀ := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => sq_nonneg _)
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨(hS.finite .closed _).mem_toFinset.mpr
      ((hf i hi).2.trans (pow_le_pow_left₀ (by linarith) hs' _)),fun h =>
        (lt_of_lt_of_le (pow_lt_pow_left₀ hs (by linarith) (by decide : 2 ≠ 0))
          (hf i hi).1).not_ge (in_low hS _ _ h)⟩
  have proj (x) (F : Finset ℕ) :
      Q (truncation J u F x) = ∑ i ∈ F, ⟪J (u i),J x⟫ • wallVector hS i := by
    simp only [truncation,map_sum,map_smul,hq]
  rw [← low_count hR,← low_count hS,← low_count hS]
  constructor
  · let F := (lowSet hS .closed (r+t+K)).filter fun i => (r+t)^2 ≤ S.μ i
    have hf (i) (hi : i ∈ F) : (r+t)^2 ≤ S.μ i ∧ S.μ i ≤ (r+t+K)^2 :=
      ⟨(Finset.mem_filter.mp hi).2,in_low hS _ _ (Finset.mem_filter.mp hi).1⟩
    refine le_trans (defect_rank hv.orth (fun i => J (u i)) hs.orth
      (wallVector hS) _ _ F (by positivity) (by positivity) ?_)
      (mass (r+t) (by linarith) (by linarith) F hf)
    intro x hlow hx ho
    rw [← proj]
    have hl := low_trial hv (E := r^2+a)
      (fun i hi => add_le_add_left (in_low hR c r hi) _) hlow
    change ⟪x,A x⟫.re ≤ (r^2+a)*‖J x‖^2 at hl
    rw [hx,one_pow,mul_one] at hl
    refine upper_band_deficit hs htr hC.le (norm_nonneg _) (r := r+t)
      (by linarith) F ?_ hx ?_ ?_
    · intro i hi hi'
      exact Finset.mem_filter.mpr ⟨(hS.finite .closed _).mem_toFinset.mpr hi'.le,hi⟩
    · exact fun i hi => ho i ((hS.finite .closed _).mem_toFinset.mpr hi.le)
    · linarith [(abs_le.mp (hen x hx)).1,mul_pos hr₀ ht,sq_nonneg t]
  · let I := lowSet hS .closed (r-t)
    let F := I.filter fun i => (r-t-K)^2 ≤ S.μ i
    have hf (i) (hi : i ∈ F) : (r-t-K)^2 ≤ S.μ i ∧ S.μ i ≤ (r-t-K+K)^2 := by
      rw [sub_add_cancel]
      exact ⟨(Finset.mem_filter.mp hi).2,in_low hS _ _ (Finset.mem_filter.mp hi).1⟩
    refine le_trans (defect_rank hs.orth (fun i => J (v i)) hs.orth
      (wallVector hS) _ _ F (by positivity) (by positivity) ?_)
      (mass (r-t-K) (by linarith) (by linarith) F hf)
    intro x hlow hx ho
    rw [← proj]
    have hl : (r^2+a)*‖J x‖^2 ≤ ⟪x,A x⟫.re := by
      refine high_trial hv (fun y => by linarith [hc y,sq_nonneg ‖y‖]) hA ?_
      intro i hi
      have hi' : R.μ i < r^2 := lt_of_add_lt_add_right hi
      apply ho
      apply (hR.finite c _).mem_toFinset.mpr
      cases c
      · exact hi'.le
      · exact hi'
    rw [hx,one_pow,mul_one] at hl
    refine lower_band_deficit hs htr hC.le (norm_nonneg _) (r := r-t)
      (show K ≤ r-t by linarith) (Finset.filter_subset _ I) (fun _ hi => in_low hS .closed (r-t) hi)
      ?_ hx hlow ?_
    · intro i hi hi'
      exact le_of_not_ge (fun he => hi' (Finset.mem_filter.mpr ⟨hi,he⟩))
    · linarith [(abs_le.mp (hen x hx)).2,mul_le_mul_of_nonneg_right
        (show t ≤ r by linarith) ht.le]

end Weyl.Upgrade58.NonlocalRobinTraceNorm
