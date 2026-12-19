module
public import TwoTermWeylLawLean.Upgrade58.BandDeficit
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

private theorem quarter {p x y a b C N : ℝ} (hn : 0 < N)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x^2 ≤ C*a*b) (hg : 4*N*C*a*b ≤ |p|)
    (he : |p| ≤ x*(N*y)) : x ≤ y/4 := by
  by_cases hz : x = 0
  · rw [hz]; positivity
  apply (mul_le_mul_iff_right₀ (mul_pos hn (lt_of_le_of_ne hx (Ne.symm hz)))).mp
  linarith [mul_le_mul_of_nonneg_left ht hn.le]

set_option maxHeartbeats 1000000 in
theorem window_localization (hΩ : Domain Ω) (hS : Realization Ω D (constantOp Ω 0) S)
    (hR : Realization Ω D U R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℝ, K ≤ r → ∀ L : Finset ℕ,
      (∀ i ∈ L, r^2 ≤ R.μ i ∧ R.μ i ≤ (r+1)^2) →
      ∃ F : Finset ℕ, (∀ i ∈ F, r-K ≤ √(S.μ i) ∧ √(S.μ i) ≤ r+1+K) ∧
        bandMass hR L ≤ 4 * bandMass hS F := by
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  obtain ⟨C,hC,htrace⟩ := multiplicative_trace hΩ
  let J := entry G D
  let Q := wallMap G D
  let u := fun i => insertField hΩ hg (hS.1 i).1.choose
  let v := fun i => insertField hΩ hg (hR.1 i).1.choose
  have hq (i) : Q (u i) = wallVector hS i := hg.field hΩ (hS.1 i).1.choose.1
  have hq' (i) : Q (v i) = wallVector hR i := hg.field hΩ (hR.1 i).1.choose.1
  have := mixed_complete hΩ G D
  let A := ContinuousLinearMap.id ℂ (mixedSpace G D)
  have ha : MixedForm G D (constantOp Ω 0) 1 A := by
    intro x y
    simp [A,constantOp]
  let B := A + Q.adjoint.comp (U.comp Q)
  have hb : MixedForm G D U 1 B := by
    intro x y
    change ⟪x,y + Q.adjoint (U (Q y))⟫ = _
    rw [inner_add_right,ContinuousLinearMap.adjoint_inner_right]
    simp [Q]
  have hs := hS.decomposition hΩ hg ha
  have hv := hR.decomposition hΩ hg hb
  let N := ‖U‖+1
  have hn : 0 < N := by unfold N; positivity
  let K := 4*N*C+1
  have hk : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K,hk,fun r hr L hL => ?_⟩
  let I := lowSet hS .closed (r+1+K)
  let A₀ := lowSet hS .closed (r-K)
  have hi : A₀ ⊆ I := by
    intro i h
    exact (hS.finite .closed _).mem_toFinset.mpr ((in_low hS _ _ h).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) _))
  refine ⟨I \ A₀,fun i h => ?_,?_⟩
  · obtain ⟨hh,hl⟩ := Finset.mem_sdiff.mp h
    have he : (r-K)^2 ≤ S.μ i := le_of_not_ge fun he =>
      hl ((hS.finite .closed _).mem_toFinset.mpr he)
    exact ⟨(Real.le_sqrt (by linarith) ((sq_nonneg _).trans he)).mpr he,
      (Real.sqrt_le_iff).mpr ⟨by linarith,in_low hS _ _ hh⟩⟩
  have hproj := vector_bessel hs.orth hv.orth (I \ A₀) L (wallVector hS)
  unfold bandMass
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hproj (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  let x := v j
  let l := truncation J u A₀ x
  let p := truncation J u I x
  let w := x - p
  let m := truncation J u (I \ A₀) x
  have bound (z : mixedSpace G D) (ho : ⟪z,x-z⟫ = 0) (ho' : ⟪J z,J (x-z)⟫ = 0)
      (hgap : 4*N*C*‖z‖*‖J z‖ ≤ |‖z‖^2-(R.μ j+1)*‖J z‖^2|) :
      ‖Q z‖ ≤ ‖Q x‖/4 := by
    have he : ⟪z,x⟫ + ⟪Q z,U (Q x)⟫ = ((R.μ j+1:ℝ):ℂ) * ⟪J z,J x⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_right,← inner_add_right]
      exact hv.eigen j z
    rw [inner_sub_right,sub_eq_zero] at ho
    rw [map_sub,inner_sub_right,sub_eq_zero] at ho'
    rw [ho,ho',inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow,← RCLike.ofReal_pow] at he
    have he' := congrArg Complex.re he
    change (((‖z‖^2:ℝ):ℂ) + ⟪Q z,U (Q x)⟫).re =
      (((R.μ j+1:ℝ):ℂ)*((‖J z‖^2:ℝ):ℂ)).re at he'
    rw [Complex.add_re,Complex.ofReal_re,← Complex.ofReal_mul,Complex.ofReal_re] at he'
    refine quarter hn (norm_nonneg _) (norm_nonneg _) (htrace ⟨_,hg (toBulk G D z)⟩) hgap ?_
    rw [show ‖z‖^2-(R.μ j+1)*‖J z‖^2 = -⟪Q z,U (Q x)⟫.re by linarith,abs_neg]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (show ‖U‖ ≤ N by unfold N; linarith) (norm_nonneg _)))
          (norm_nonneg _)))
  have hw : ‖Q w‖ ≤ ‖Q x‖/4 := by
    obtain ⟨ho,ho',hg⟩ := high_tail hs I ((r+1+K)^2)
      (fun i h => (hS.finite .closed _).mem_toFinset.mpr h) x
    refine bound w ?_ ?_ ?_
    · rw [show x-w = p by unfold w; abel]; exact ho
    · rw [show x-w = p by unfold w; abel]; exact ho'
    have hh := above_gap (show 1 ≤ r+1 by linarith) (norm_nonneg w)
      (norm_nonneg (J w)) (by positivity : 0 ≤ 4*N*C) hg
    refine hh.trans (le_trans ?_ (le_abs_self _))
    linarith [mul_le_mul_of_nonneg_right (hL j hj).2 (sq_nonneg ‖J w‖)]
  have hl : ‖Q l‖ ≤ ‖Q x‖/4 := by
    obtain ⟨ho,ho',_⟩ := high_tail hs A₀ ((r-K)^2)
      (fun i h => (hS.finite .closed _).mem_toFinset.mpr h) x
    refine bound l ?_ ?_ ?_
    · rw [← inner_conj_symm,show ⟪x-l,l⟫ = 0 from ho,map_zero]
    · rw [← inner_conj_symm,show ⟪J (x-l),J l⟫ = 0 from ho',map_zero]
    have hg := low_trial hs (I := A₀) (E := (r-K)^2+1) (x := l) (y := x)
      (fun i h => add_le_add_left (in_low hS .closed (r-K) h) _) rfl
    change ⟪l,l⟫.re ≤ ((r-K)^2+1)*‖J l‖^2 at hg
    rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at hg
    have hh := below_gap (show 4*N*C+1 ≤ r from hr) (norm_nonneg l)
      (norm_nonneg (J l)) (by positivity) hg
    refine hh.trans (le_trans ?_ (neg_le_abs _))
    linarith [mul_le_mul_of_nonneg_right (hL j hj).1 (sq_nonneg ‖J l‖)]
  have hsum : m+l = p := Finset.sum_sdiff hi
  have hx : w+(m+l) = x := by rw [hsum]; exact sub_add_cancel _ _
  have hle := norm_add_le (Q w) (Q (m+l))
  rw [← map_add, hx] at hle
  have hl' := norm_add_le (Q m) (Q l)
  rw [← map_add] at hl'
  have hm : ‖Q x‖ ≤ 2*‖Q m‖ := by linarith
  have hm' : Q m = ∑ i ∈ I \ A₀, ⟪J (u i),J x⟫ • wallVector hS i := by
    simp only [m,truncation,map_sum,map_smul,hq]
  change ‖wallVector hR j‖^2 ≤ 4 * ‖∑ i ∈ I \ A₀, ⟪J (u i),J x⟫ • wallVector hS i‖^2
  rw [← hq',← hm']
  exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans_eq (by ring)

/-- One reference unit-window bound propagates to every realized
bounded perturbation. No counting or heat asymptotics enter. -/
theorem UnitWindow.perturb (hΩ : Domain Ω)
    {hS : Realization Ω D (constantOp Ω 0) S} (hw : UnitWindow hS)
    (hR : Realization Ω D U R) : UnitWindow hR := by
  obtain ⟨K,hK,h⟩ := window_localization hΩ hS hR
  obtain ⟨M,hM,hm⟩ := hw.band
  let I := lowSet hR .closed (K+1)
  have hi : 0 ≤ bandMass hR I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk : 0 < K := by linarith
  refine ⟨max (bandMass hR I) (4*(M*(1+(1+2*K)))),le_max_of_le_left hi,fun n L hl => ?_⟩
  have hfreq (i) (h : i ∈ L) : (n:ℝ) ≤ √(R.μ i) ∧ √(R.μ i) < n+1 := by
    rw [← hl i h]
    exact ⟨Nat.floor_le (sqrt_nonneg _),Nat.lt_floor_add_one _⟩
  have upper (i) (h : i ∈ L) : R.μ i ≤ ((n:ℝ)+1)^2 :=
    (sqrt_le_iff.mp (hfreq i h).2.le).2
  rcases le_total K (n:ℝ) with hn|hn
  · obtain ⟨F,hf,hb⟩ := h n hn L (fun i h => by
      have h₁ := (hfreq i h).1
      have h₂ : 0 < R.μ i := sqrt_pos.mp (lt_of_lt_of_le (by linarith) h₁)
      exact ⟨(le_sqrt (by positivity) h₂.le).mp h₁,upper i h⟩)
    have he := hm n (by linarith) (n-K) (1+2*K) (by linarith) (by positivity)
      (by linarith) F (fun i hi => ⟨(hf i hi).1,by linarith [(hf i hi).2]⟩)
    refine hb.trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      (le_max_of_le_left hi)
  · have hsub : L ⊆ I := fun i h => (hR.finite .closed _).mem_toFinset.mpr
      ((upper i h).trans (pow_le_pow_left₀ (by positivity) (by linarith) _))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)).trans
      ((show bandMass hR I ≤ _ from le_max_left _ _).trans
        (le_mul_of_one_le_right (le_max_of_le_left hi) (one_le_pow₀ (by simp))))

end Weyl.Upgrade58.NonlocalRobinTraceNorm
