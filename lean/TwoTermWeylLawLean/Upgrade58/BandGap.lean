module
public import TwoTermWeylLawLean.Upgrade58.UnitWindow
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Module

variable {H X Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {J : H →L[ℂ] X} {u v : ℕ → H}

theorem above_gap {r a b k : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (he : ((r+(k+1))^2+1)*b^2 ≤ a^2) :
    k*a*b ≤ a^2-(r^2+1)*b^2 := by
  have h : (r+(k+1))*b ≤ a := le_of_sq_le_sq (by nlinarith [sq_nonneg b]) ha
  have h₁ : (r+1)*b ≤ a-k*b := by linarith
  have h₂ : (r+1)*b ≤ a := by linarith [mul_nonneg hk hb]
  have hp : 0 < r := by linarith
  have h₄ := mul_le_mul h₂ h₁ (by positivity) ha
  linarith [mul_nonneg hp.le (sq_nonneg b)]

theorem below_gap {r a b k : ℝ} (hr : k+1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (he : a^2 ≤ ((r-(k+1))^2+1)*b^2) :
    k*a*b ≤ (r^2+1)*b^2-a^2 := by
  have h : a ≤ (r-k)*b := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) hb)
    linarith [mul_nonneg (show 0 ≤ r-k-1 by linarith) (sq_nonneg b)]
  have h₁ : a + k*b ≤ r*b := by linarith
  have h₂ : a ≤ r*b := by linarith [mul_nonneg hk hb]
  linarith [mul_le_mul h₁ h₂ ha (ha.trans h₂),sq_nonneg b]

theorem absorb_band {δ N W x y z : ℝ} (hn : 0 ≤ N)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ≤ y+z)
    (he : δ + W ≤ N*x^2) (hf : 2*N*z^2 ≤ W) :
    δ ≤ 2*N*y^2 := by
  linarith [mul_le_mul_of_nonneg_left
    (show x^2 ≤ 2*y^2+2*z^2 by nlinarith [sq_nonneg (y-z)]) hn]

variable {A : H →L[ℂ] H} {s : ℕ → ℝ}

theorem low_trial (h : Decomposition J A s u) {I : Finset ℕ} {E : ℝ}
    (hi : ∀ i ∈ I, s i ≤ E) {x y : H} (hx : x = truncation J u I y) :
    ⟪x,A x⟫.re ≤ E * ‖J x‖^2 := by
  let z := fun i => ⟪J (u i),J y⟫
  have h₁ := h.finite I z
  change ⟪truncation J u I y,A (truncation J u I y)⟫ = _ at h₁
  rw [← hx] at h₁
  have h₂ : ‖J x‖^2 = ∑ j ∈ I, ‖z j‖^2 := by
    apply Complex.ofReal_injective
    have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (J x)
    rw [← RCLike.ofReal_pow] at he
    refine he.symm.trans ?_
    have hj : J x = ∑ i ∈ I, z i • J (u i) := by rw [hx]; simp [truncation,z]
    rw [hj,sum_inner,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [inner_smul_left,h.orth.inner_right_sum z hi',Complex.conj_mul',Complex.ofReal_pow]
  rw [h₁,Complex.ofReal_re,h₂,Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi' => mul_le_mul_of_nonneg_right (hi i hi') (sq_nonneg _)

theorem high_trial [CompleteSpace X] (h : Decomposition J A s u)
    (ha : ∀ x, 0 ≤ ⟪x,A x⟫.re) (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    {x : H} {E : ℝ} (ho : ∀ i, s i < E → ⟪J (u i),J x⟫ = 0) :
    E * ‖J x‖^2 ≤ ⟪x,A x⟫.re := by
  by_cases hz : J x = 0
  · simpa [hz] using ha x
  by_contra! hn
  obtain ⟨e,he,he'⟩ := exists_between (show ⟪x,A x⟫.re / ‖J x‖^2 < E from
    (div_lt_iff₀ (by positivity)).mpr hn)
  obtain ⟨i,hi,hne⟩ := h.low ha hs x hz e ((div_lt_iff₀ (by positivity)).mp he).le
  exact hne (ho i (hi.trans_lt he'))

theorem cut_band (h : Decomposition J (ContinuousLinearMap.id ℂ H) s u)
    (F : Finset ℕ) (x : H) :
    let p := truncation J u F x
    let w := x - p
    ‖x‖^2 = ‖w‖^2 + ‖p‖^2 ∧ ‖J x‖^2 = ‖J w‖^2 + ‖J p‖^2 ∧
      ∀ i, (i ∈ F ∨ ⟪J (u i),J x⟫ = 0) → ⟪J (u i),J w⟫ = 0 := by
  let p := truncation J u F x
  let w := x - p
  let z := fun i => ⟪J (u i),J x⟫
  have hz (i) (hi : i ∈ F ∨ ⟪J (u i),J x⟫ = 0) : ⟪J (u i),J w⟫ = 0 := by
    unfold w p truncation
    rw [map_sub,inner_sub_right,map_sum]
    simp only [map_smul]
    by_cases hn : i ∈ F
    · exact sub_eq_zero.mpr (h.orth.inner_right_sum z hn).symm
    rw [hi.resolve_left hn,inner_sum,Finset.sum_eq_zero,sub_zero]
    intro j hj
    rw [inner_smul_right,h.orth.2 (show i ≠ j from fun e => hn (e ▸ hj)),mul_zero]
  have he (i) (hi : i ∈ F) : ⟪J w,J (u i)⟫ = 0 := by
    rw [← inner_conj_symm,hz i (Or.inl hi),map_zero]
  have hv (i) (hi : i ∈ F) : ⟪w,u i⟫ = 0 := by
    simpa only [ContinuousLinearMap.id_apply,he i hi,mul_zero] using h.eigen i w
  have h₁ : ⟪w,p⟫ = 0 := by
    unfold p truncation
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [inner_smul_right,hv i hi,mul_zero]
  have h₂ : ⟪J w,J p⟫ = 0 := by
    unfold p truncation
    rw [map_sum,inner_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [map_smul,inner_smul_right,he i hi,mul_zero]
  have hx : w+p = x := sub_add_cancel _ _
  refine ⟨?_,?_,hz⟩
  · simpa only [hx,sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₁
  · simpa only [← map_add,hx,sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₂

end Weyl.Upgrade58.NonlocalRobinTraceNorm
