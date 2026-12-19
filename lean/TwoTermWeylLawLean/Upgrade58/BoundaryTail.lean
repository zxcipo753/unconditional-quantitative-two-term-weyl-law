module

public import TwoTermWeylLawLean.Upgrade58.ModeBands

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

section
variable {H X Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Bessel's inequality for vector-valued coefficients of a change of
orthonormal families. No independence of the boundary traces is needed. -/
theorem vector_bessel {ι : Type} {u : ℕ → X} {v : ι → X} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (I : Finset ℕ) (J : Finset ι) (y : ℕ → Y) :
    ∑ j ∈ J, ‖∑ i ∈ I, ⟪u i,v j⟫ • y i‖^2 ≤ ∑ i ∈ I, ‖y i‖^2 := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ Y
  refine hasSum_le ?_ (hasSum_sum fun j _ => b.hasSum_norm_inner_sq _)
    (hasSum_sum fun i _ => b.hasSum_norm_inner_sq _)
  intro k
  let z := fun i => ⟪y i,b k⟫
  let x := ∑ i ∈ I, z i • u i
  have hx : ‖x‖^2 = ∑ i ∈ I, ‖⟪b k,y i⟫‖^2 := by
    apply Complex.ofReal_injective
    have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
    rw [← RCLike.ofReal_pow] at he
    refine he.symm.trans ?_
    unfold x
    rw [sum_inner,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_left,hu.inner_right_sum z hi,Complex.conj_mul',Complex.ofReal_pow]
    unfold z
    rw [norm_inner_symm]
  refine le_trans ?_ ((hv.sum_inner_products_le (s := J) x).trans_eq hx)
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [norm_inner_symm, sum_inner]
  unfold x
  rw [inner_sum]
  simp only [inner_smul_left,inner_smul_right,inner_conj_symm,z,mul_comm]

variable [CompleteSpace X] {J : H →L[ℂ] X} {u : ℕ → H} {s : ℕ → ℝ}

def truncation (J : H →L[ℂ] X) (u : ℕ → H) (I : Finset ℕ) (x : H) :=
  ∑ i ∈ I, ⟪J (u i),J x⟫ • u i

/-- The tail is orthogonal to the low modes in both scalar products. -/
theorem high_tail (h : Decomposition J (ContinuousLinearMap.id ℂ H)
    (fun i => s i + 1) u) (I : Finset ℕ) (E : ℝ) (hI : ∀ i, s i ≤ E → i ∈ I)
    (x : H) :
    let p := truncation J u I x
    let w := x - p
    ⟪w,p⟫ = 0 ∧ ⟪J w,J p⟫ = 0 ∧ (E+1) * ‖J w‖^2 ≤ ‖w‖^2 := by
  let z := fun i => ⟪J (u i),J x⟫
  let p := truncation J u I x
  let w := x - p
  have hz (i) (hi : i ∈ I) : ⟪J (u i),J w⟫ = 0 := by
    unfold w p truncation
    rw [map_sub,inner_sub_right,map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr (h.orth.inner_right_sum z hi).symm
  have he (i) (hi : i ∈ I) : ⟪J w,J (u i)⟫ = 0 := by
    rw [← inner_conj_symm,hz i hi,map_zero]
  have hv (i) (hi : i ∈ I) : ⟪w,u i⟫ = 0 := by
    simpa only [ContinuousLinearMap.id_apply,he i hi,mul_zero] using h.eigen i w
  change ⟪w,p⟫ = 0 ∧ ⟪J w,J p⟫ = 0 ∧ (E+1)*‖J w‖^2 ≤ ‖w‖^2
  refine ⟨?_,?_,?_⟩
  · unfold p truncation
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [inner_smul_right,hv i hi,mul_zero]
  · unfold p truncation
    rw [map_sum,inner_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [map_smul,inner_smul_right,he i hi,mul_zero]
  by_cases hw : J w = 0
  · simp [hw]
  by_contra! hlt
  have hn (v : H) : 0 ≤ ⟪v,ContinuousLinearMap.id ℂ H v⟫.re :=
    by simp only [ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow]; exact sq_nonneg _
  obtain ⟨i,hi,hi'⟩ := h.low hn (fun _ _ => rfl) w hw (E+1)
    (by rw [ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]; exact hlt.le)
  exact hi' (hz i (hI i (le_of_add_le_add_right hi)))

end

private theorem absorb_tail {r C N a b x y : ℝ}
    (hr : 1 ≤ r) (hc : 0 < C) (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hlarge : 2*C*N ≤ r)
    (hgap : ((2*r)^2+1)*b^2 ≤ a^2)
    (htr : x^2 ≤ C*a*b) (hen : a^2 ≤ (r^2+1)*b^2 + x*(N*y)) :
    x ≤ y/2 := by
  have hp : 0 < r := by linarith
  have hs : 2*r*b ≤ a := by
    apply le_of_sq_le_sq _ ha
    nlinarith [sq_nonneg b]
  have ht : r*x^2 ≤ C*(x*(N*y)) := by
    have hh : a^2 ≤ 2*(x*(N*y)) := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ r^2 by nlinarith) (sq_nonneg b)]
    have h₁ := mul_le_mul_of_nonneg_left hs ha
    have h₂ := mul_le_mul_of_nonneg_left htr hp.le
    linarith [mul_le_mul_of_nonneg_left (show r*(a*b) ≤ x*(N*y) by linarith) hc.le]
  by_cases h : x = 0
  · rw [h]; positivity
  apply (mul_le_mul_iff_right₀ (show 0 < r*x from mul_pos hp (lt_of_le_of_ne hx (Ne.symm h)))).mp
  linarith [mul_le_mul_of_nonneg_right hlarge (mul_nonneg hx hy)]

/-- A fixed dilation of the unperturbed spectral window controls the entire
boundary mass for a bounded perturbation, including a nonlocal one. -/
theorem boundary_dilation (hΩ : Domain Ω) (hS : Realization Ω D (constantOp Ω 0) S)
    (hR : Realization Ω D U R) :
    ∀ᶠ r : ℝ in atTop, bandMass hR (lowSet hR .closed r) ≤
      4 * bandMass hS (lowSet hS .closed (2*r)) := by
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
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2*C*‖U‖)] with r hr hlarge
  let I := lowSet hS .closed (2*r)
  let L := lowSet hR .closed r
  have hI (i) (hi : S.μ i ≤ (2*r)^2) : i ∈ I := (hS.finite .closed _).mem_toFinset.mpr hi
  have hproj := vector_bessel hs.orth hv.orth I L (wallVector hS)
  unfold bandMass
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hproj (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  let p := truncation J u I (v j)
  let w := v j - p
  obtain ⟨h₁,h₂,h₃⟩ := high_tail hs I ((2*r)^2) hI (v j)
  change ⟪w,p⟫ = 0 at h₁
  change ⟪J w,J p⟫ = 0 at h₂
  have hx : v j = w + p := (sub_add_cancel _ _).symm
  have he : ⟪w,v j⟫ + ⟪Q w,U (Q (v j))⟫ = ((R.μ j+1:ℝ):ℂ) * ⟪J w,J (v j)⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← inner_add_right]
    exact hv.eigen j w
  have he₁ : ⟪w,v j⟫ = ((‖w‖^2:ℝ):ℂ) := by
    rw [hx,inner_add_right,h₁,add_zero,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
    rfl
  have he₂ : ⟪J w,J (v j)⟫ = ((‖J w‖^2:ℝ):ℂ) := by
    rw [hx,map_add,inner_add_right,h₂,add_zero,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
    rfl
  rw [he₁,he₂,← Complex.ofReal_mul] at he
  have he' := congrArg Complex.re he
  rw [Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at he'
  have ht : ‖Q w‖^2 ≤ C * ‖w‖ * ‖J w‖ := htrace ⟨_,hg (toBulk G D w)⟩
  have hen : ‖w‖^2 ≤ (r^2+1)*‖J w‖^2 + ‖Q w‖*(‖U‖*‖Q (v j)‖) := by
    have hle := (neg_le_abs _).trans ((Complex.abs_re_le_norm ⟪Q w,U (Q (v j))⟫).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg _))))
    linarith [mul_le_mul_of_nonneg_right (in_low hR .closed r hj) (sq_nonneg ‖J w‖)]
  have hh := absorb_tail hr hC (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hlarge h₃ ht hen
  have hp : Q p = ∑ i ∈ I, ⟪J (u i),J (v j)⟫ • wallVector hS i := by
    simp only [p,truncation,map_sum,map_smul,hq]
  change ‖wallVector hR j‖^2 ≤ 4 * ‖∑ i ∈ I, ⟪J (u i),J (v j)⟫ • wallVector hS i‖^2
  rw [← hq',← hp]
  have hn := norm_add_le (Q w) (Q p)
  rw [← map_add,← hx] at hn
  nlinarith [norm_nonneg (Q p),norm_nonneg (Q (v j))]

end Weyl.Upgrade58.NonlocalRobinTraceNorm
