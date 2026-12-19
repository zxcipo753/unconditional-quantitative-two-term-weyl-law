module

public import TwoTermWeylLawLean.Trace
public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {J : H →L[ℂ] X} {A B : H →L[ℂ] H} {s : ℕ → ℝ} {u : ℕ → H}

structure Decomposition (J : H →L[ℂ] X) (A : H →L[ℂ] H) (s : ℕ → ℝ) (u : ℕ → H) : Prop where
  orth : Orthonormal ℂ (fun i => J (u i))
  total : ∀ x, (∀ i, ⟪J (u i),x⟫ = 0) → x = 0
  eigen : ∀ i v, ⟪v,A (u i)⟫ = (s i : ℂ) * ⟪J v,J (u i)⟫

omit [CompleteSpace X] in
theorem Decomposition.finite (h : Decomposition J A s u) (F : Finset ℕ) (z : ℕ → ℂ) :
    ⟪∑ i ∈ F, z i • u i,A (∑ i ∈ F, z i • u i)⟫ =
      ((∑ i ∈ F, s i * ‖z i‖^2 : ℝ) : ℂ) := by
  rw [map_sum,inner_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [map_smul,inner_smul_right,h.eigen,map_sum,h.orth.inner_left_sum z hi]
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  rw [mul_left_comm,mul_comm (z i),Complex.conj_mul']

omit [CompleteSpace X] in
theorem Decomposition.bessel (h : Decomposition J A s u) (ha : ∀ x, 0 ≤ ⟪x,A x⟫.re)
    (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (x : H) :
    Summable (fun i => s i * ‖⟪J (u i),J x⟫‖^2) ∧
      ∑' i, s i * ‖⟪J (u i),J x⟫‖^2 ≤ ⟪x,A x⟫.re := by
  let z := fun i => ⟪J (u i),J x⟫
  have hp (i) : 0 ≤ s i := by
    have hh := ha (u i)
    rw [h.eigen,inner_self_eq_norm_sq_to_K,h.orth.1 i] at hh
    simpa using hh
  have hl (F : Finset ℕ) : ∑ i ∈ F, s i * ‖z i‖^2 ≤ ⟪x,A x⟫.re := by
    let p := ∑ i ∈ F, z i • u i
    have he : ⟪x,A p⟫ = ((∑ i ∈ F, s i * ‖z i‖^2 : ℝ) : ℂ) := by
      unfold p
      rw [map_sum,inner_sum,Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,inner_smul_right,h.eigen,← inner_conj_symm,mul_left_comm,
        mul_comm (z i),Complex.ofReal_mul,Complex.ofReal_pow]
      unfold z
      rw [Complex.conj_mul']
    have he' : ⟪p,A x⟫ = ((∑ i ∈ F, s i * ‖z i‖^2 : ℝ) : ℂ) := by
      rw [← hs,← inner_conj_symm,he,Complex.conj_ofReal]
    have hh := ha (x-p)
    have hh' : ⟪p,A p⟫ = ((∑ i ∈ F, s i * ‖z i‖^2 : ℝ) : ℂ) := h.finite F z
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,he,he',hh',sub_self,sub_zero,
      Complex.sub_re,Complex.ofReal_re] at hh
    exact sub_nonneg.mp hh
  have hn : 0 ≤ fun i => s i * ‖z i‖^2 := fun i => mul_nonneg (hp i) (sq_nonneg _)
  exact ⟨summable_of_sum_le hn hl,tsum_le_of_sum_le' (ha x) hl⟩

theorem Decomposition.low (h : Decomposition J A s u) (ha : ∀ x, 0 ≤ ⟪x,A x⟫.re)
    (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) (x : H) (hx : J x ≠ 0)
    (E : ℝ) (he : ⟪x,A x⟫.re ≤ E * ‖J x‖^2) :
    ∃ i, s i ≤ E ∧ ⟪J (u i),J x⟫ ≠ 0 := by
  have hsp : (Submodule.span ℂ (range (fun i => J (u i))))ᗮ = ⊥ := by
    refine bot_unique fun y hy => (Submodule.mem_bot _).mpr (h.total y fun i => ?_)
    exact (Submodule.span ℂ (range (fun i => J (u i)))).inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self i)) hy
  have hh := ((HilbertBasis.mkOfOrthogonalEqBot h.orth hsp).hasSum_norm_inner_sq (J x)).mul_left E
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at hh
  obtain ⟨hb,hl⟩ := h.bessel ha hs x
  by_contra! h'
  have hn : ∃ i, ⟪J (u i),J x⟫ ≠ 0 := by
    by_contra! hz
    exact hx (h.total _ hz)
  obtain ⟨i,hi⟩ := hn
  have hle (j) : E * ‖⟪J (u j),J x⟫‖^2 ≤ s j * ‖⟪J (u j),J x⟫‖^2 := by
    rcases le_total (s j) E with hj|hj
    · simp [h' j hj]
    exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
  have hg : E < s i := lt_of_not_ge (fun he => hi (h' i he))
  exact (hasSum_lt hle (i := i) (mul_lt_mul_of_pos_right hg
    (sq_pos_of_pos (norm_pos_iff.mpr hi))) hh hb.hasSum).not_ge (hl.trans he)

theorem Decomposition.compare {t : ℕ → ℝ} {v : ℕ → H}
    (h : Decomposition J A s u) (h' : Decomposition J B t v)
    (ha : ∀ x, 0 ≤ ⟪x,A x⟫.re) (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (hle : ∀ x, ⟪x,A x⟫.re ≤ ⟪x,B x⟫.re) (E : ℝ)
    {S T : Set ℕ} (hS : S.Finite) (hT : T.Finite)
    (hs' : ∀ i, s i ≤ E → i ∈ S) (ht' : ∀ i ∈ T, t i ≤ E) :
    T.ncard ≤ S.ncard := by
  classical
  let := hS.fintype
  let := hT.fintype
  let w := fun i : T => fun j : S => ⟪J (u j),J (v i)⟫
  have hi : LinearIndependent ℂ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz i
    by_contra hn
    let a := fun j => if h : j ∈ T then z ⟨j,h⟩ else 0
    let x := ∑ j ∈ hT.toFinset, a j • v j
    have he : J x = ∑ j ∈ hT.toFinset, a j • J (v j) := by simp [x]
    have hx : J x ≠ 0 := by
      intro hx
      have hh := h'.orth.inner_right_sum a (hT.mem_toFinset.mpr i.property)
      rw [← he,hx,inner_zero_right] at hh
      exact hn (by simpa [a,i.property] using hh.symm)
    have hh : ⟪x,A x⟫.re ≤ E * ‖J x‖^2 := by
      refine (hle x).trans ?_
      have hb : ⟪x,B x⟫ = _ := h'.finite hT.toFinset a
      have hc : ‖J x‖^2 = ∑ j ∈ hT.toFinset, ‖a j‖^2 := by
        apply Complex.ofReal_injective
        have h₁ := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (J x)
        rw [← RCLike.ofReal_pow] at h₁
        refine h₁.symm.trans ?_
        rw [he,sum_inner,Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [inner_smul_left,h'.orth.inner_right_sum a hj,Complex.conj_mul',Complex.ofReal_pow]
      rw [hb,Complex.ofReal_re,hc,Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (ht' j (hT.mem_toFinset.mp hj)) (sq_nonneg _)
    obtain ⟨j,hj,hj'⟩ := h.low ha hs x hx E hh
    apply hj'
    rw [he,inner_sum]
    simp_rw [inner_smul_right]
    have heq := congrFun hz (⟨j,hs' j hj⟩ : S)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,w] at heq
    refine Eq.trans ?_ heq
    exact Finset.sum_bij (fun k hk => (⟨k,hT.mem_toFinset.mp hk⟩ : T)) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ he => congrArg Subtype.val he)
      (fun k _ => ⟨k,hT.mem_toFinset.mpr k.property,rfl⟩)
      (fun k hk => by simp [a,hT.mem_toFinset.mp hk])
  simpa only [Module.finrank_pi,Set.fintypeCard_eq_ncard] using hi.fintype_card_le_finrank

end Weyl.Boundary
