module

public import TwoTermWeylLawLean.DirichletBasis
public import TwoTermWeylLawLean.Trace

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexConjugate ComplexInnerProductSpace

namespace Weyl.Dirichlet

variable {d : ℕ} {Ω : Set (V d)} {S : Spectrum d}

/-- For any realization in the gate, its normalized modes are orthogonal in
the graph inner product as well as in the space of scalar fields. -/
theorem lift_modes (hΩ : Domain Ω) (hs : BasisFor Ω (frontier Ω) 0 S) :
    ∃ u : ℕ → graph Ω,
      (∀ i, WeakMode Ω (S.μ i) (u i)) ∧
      (∀ i, ⇑(incl Ω (u i)) =ᵐ[dx Ω] (S.φ i).f) ∧
      Orthonormal ℂ (fun i => incl Ω (u i)) ∧
      (∀ x, (∀ i, ⟪incl Ω (u i),x⟫ = 0) → x = 0) := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  let u := fun i => liftField ho hb (hs.1 i).1
  have he (i) : ⇑(incl Ω (u i)) =ᵐ[dx Ω] (S.φ i).f := incl_lift ho hb (hs.1 i).1
  refine ⟨u,?_,he,?_,?_⟩
  · intro i v
    have hv := essential_of_graph ho hb v (f := incl Ω v) EventuallyEq.rfl
    have h := (hs.1 i).2.2 _ hv
    simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero] at h
    change ⟪v.val,(u i).val⟫ = _
    rw [PiLp.inner_apply,Fintype.sum_option,add_mul,one_mul,add_comm]
    refine congrArg (· + ⟪incl Ω v,incl Ω (u i)⟫) ?_
    rw [inner_pair,pair_congr (he i) EventuallyEq.rfl]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [inner_pair]
    exact pair_congr (((hs.1 i).1.1.2.2 j).1.coeFn_toLp) EventuallyEq.rfl
  · apply orthonormal_iff_ite.mpr
    intro i j
    rw [inner_pair, pair_congr (he j) (he i),hs.2.1]
    simp only [eq_comm]
  · intro x hx
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    apply hs.2.2.1 x (Lp.memLp _)
    intro i
    rw [pair_congr EventuallyEq.rfl (he i).symm, ← inner_pair]
    exact hx i

theorem graph_bessel {u : ℕ → graph Ω} (hu : ∀ i, WeakMode Ω (S.μ i) (u i))
    (he : Orthonormal ℂ (fun i => incl Ω (u i))) (v : graph Ω) :
    Summable (fun i => (S.μ i + 1) * ‖⟪incl Ω (u i),incl Ω v⟫‖ ^ 2) ∧
    ∑' i, (S.μ i + 1) * ‖⟪incl Ω (u i),incl Ω v⟫‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hn (i) : 0 < ‖u i‖ := norm_pos_iff.mpr fun hi =>
    he.ne_zero i (by simp [hi])
  have hm (i) : ‖u i‖ ^ 2 = S.μ i + 1 := by
    have h := hu i (u i)
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,he.1 i] at h
    apply Complex.ofReal_injective
    simpa using h
  let w := fun i => ((‖u i‖ : ℂ)⁻¹) • u i
  have hw' (i) (x : graph Ω) : ⟪x,w i⟫ = (‖u i‖ : ℂ)⁻¹ * ⟪x,u i⟫ :=
    inner_smul_right x (u i) (‖u i‖ : ℂ)⁻¹
  have hw : Orthonormal ℂ w := by
    constructor
    · intro i
      unfold w
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (hn i).ne']
    · intro i j hij
      rw [hw',← inner_conj_symm,hw',hu i (u j),he.2 hij.symm,mul_zero,mul_zero,
        map_zero,mul_zero]
  have h (i) : ‖⟪w i,v⟫‖ ^ 2 = (S.μ i + 1) * ‖⟪incl Ω (u i),incl Ω v⟫‖ ^ 2 := by
    rw [norm_inner_symm,norm_inner_symm (incl Ω (u i)),
      hw',hu i v,← Complex.ofReal_one,← Complex.ofReal_add,← hm,
      Complex.ofReal_pow,← mul_assoc,sq (‖u i‖ : ℂ),← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hn i).ne'),one_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),mul_pow]
  simp_rw [← h]
  exact ⟨hw.inner_products_summable v,hw.tsum_inner_products_le v⟩

theorem low_projection {u : ℕ → graph Ω} (hu : ∀ i, WeakMode Ω (S.μ i) (u i))
    (he : Orthonormal ℂ (fun i => incl Ω (u i)))
    (ht : ∀ x, (∀ i, ⟪incl Ω (u i),x⟫ = 0) → x = 0)
    (v : graph Ω) (hv : 0 < ‖incl Ω v‖ ^ 2) {c : Cut} {t : ℝ}
    (hc : c.test (‖v‖ ^ 2) ((t ^ 2 + 1) * ‖incl Ω v‖ ^ 2)) :
    ∃ i ∈ below S c t, ⟪incl Ω (u i),incl Ω v⟫ ≠ 0 := by
  let e := fun i => incl Ω (u i)
  have hsp : (Submodule.span ℂ (range e))ᗮ = ⊥ := by
    refine bot_unique fun x hx => (Submodule.mem_bot _).mpr (ht x fun i => ?_)
    exact (Submodule.span ℂ (range e)).inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self i)) hx
  have ha := ((HilbertBasis.mkOfOrthogonalEqBot he hsp).hasSum_norm_inner_sq
    (incl Ω v)).mul_left (t ^ 2 + 1)
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at ha
  obtain ⟨hb,hl⟩ := graph_bessel hu he v
  by_contra! h
  have hle (i : ℕ) : (t ^ 2 + 1) * ‖⟪incl Ω (u i),incl Ω v⟫‖ ^ 2 ≤
      (S.μ i + 1) * ‖⟪incl Ω (u i),incl Ω v⟫‖ ^ 2 := by
    by_cases hi : i ∈ below S c t
    · simp [h i hi]
    · refine mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (sq_nonneg _)
      cases c <;> simp [below,Cut.test] at hi <;> exact le_of_not_gt (by grind)
  cases c with
  | strict =>
    exact lt_irrefl _ (lt_of_le_of_lt ((hasSum_le hle ha hb.hasSum).trans hl) hc)
  | closed =>
    have hn : ∃ i, ⟪incl Ω (u i),incl Ω v⟫ ≠ 0 := by
      by_contra! hh
      simp [ht _ hh] at hv
    obtain ⟨i,hi⟩ := hn
    have hμ : t ^ 2 < S.μ i := lt_of_not_ge (fun h' => hi (h i h'))
    have hx := hasSum_lt hle (i := i)
      (mul_lt_mul_of_pos_right (add_lt_add_left hμ _) (sq_pos_of_pos (norm_pos_iff.mpr hi)))
      ha hb.hasSum
    exact hx.not_ge (hl.trans hc)

end Weyl.Dirichlet
