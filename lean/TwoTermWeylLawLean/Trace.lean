module

public import TwoTermWeylLawLean.Powers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}

def below (S : Spectrum d) (c : Cut) (t : ℝ) := {j | c.test (S.μ j) (t^2)}

theorem finite_below (h : BasisFor Ω D σ S) (c : Cut) (t : ℝ) :
    (below S c t).Finite := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.2.2.2.eventually (eventually_gt_atTop (t^2)))
  refine (finite_Iio n).subset ?_
  intro j hj
  change j < n
  apply lt_of_not_ge
  intro he
  cases c
  · exact (hn j he).not_ge hj
  · exact (hn j he).not_ge (le_of_lt hj)

theorem diagonal_finite (c : Cut) (t : ℝ) (x : V d) (hf : (below S c t).Finite) :
    diagonal S c t x = ∑ j ∈ hf.toFinset, ‖(S.φ j).f x‖ ^ 2 := by
  unfold diagonal
  rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := hf.mem_toFinset.mp hj
    cases c <;> simp [below,Cut.test] at hj' ⊢ <;> simp [hj']
  · rw [Function.support_subset_iff']
    intro j hj
    cases c <;> simp [below,Cut.test] at hj ⊢ <;> grind

theorem mode_mass (h : BasisFor Ω D σ S) (j : ℕ) :
    (∫ x, ‖(S.φ j).f x‖ ^ 2 ∂dx Ω) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one]
  simpa only [pair,Complex.mul_conj,Complex.sq_norm,ite_true] using h.2.1 j j

theorem trace_count (h : BasisFor Ω D σ S) (c : Cut) (t : ℝ) :
    (∫ x, diagonal S c t x ∂dx Ω) = count S.μ c 1 t := by
  have hf := finite_below h c t
  have hi : ∀ j, Integrable (fun x => ‖(S.φ j).f x‖ ^ 2) (dx Ω) := by
    intro j
    exact MemLp.integrable_norm_pow (p := 2) (by simpa using (h.1 j).1.1.1) (by decide)
  simp_rw [diagonal_finite c t _ hf]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [mode_mass h,Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold count
  simp only [pow_one,mul_one]
  exact congrArg Nat.cast (Set.ncard_eq_toFinset_card _ hf).symm

theorem volume_one (Ω : Set (V d)) : (∫ _ : V d, (1 : ℂ) ∂dx Ω) = (vol Ω : ℂ) := by
  rw [integral_const,Complex.real_smul,mul_one]
  simp only [dx,vol,measureReal_def,Measure.restrict_apply_univ]

theorem area_one (Ω : Set (V d)) :
    (∫ _ in frontier Ω, (1 : ℂ) ∂area Ω) = (surf Ω : ℂ) := by
  have hr : (area Ω).restrict (frontier Ω) = area Ω := by
    unfold area
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]
  rw [hr,integral_const,Complex.real_smul,mul_one]
  rfl

theorem area_signed (Ω : Set (V d)) (w : Wall) :
    ((∫ _ in frontier Ω \ w.D Ω, (1 : ℂ) ∂area Ω) -
      (∫ _ in w.D Ω, (1 : ℂ) ∂area Ω)) = (w.sign : ℂ) * (surf Ω : ℂ) := by
  cases w <;> simp only [Wall.D,Wall.sign,sdiff_self,sdiff_empty,area_one] <;> simp

theorem constant_weight (w : Wall) (c : Cut) (h : BasisFor Ω (w.D Ω) σ S)
    (hw : WeightedLaw Ω (w.D Ω) S c (fun _ => 1)) :
    Law Ω (count S.μ c 1) (a d) (w.sign * b d) := by
  have he : (fun t : ℝ => (remainder Ω (count S.μ c 1) (a d) (w.sign * b d) t : ℂ))
      =o[atTop] (fun t : ℝ => t ^ (d-1)) := by
    refine Asymptotics.IsLittleO.congr' hw (Eventually.of_forall fun t => ?_) (EventuallyEq.refl ..)
    simp only [one_mul,integral_complex_ofReal,trace_count h,volume_one,area_signed,remainder]
    push_cast
    ring
  exact isLittleO_iff.mpr fun ε hε => by
    simpa only [Complex.norm_real] using (isLittleO_iff.mp he hε)

theorem pure_partition (Ω : Set (V d)) (w : Wall) : Partition Ω (w.D Ω) := by
  cases w <;> simp [Partition,Wall.D,isClosed_frontier]

/-- Includes smooth Robin on the full boundary when w is Neumann. -/
theorem smooth_scalar_of_local (h : LocalE Ω) (w : Wall) (hσ : ContDiff ℝ ∞ σ) :
    Spectral Ω (w.D Ω) σ fun T => ∀ c m, 1 ≤ m →
      Law Ω (count T.μ c m) (a d) (w.sign * b d) := by
  apply all_powers
  obtain ⟨hs,hh⟩ := h _ (pure_partition Ω w) _ hσ
  exact ⟨hs,fun T hT c => constant_weight w c hT ((hh T hT c).2 _ contDiff_const)⟩

end Weyl

