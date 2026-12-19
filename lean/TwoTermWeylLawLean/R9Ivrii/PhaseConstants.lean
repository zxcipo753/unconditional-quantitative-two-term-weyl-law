module
public import TwoTermWeylLawLean.R9Ivrii.FractionCommute
public import TwoTermWeylLawLean.R9Ivrii.TaylorAgree

/-! ## The constants in the fraction field of the phase series

If a constant fraction has no series representative, every possible
denominator vanishes at the centre. Differentiating the identity shows
that the same holds for all its coordinate-wise derivatives. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {L : Type} [Field L] {W : Vars n → Weights n}
    {D : Vars n → Derivation ℤ L L} {z : L}

theorem derivative_ratio {ι : R n →+* L} (hw : TotalFrame W)
    (hd : ∀ i f, D i (ι f) = ι (vary (W i) f)) (hz : z ∈ stationary D)
    {f g : R n} (he : z * ι g = ι f) (j : Vars n) :
    z * ι (pderiv j g) = ι (pderiv j f) := by
  have ht (i) : z * ι (vary (W i) g) = ι (vary (W i) f) := by
    have h := congrArg (D i) he
    rwa [Derivation.leibniz,hz i,smul_zero,add_zero,smul_eq_mul,hd,hd] at h
  let w : Weights n := Pi.single j 1
  obtain ⟨b,hb⟩ := hw w
  have h (s : R n) : pderiv j s = ∑ i, b i * vary (W i) s := by
    rw [← hb]
    simp [vary_apply,w,Pi.single_apply]
  rw [h,h f,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_mul,mul_left_comm,ht]

variable [Algebra (R n) L] [IsFractionRing (R n) L]

theorem stationary_series (hw : TotalFrame W)
    (hd : ∀ i f, D i (algebraMap (R n) L f) = algebraMap (R n) L (vary (W i) f))
    (hz : z ∈ stationary D) : ∃ f : R n, z = algebraMap (R n) L f := by
  let ι := algebraMap (R n) L
  by_contra h
  have h0 {f g : R n} (he : z * ι g = ι f) : constantCoeff g = constantCoeff (0 : R n) := by
    rw [map_zero]
    by_contra hn
    have hu : IsUnit g := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
    obtain ⟨u,hu⟩ := hu.exists_right_inv
    apply h
    refine ⟨f*u,?_⟩
    rw [map_mul,← he,mul_assoc,← map_mul,hu,map_one,mul_one]
  have ht (k : ℕ) {f g : R n} (he : z * ι g = ι f) : AgreeThrough k g 0 := by
    induction k generalizing f g with
    | zero => exact AgreeThrough.center (h0 he)
    | succ k ih =>
      apply AgreeThrough.succ (h0 he)
      intro i
      rw [map_zero]
      exact ih (derivative_ratio hw hd hz he i)
  obtain ⟨f,g,hg,he⟩ := IsFractionRing.div_surjective (R n) z
  have hn : ι g ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hg
  have hzero := eq_of_agreeThrough fun k => ht k ((eq_div_iff hn).mp he.symm)
  exact hn (by rw [hzero,map_zero])

theorem frame_constants (hw : TotalFrame W)
    (hd : ∀ i f, D i (algebraMap (R n) L f) = algebraMap (R n) L (vary (W i) f))
    (hz : z ∈ stationary D) : ∃ r : ℝ, z = algebraMap (R n) L (C r) := by
  obtain ⟨f,he⟩ := stationary_series hw hd hz
  have h : f = C (constantCoeff f) := by
    apply pderiv.ext
    · intro i
      have ht := derivative_ratio (f := f) (g := 1) hw hd hz (by rw [map_one,mul_one,he]) i
      rw [pderiv_one,map_zero,mul_zero] at ht
      rw [pderiv_C]
      exact IsFractionRing.injective (R n) L (ht.symm.trans (map_zero _).symm)
    · rw [constantCoeff_C]
  exact ⟨constantCoeff f,he.trans (congrArg _ h)⟩

end Ivrii.Formal
