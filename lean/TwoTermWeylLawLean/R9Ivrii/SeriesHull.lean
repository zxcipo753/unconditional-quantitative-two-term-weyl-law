module
public import TwoTermWeylLawLean.R9Ivrii.SeriesField

/-! ## Independent constant terms put the full algebraic span inside the series ring -/

public section
noncomputable section
open PowerSeries Set
open MvPolynomial (aeval)
namespace Ivrii.Formal.NullArc

variable {I K M : Type} [Field K] [Field M] [Algebra (PowerSeries K) M]
    [Algebra ℝ K] [Algebra ℝ M] [IsScalarTower ℝ (PowerSeries K) M]
    {v : I → PowerSeries K} {u : I → M}

theorem generated_in_series (hu : algebraMap (PowerSeries K) M ∘ v = u)
    (hi : AlgebraicIndependent ℝ (constantCoeff ∘ v)) :
    InSeries K (coords u) := by
  let ι := algebraMap (PowerSeries K) M
  have he (p : MvPolynomial I ℝ) : ι (aeval v p) = aeval u p := by
    rw [map_aeval (f := ι) (fun r => (IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M r).symm),
      show ι ∘ v = u from hu]
  intro x hx
  obtain ⟨r,hr,s,hs,hx'⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (show x ∈ IntermediateField.adjoin ℝ (range u) from hx)
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨p,rfl⟩ := hr
  obtain ⟨q,rfl⟩ := hs
  by_cases hq : q = 0
  · exact ⟨0,by simp [hx',hq]⟩
  have hunit : IsUnit (aeval v q) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,map_aeval (coeff_real K),isUnit_iff_ne_zero]
    exact fun h => hq (algebraicIndependent_iff.mp hi q h)
  obtain ⟨r',hr'⟩ := hunit.exists_right_inv
  have hh := congrArg ι hr'
  rw [map_mul,he,map_one] at hh
  refine ⟨aeval v p * r',?_⟩
  change ι _ = x
  rw [map_mul,he,hx',div_eq_mul_inv,← inv_eq_of_mul_eq_one_right hh]
  rfl

theorem hull_in_series (o : Origin K M) (hu : algebraMap (PowerSeries K) M ∘ v = u)
    (hi : AlgebraicIndependent ℝ (constantCoeff ∘ v)) : InSeries K (hull u) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℝ M).injective
  exact fun _ hx => (generated_in_series hu hi).algebraic o (mem_hull.mp hx)

theorem hull_of_residues (o : Origin K M) {z : I → K}
    (hu : ∀ i, ∃ s : PowerSeries K, algebraMap (PowerSeries K) M s = u i ∧ constantCoeff s = z i)
    (hi : AlgebraicIndependent ℝ z) : InSeries K (hull u) := by
  choose v hv hz using hu
  exact hull_in_series o (v := v) (funext hv) (by rw [show constantCoeff ∘ v = z from funext hz]; exact hi)

end Ivrii.Formal.NullArc
