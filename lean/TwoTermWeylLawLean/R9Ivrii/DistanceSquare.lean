module
public import TwoTermWeylLawLean.R9Ivrii.QuadraticSquare

/-! ## Necessary conditions for the square of a Euclidean distance

At any isotropic displacement, the velocity in each coordinate direction
annihilates the displacement. At a coincidence, the Gram matrix has rank
at most one. Both tests allow complex specializations. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal.Expansion

variable {I J K M : Type} [Field K] [CharZero K] [Field M] [Fintype J]
    [Algebra (MvPowerSeries I K) M] [IsFractionRing (MvPowerSeries I K) M]
    {s : J → MvPowerSeries I K} {u : M}

theorem iso_test (he : u ^ 2 = algebraMap _ _ (∑ k, s k ^ 2))
    (hs : ∑ k, constantCoeff (s k) ^ 2 = 0) (i : I) :
    ∑ k, constantCoeff (s k) * constantCoeff (pderiv i (s k)) = 0 := by
  have h0 : constantCoeff (∑ k, s k ^ 2) = 0 := by simpa only [map_sum,map_pow] using hs
  have hh := square_stationary he h0 i
  simp only [map_sum,sq,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    Finset.sum_add_distrib] at hh
  exact mul_left_cancel₀ (two_ne_zero' K) (by rw [mul_zero,two_mul,hh])

theorem diagonal_test [Finite I] (he : u ^ 2 = algebraMap _ _ (∑ k, s k ^ 2))
    (hs : ∀ k, constantCoeff (s k) = 0) :
    ∃ v : I → K, ∀ i j,
      ∑ k, constantCoeff (pderiv i (s k)) * constantCoeff (pderiv j (s k)) = v i * v j := by
  have ho : (↑(2 : ℕ) : ℕ∞) ≤ order (∑ k, s k ^ 2) := by
    apply nat_le_order
    intro d hd
    rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => coeff_of_lt_order
      (lt_of_lt_of_le (Nat.cast_lt.mpr hd) (le_order_pow_of_constantCoeff_eq_zero 2 (hs k)))
  obtain ⟨v,hv⟩ := square_hessian he ho
  refine ⟨v,fun i j => ?_⟩
  have hh := hv j i
  simp only [map_sum,sq,Derivation.leibniz,smul_eq_mul,map_add,map_mul,hs,zero_mul,Finset.sum_const_zero,zero_add,
    Finset.sum_add_distrib] at hh
  apply mul_left_cancel₀ (two_ne_zero' K)
  rw [two_mul,hh,mul_assoc,mul_comm (v j)]

end Ivrii.Formal.Expansion
