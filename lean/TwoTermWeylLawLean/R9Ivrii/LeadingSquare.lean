module
public import TwoTermWeylLawLean.R9Ivrii.SeriesSquare
public import TwoTermWeylLawLean.R9Ivrii.SlopeField

/-! ## Initial homogeneous term of a square

A rational square which is regular to order at least two at a point has
a square quadratic part. Only integral closure of a polynomial ring is used. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal.Expansion

variable {I K : Type} [Field K]

theorem polynomial_of_component [Finite I] (p : ℕ) (s : MvPowerSeries I K) :
    ∃ A : MvPolynomial I K, MvPolynomial.toMvPowerSeries A = homogeneousComponent p s := by
  refine ⟨truncTotal (p+1) (homogeneousComponent p s),?_⟩
  ext d
  rw [MvPolynomial.coeff_coe]
  rw [coeff_truncTotal_eq_ite,coeff_homogeneousComponent]
  by_cases h : d.degree = p
  · simp [h]
  · simp [h]

theorem polynomial_square {A B T : MvPolynomial I K} (hb : B ≠ 0)
    (he : A*A = T*(B*B)) : ∃ U, U ^ 2 = T := by
  let M := FractionRing (MvPolynomial I K)
  let j := algebraMap (MvPolynomial I K) M
  have hi : Function.Injective j := IsFractionRing.injective _ _
  have hb' : j B ≠ 0 := fun h => hb (hi (h.trans (map_zero _).symm))
  have hh : (j A / j B) ^ 2 = j T := by
    rw [sq,div_mul_div_comm,div_eq_iff (mul_ne_zero hb' hb'),← map_mul,he,map_mul,map_mul]
  have hi' : IsIntegral (MvPolynomial I K) ((j A / j B) ^ 2) := by
    rw [hh]
    exact isIntegral_algebraMap
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := MvPolynomial I K) (by decide : 0 < 2) hi'
  exact ⟨p, hi (by rw [map_pow,show j p = _ from hp,hh])⟩

theorem component_square [Finite I] {s x y : MvPowerSeries I K} {a b c : ℕ}
    (hy : ↑b = y.order)
    (he : homogeneousComponent a x * homogeneousComponent a x =
      homogeneousComponent c s * (homogeneousComponent b y * homogeneousComponent b y)) :
    ∃ u : MvPowerSeries I K, u ^ 2 = homogeneousComponent c s := by
  obtain ⟨A,ha⟩ := polynomial_of_component a x
  obtain ⟨B,hb⟩ := polynomial_of_component b y
  obtain ⟨T,ht⟩ := polynomial_of_component c s
  have hn : B ≠ 0 := by
    intro h
    apply homogeneousComponent_of_order hy
    rw [← hb,h,MvPolynomial.coe_zero]
  have hh : A*A = T*(B*B) := by
    apply MvPolynomial.coe_injective I K
    rw [MvPolynomial.coe_mul,MvPolynomial.coe_mul,MvPolynomial.coe_mul,ha,hb,ht,he]
  obtain ⟨U,hu⟩ := polynomial_square hn hh
  exact ⟨MvPolynomial.toMvPowerSeries U,by rw [← MvPolynomial.coe_pow,hu,ht]⟩

end Ivrii.Formal.Expansion
