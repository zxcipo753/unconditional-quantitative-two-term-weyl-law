module
public import TwoTermWeylLawLean.R9Ivrii.LeadingSquare

/-! ## The Hessian of a square at a zero has rank at most one

The square root is allowed to have an apparent pole. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal.Expansion

variable {I K M : Type} [Field K] [Field M]
    [Algebra (MvPowerSeries I K) M] [IsFractionRing (MvPowerSeries I K) M]
    {s : MvPowerSeries I K} {u : M}

theorem square_quadratic [Finite I] (he : u ^ 2 = algebraMap _ _ s)
    (hs : (↑(2 : ℕ) : ℕ∞) ≤ s.order) :
    ∃ t, t ^ 2 = homogeneousComponent 2 s := by
  by_cases hz : s = 0
  · exact ⟨0,by simp [hz]⟩
  obtain ⟨x,y,hy,h⟩ := clear_square he
  have hh := order_equation hy hz h
  have hsy := ne_zero_iff_order_finite.mp hy
  have hx : x ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at h
    exact mul_ne_zero hz (mul_ne_zero hy hy) h.symm
  have hq : 2 ≤ s.order.toNat := by
    rw [← ne_zero_iff_order_finite.mp hz] at hs
    exact_mod_cast hs
  let b := y.order.toNat
  have ha : ↑(1+b) ≤ x.order := by
    rw [← ne_zero_iff_order_finite.mp hx]
    exact Nat.cast_le.mpr (show 1+b ≤ x.order.toNat by unfold b; omega)
  refine component_square (x := x) (a := 1+b) hsy ?_
  rw [← homogeneousComponent_mul_of_le_order ha ha,h,
    show 1+b+(1+b) = 2+(b+b) by omega,
    homogeneousComponent_mul_of_le_order hs (show ↑(b+b) ≤ (y*y).order by
      rw [order_mul,Nat.cast_add,hsy]),
    homogeneousComponent_mul_of_le_order hsy.le hsy.le]

theorem component_hessian (s : MvPowerSeries I K) (i j : I) :
    constantCoeff (pderiv i (pderiv j (homogeneousComponent 2 s))) =
    constantCoeff (pderiv i (pderiv j s)) := by
  simp only [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv,coeff_homogeneousComponent,
    map_add,Finsupp.degree_single,zero_add,one_add_one_eq_two,ite_true]

theorem square_hessian [Finite I] (he : u ^ 2 = algebraMap _ _ s)
    (hs : (↑(2 : ℕ) : ℕ∞) ≤ s.order) :
    ∃ v : I → K, ∀ i j, constantCoeff (pderiv i (pderiv j s)) = 2 * v i * v j := by
  obtain ⟨t,ht⟩ := square_quadratic he hs
  have h0 : constantCoeff t = 0 := by
    have h : constantCoeff (t^2) = 0 := by
      rw [ht,← coeff_zero_eq_constantCoeff_apply,coeff_homogeneousComponent]
      simp
    rw [map_pow] at h
    by_contra hn
    exact pow_ne_zero _ hn h
  refine ⟨fun i => constantCoeff (pderiv i t), fun i j => ?_⟩
  rw [← component_hessian,← ht,sq]
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,h0,zero_mul,zero_add]
  ring

end Ivrii.Formal.Expansion
