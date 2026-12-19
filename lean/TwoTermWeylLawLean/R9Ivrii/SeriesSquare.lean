module
public import TwoTermWeylLawLean.R9Ivrii.FieldExpansion
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! ## Order obstruction to a square in a field of multivariate series -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal.Expansion

variable {I K M : Type} [Field K] [Field M]
    [Algebra (MvPowerSeries I K) M] [IsFractionRing (MvPowerSeries I K) M]
    {s : MvPowerSeries I K} {u : M}

theorem clear_square (he : u ^ 2 = algebraMap _ _ s) :
    ∃ x y : MvPowerSeries I K, y ≠ 0 ∧ x*x = s*(y*y) := by
  let _ : IsDomain (MvPowerSeries I K) := NoZeroDivisors.to_isDomain _
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective (MvPowerSeries I K) u
  have h := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := M) hy
  rw [sq,div_mul_div_comm,div_eq_iff (mul_ne_zero h h)] at he
  refine ⟨x,y,nonZeroDivisors.ne_zero hy,?_⟩
  apply IsFractionRing.injective _ M
  rw [map_mul,map_mul,map_mul,he]

theorem order_equation {x y : MvPowerSeries I K} (hy : y ≠ 0) (hs : s ≠ 0)
    (h : x*x = s*(y*y)) :
    x.order.toNat + x.order.toNat = s.order.toNat + (y.order.toNat + y.order.toNat) := by
  have hx : x ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h
    exact mul_ne_zero hs (mul_ne_zero hy hy) h.symm
  have hh := congrArg order h
  rw [order_mul,order_mul,order_mul,← ne_zero_iff_order_finite.mp hx,
    ← ne_zero_iff_order_finite.mp hs,← ne_zero_iff_order_finite.mp hy] at hh
  exact_mod_cast hh

theorem square_stationary (he : u ^ 2 = algebraMap _ _ s) (hs : constantCoeff s = 0)
    (i : I) : constantCoeff (pderiv i s) = 0 := by
  by_contra hn
  have ho : s.order = 1 := by
    apply le_antisymm _ (one_le_order_iff_constCoeff_eq_zero.mpr hs)
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv] at hn
    simp only [zero_add,_root_.zero_apply,Nat.cast_zero,mul_one] at hn
    simpa only [Finsupp.degree_single,Nat.cast_one] using order_le hn
  have hz : s ≠ 0 := by
    intro h
    rw [h,map_zero,map_zero] at hn
    exact hn rfl
  obtain ⟨x,y,hy,h⟩ := clear_square he
  have hh := order_equation hy hz h
  rw [ho,ENat.toNat_one] at hh
  omega

end Ivrii.Formal.Expansion
