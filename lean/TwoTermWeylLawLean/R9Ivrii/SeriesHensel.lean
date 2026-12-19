module
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! ## Lifting a simple root modulo the parameter of an ordinary power series -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc

variable {K : Type} [Field K] {p : Polynomial (PowerSeries K)} {a : K}

theorem series_hensel (hm : p.Monic)
    (h : eval₂ PowerSeries.constantCoeff a p = 0)
    (hd : eval₂ PowerSeries.constantCoeff a (derivative p) ≠ 0) :
    ∃ b : PowerSeries K, p.IsRoot b ∧ PowerSeries.constantCoeff b = a := by
  let I : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
  let b := PowerSeries.C a
  have hb : PowerSeries.constantCoeff b = a := PowerSeries.constantCoeff_C _
  have hv (g : Polynomial (PowerSeries K)) :
      PowerSeries.constantCoeff (g.eval b) = eval₂ PowerSeries.constantCoeff a g := by
    rw [← eval₂_at_apply,hb]
  have hi : p.eval b ∈ I := by
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,hv,h]
  have hu : IsUnit ((derivative p).eval b) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,hv,isUnit_iff_ne_zero]
    exact hd
  obtain ⟨c,hc,hc'⟩ := HenselianRing.is_henselian (I := I) p hm b hi
    (hu.map (Ideal.Quotient.mk I))
  rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,hb] at hc'
  exact ⟨c,hc,sub_eq_zero.mp hc'⟩

theorem normalize_root {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {p : Polynomial R} {x : A} (hu : IsUnit p.leadingCoeff) (hx : aeval x p = 0) :
    ∃ b : R, IsUnit b ∧ (p * C b).Monic ∧ aeval x (p * C b) = 0 := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  exact ⟨b,isUnit_of_mul_isUnit_right (hb ▸ isUnit_one),
    monic_mul_C_of_leadingCoeff_mul_eq_one hb,by rw [map_mul,hx,zero_mul]⟩

end Ivrii.Formal.NullArc
