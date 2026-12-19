module
public import TwoTermWeylLawLean.R9Ivrii.FreshConstants
public import Mathlib.RingTheory.PowerSeries.Order

/-! ## Enlarging an algebraically closed coefficient field creates no new squares -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {K B T U : Type} [Field K] [Field B] [Field T] [Field U]
    [Algebra (PowerSeries K) T] [IsFractionRing (PowerSeries K) T]
    [Algebra (PowerSeries B) U] [IsFractionRing (PowerSeries B) U]
    {j : K →+* B} {k : T →+* U}

theorem map_order (j : K →+* B) {p : PowerSeries K} (h : p ≠ 0) :
    (map j p).order = p.order := by
  have hh := coeff_order h
  have ht : coeff p.order.toNat (map j p) ≠ 0 := by
    rw [coeff_map]
    exact (map_ne_zero_iff j j.injective).mpr hh
  exact le_antisymm ((order_le _ ht).trans (coe_toNat_order h).le) (le_order_map j)

variable [CharZero K] [IsAlgClosed K]

open Polynomial in
theorem unit_series_square {p : PowerSeries K} (hp : constantCoeff p ≠ 0) :
    ∃ s : PowerSeries K, s ^ 2 = p := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff p) (by decide : 0 < 2)
  have hn : a ≠ 0 := fun he => hp (by rw [← ha,he,zero_pow (by decide)])
  let f := Polynomial.X ^ 2 - Polynomial.C p
  have he : Polynomial.eval₂ PowerSeries.constantCoeff a f = 0 := by
    unfold f
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,Polynomial.eval₂_C,ha,sub_self]
  have hd : Polynomial.eval₂ PowerSeries.constantCoeff a (derivative f) ≠ 0 := by
    simp [f,hn]
  obtain ⟨s,hs,_⟩ := series_hensel (monic_X_pow_sub_C p (by decide : 2 ≠ 0)) he hd
  exact ⟨s,by simpa [Polynomial.IsRoot.def,sub_eq_zero] using hs⟩

theorem series_square_descend {p : PowerSeries K} {t : PowerSeries B}
    (he : t ^ 2 = map j p) : ∃ s : PowerSeries K, s ^ 2 = p := by
  by_cases hp : p = 0
  · exact ⟨0,by simp [hp]⟩
  have h : p.order.toNat = t.order.toNat * 2 := by
    rw [← map_order j hp,← he,order_pow,nsmul_eq_mul,ENat.toNat_mul]
    simp [mul_comm]
  obtain ⟨s,hs⟩ := unit_series_square (p := p.divXPowOrder)
    (by rw [constantCoeff_divXPowOrder]; exact coeff_order hp)
  exact ⟨X ^ t.order.toNat * s,by rw [mul_pow,hs,← pow_mul,← h,X_pow_order_mul_divXPowOrder]⟩

theorem fraction_square_descend
    (hk : ∀ s : PowerSeries K, k (algebraMap (PowerSeries K) T s) =
      algebraMap (PowerSeries B) U (map j s))
    {x : T} {t : U} (he : t ^ 2 = k x) : ∃ w : T, w ^ 2 = x := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (PowerSeries K) x
  let d := algebraMap (PowerSeries K) T q
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) T)).mpr
    (nonZeroDivisors.ne_zero hq)
  have hm : (t * k d) ^ 2 = algebraMap (PowerSeries B) U (map j (p*q)) := by
    rw [mul_pow,he,← map_pow,← _root_.map_mul,← hk,_root_.map_mul (algebraMap (PowerSeries K) T)]
    change k (_ / d * d ^ 2) = k (_ * d)
    rw [pow_two,← mul_assoc,div_mul_cancel₀ _ hd]
  have hi : IsIntegral (PowerSeries B) ((t * k d) ^ 2) := hm.symm ▸ isIntegral_algebraMap
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := PowerSeries B) (by decide : 0 < 2) hi
  obtain ⟨s,hs⟩ := series_square_descend (p := p*q) (t := r) (j := j) (by
    apply IsFractionRing.injective (PowerSeries B) U
    rw [map_pow,hr,hm])
  refine ⟨algebraMap (PowerSeries K) T s / d,?_⟩
  rw [div_pow,← map_pow,hs,_root_.map_mul]
  change _ * d / d ^ 2 = _ / d
  rw [pow_two,mul_div_mul_right _ _ hd]

end Ivrii.Formal.NullArc
