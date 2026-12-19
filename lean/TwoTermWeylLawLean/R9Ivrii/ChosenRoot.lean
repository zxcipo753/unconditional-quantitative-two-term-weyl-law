module
public import TwoTermWeylLawLean.R9Ivrii.ArcOrigin

/-! ## Hensel lifting recovers the chosen intersection

A simple residual root has only one lift among roots in the ambient
field that specialize to it. This prevents changing the chosen sheet. -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc.Origin

variable {K M : Type} [Field K] [Field M] [Algebra (PowerSeries K) M]
    {o : Origin K M} {x : M} {a : K} {p : Polynomial (PowerSeries K)}

theorem Res.monic_lift (h : o.Res x a) (hm : p.Monic) (hz : aeval x p = 0)
    (hd : eval₂ PowerSeries.constantCoeff a (derivative p) ≠ 0) :
    ∃ b : PowerSeries K, algebraMap _ M b = x ∧ PowerSeries.constantCoeff b = a := by
  have h0 := h.eval p
  rw [hz] at h0
  obtain ⟨b,hb,hb'⟩ := series_hensel hm (h0.unique o.zero) hd
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hb
  have hq0 : eval₂ PowerSeries.constantCoeff a q ≠ 0 := by
    intro he
    apply hd
    rw [hq,derivative_mul,eval₂_add,eval₂_mul,eval₂_mul,he,mul_zero,zero_add,
      eval₂_sub,eval₂_X,eval₂_C,hb',sub_self,zero_mul]
  rw [hq,map_mul,map_sub,aeval_X,aeval_C] at hz
  exact ⟨b,(sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
    ((h.eval q).ne_zero hq0))).symm,hb'⟩

theorem integral_root (hu : IsUnit p.leadingCoeff) (hz : aeval x p = 0) :
    IsIntegral (PowerSeries K) x := by
  obtain ⟨b,_,hm,h0⟩ := normalize_root hu hz
  exact ⟨_,hm,h0⟩

theorem Res.lift (h : o.Res x a) (hu : IsUnit p.leadingCoeff) (hz : aeval x p = 0)
    (hd : eval₂ PowerSeries.constantCoeff a (derivative p) ≠ 0) :
    ∃ b : PowerSeries K, algebraMap _ M b = x ∧ PowerSeries.constantCoeff b = a := by
  obtain ⟨b,hb,hm,h0⟩ := normalize_root hu hz
  apply h.monic_lift hm h0
  rw [derivative_mul,derivative_C,mul_zero,add_zero,eval₂_mul,eval₂_C]
  exact mul_ne_zero hd (hb.map PowerSeries.constantCoeff).ne_zero

end Ivrii.Formal.NullArc.Origin
