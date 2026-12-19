module
public import TwoTermWeylLawLean.R9Ivrii.TaylorIndependence
import Mathlib.Tactic.Abel

/-! ## Prescribing the motion of the far endpoint of a chord (§2.1)

The change of horizontal coordinate is multiplied by the signed chord
parameter. The parameter need not be a unit of the series ring. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p r u : V n} {G H : Graph n} {t : R n}

theorem chord_motion (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (hh : H.Incident r) (he : r = p + t • u)
    (hp : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hr : constantCoeff (u ⬝ᵥ H.normal r) ≠ 0)
    {X : V n} (hx : H.normal r ⬝ᵥ X = 0) :
    ∃ w, variation w p = 0 ∧ variation w r = t • X := by
  let Y := X - (u ⬝ᵥ X) • u
  have hy : u ⬝ᵥ Y = 0 := by
    rw [show Y = _ - _ from rfl,dotProduct_sub,dotProduct_smul,hu,
      smul_eq_mul,mul_one,sub_self]
  obtain ⟨w,hw,hv⟩ := lift_motion hf hu hg hp (X := 0) (dotProduct_zero _) hy
  have hd : variation w r = t • X + (vary w t - t*(u ⬝ᵥ X)) • u := by
    rw [he,variation_add,hw,zero_add,variation_smul,hv]
    simp only [Y,smul_sub,smul_smul,sub_smul]
    abel
  have hn : H.normal r ⬝ᵥ u ≠ 0 := by
    rw [dotProduct_comm]
    exact fun h => hr (by rw [h,map_zero])
  have h0 := variation_tangent hh w
  rw [hd,dotProduct_add,dotProduct_smul,dotProduct_smul,hx,smul_zero,zero_add,
    smul_eq_mul] at h0
  exact ⟨w,hw,by rw [hd,(mul_eq_zero.mp h0).resolve_right hn,zero_smul,add_zero]⟩

theorem chord_basis (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (hh : H.Incident r) (he : r = p + t • u)
    (hp : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hr : constantCoeff (u ⬝ᵥ H.normal r) ≠ 0) (i : Fin n) :
    ∃ w, variation w p = 0 ∧ ∀ j, vary w (r (H.axes (some j))) =
      t * (Pi.single i 1 : Fin n → R n) j := by
  let k := H.axes (some i)
  let N := H.normal r
  let X : V n := Pi.single k 1 - N k • Pi.single (H.axes none) 1
  have hx : N ⬝ᵥ X = 0 := by
    rw [show X = _ - _ from rfl,dotProduct_sub,dotProduct_single_one,
      dotProduct_smul,dotProduct_single_one,smul_eq_mul]
    simp [N,Graph.normal]
  obtain ⟨w,hw,hv⟩ := chord_motion hf hu hg hh he hp hr hx
  refine ⟨w,hw,fun j => ?_⟩
  change variation w r (H.axes (some j)) = _
  rw [hv]
  simp [X,k,Pi.single_apply]

end Ivrii.Formal
