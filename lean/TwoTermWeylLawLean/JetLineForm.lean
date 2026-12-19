module

public import TwoTermWeylLawLean.JetCoordinates

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {U P : V k → V d} {a b : V k → V (d-1)}

/-- Differential of the incoming line coordinates on any solution jet. -/
theorem incoming_linear (hj : 1 ≤ j) (hu : ContDiff ℝ ∞ U) (hp : ContDiff ℝ ∞ P)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hs : same j (fun s => dropLast (U s)) (fun s => last (U s) • a s))
    (ht : same j (fun s => dropLast (P s)) (fun s => b s + last (P s) • a s))
    (x : V k) :
    offset (a 0) (fderiv ℝ U 0 x) = last (U 0) • fderiv ℝ a 0 x ∧
    offset (a 0) (fderiv ℝ P 0 x) =
      fderiv ℝ b 0 x + last (P 0) • fderiv ℝ a 0 x := by
  have hU := first_test hu x
  have hP := first_test hp x
  have hA := first_test ha x
  have hB := first_test hb x
  have h₁ := hs.test hj (drop_test hU) ((last_test hU).smul hA)
  have h₂ := ht.test hj (drop_test hP) (hB.add ((last_test hP).smul hA))
  simp only [offset_apply,h₁,h₂,← add_assoc,add_sub_cancel_right,true_and]

theorem coords_surject (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : Function.Bijective (fderiv ℝ (fun s => (a s,b s)) 0))
    (p q : V (d-1)) : ∃ x, fderiv ℝ a 0 x = p ∧ fderiv ℝ b 0 x = q := by
  obtain ⟨x,hx⟩ := h.2 (p,q)
  have hd := ((ha.differentiable (by simp) 0).hasFDerivAt.prodMk
    (hb.differentiable (by simp) 0).hasFDerivAt).fderiv
  rw [hd] at hx
  exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩

/-- The canonical two-form cannot vanish in independent incoming line
coordinates. Take a nonzero angular variation, and a pure translation
whose displacement agrees with that angular variation modulo the ray. -/
theorem line_asymmetry (hd : 2 ≤ d) (hj : 1 ≤ j)
    (hu : ContDiff ℝ ∞ U) (hp : ContDiff ℝ ∞ P)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hs : same j (fun s => dropLast (U s)) (fun s => last (U s) • a s))
    (ht : same j (fun s => dropLast (P s)) (fun s => b s + last (P s) • a s))
    (hn : same j (fun s => ⟪U s,U s⟫) (fun _ => 1))
    (hz : last (U 0) ≠ 0)
    (hi : Function.Bijective (fderiv ℝ (fun s => (a s,b s)) 0)) :
    ∃ x y, ⟪fderiv ℝ U 0 x,fderiv ℝ P 0 y⟫ ≠ ⟪fderiv ℝ U 0 y,fderiv ℝ P 0 x⟫ := by
  have hfa : front d (U 0) = rear d (U 0) • a 0 := by
    rw [rear_apply]
    exact hs.1
  have hne : rear d (U 0) ≠ 0 := by rw [rear_apply]; exact hz
  let k₀ : Fin (d-1) := ⟨0,by omega⟩
  have he : (axis k₀ : V (d-1)) ≠ 0 := by
    intro he
    have he' := congrArg (fun v : V (d-1) => v k₀) he
    simp [axis] at he'
  obtain ⟨x,hx,_⟩ := coords_surject ha hb hi (axis k₀) 0
  let t := fderiv ℝ U 0 x
  have hT : t ≠ 0 := by
    intro hz'
    have hh := (incoming_linear hj hu hp ha hb hs ht x).1
    rw [show fderiv ℝ U 0 x = 0 from hz',map_zero,hx] at hh
    exact smul_ne_zero hz he hh.symm
  obtain ⟨y,hy,hy'⟩ := coords_surject ha hb hi 0 (offset (a 0) t)
  obtain ⟨hU,hP⟩ := incoming_linear hj hu hp ha hb hs ht y
  rw [hy,smul_zero] at hU
  rw [hy,hy',smul_zero,add_zero] at hP
  have hY := along_zero hfa hne hU (unit_tangent hu hn hj y)
  have hD : offset (a 0) (fderiv ℝ P 0 y - t) = 0 := by rw [map_sub,hP,sub_self]
  obtain ⟨l,hl⟩ : ∃ l : ℝ, fderiv ℝ P 0 y = t + l • U 0 := by
    exact ⟨_,sub_eq_iff_eq_add'.mp (along_line hfa hne hD)⟩
  refine ⟨x,y,?_⟩
  rw [hY,inner_zero_left,hl,inner_add_right,real_inner_smul_right,
    unit_tangent hu hn hj x,mul_zero,add_zero]
  exact (real_inner_self_pos.mpr hT).ne'

end Jet
end Weyl
