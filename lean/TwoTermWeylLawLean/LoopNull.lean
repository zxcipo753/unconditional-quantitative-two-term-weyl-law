module

public import TwoTermWeylLawLean.LoopDerivative

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

variable {d : ℕ} {Ω : Set (V d)} {q : ℕ} {S : Set (Logbook d)} {x : Logbook d}

theorem line_sign {u v : V d} (hv : v ≠ 0) (hu : ‖u‖ = ‖v‖)
    (ht : ∀ w, ⟪w,v⟫ = 0 → ⟪w,u⟫ = 0) : u = v ∨ u = -v := by
  let c := ⟪u,v⟫ / ⟪v,v⟫
  have hn : ⟪v,v⟫ ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  have hp : ⟪u - c • v,v⟫ = 0 := by
    unfold c
    rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ hn,sub_self]
  have he : u = c • v := by
    have hh : ⟪u - c • v,u - c • v⟫ = 0 := by
      rw [inner_sub_right,real_inner_smul_right,ht _ hp,hp,mul_zero,sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)
  rw [he,norm_smul,Real.norm_eq_abs] at hu
  have hc := mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (hu.trans (one_mul ‖v‖).symm)
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc with h | h
  · left
    simpa only [h,one_smul] using he
  · right
    simpa only [h,neg_one_smul] using he

theorem transverse_vector (hd : 2 ≤ d) {v : V d} (hv : v ≠ 0) :
    ∃ w : V d, w ≠ 0 ∧ ⟪w,v⟫ = 0 := by
  have hp := norm_pos_iff.mpr hv
  obtain ⟨w,hw,he⟩ := perpendicular hd (v := ‖v‖⁻¹ • v) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne'])
  rw [real_inner_smul_right] at he
  exact ⟨w,hw,(mul_eq_zero.mp he).resolve_left (inv_ne_zero hp.ne')⟩

def changed (Ω : Set (V d)) (q : ℕ) : Set (Logbook d) :=
  {x | closedPath Ω q x ∧ speedVec x q ≠ x.1.2}

/-- At a regular zero of the spatial defect, exclude final velocity
other than the initial one or its negative. Then treat the negative
case on its own set, where the velocity equation also differentiates. -/
theorem changed_null (hΩ : Domain Ω) (q : ℕ) :
    ((volume : Measure (V d)).prod volume) (Prod.fst '' changed Ω q) = 0 := by
  let A : Set (Logbook d) := {x ∈ changed Ω q | speedVec x q ≠ -x.1.2}
  let B : Set (Logbook d) := {x ∈ changed Ω q | speedVec x q = -x.1.2}
  have he : changed Ω q = A ∪ B := by
    ext x
    exact ⟨fun hx => (ne_or_eq (speedVec x q) (-x.1.2)).imp
      (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩), fun h => h.elim And.left And.left⟩
  rw [he,image_union]
  apply measure_union_null
  · apply projection_null
    intro x hx h
    obtain ⟨_,_,_,hv⟩ := final_velocity hΩ hx h (q := q) (fun _ hy => hy.1.1)
    have hh := hx.1.1.1
    exact (line_sign hh.1 (hh.2.2.2.1 q le_rfl) (fun w hw => (hv w hw).2)).elim
      hx.1.2 hx.2
  · apply projection_null
    intro x hx h
    obtain ⟨U,hu,hU,hv⟩ := final_velocity hΩ hx h (q := q) (fun _ hy => hy.1.1)
    obtain ⟨w,hw,hp⟩ := transverse_vector hΩ.1 hx.1.1.1.1
    have dv : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (V d) (V d)) x.1 :=
      hasFDerivAt_snd
    have he := h.vector (((hu.differentiableAt one_ne_zero).hasFDerivAt).add dv) (by
      filter_upwards [hU,self_mem_nhdsWithin] with y hy hys
      change U y.1 + y.1.2 = 0
      rw [hy,hys.2,neg_add_cancel])
    have hh : fderiv ℝ U x.1 (0,w) + w = 0 := DFunLike.congr_fun he (0,w)
    rw [(hv w hp).1,← two_smul ℝ] at hh
    exact smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hw hh

end Variation
end Weyl
