module

public import TwoTermWeylLawLean.AlongFlights
public import TwoTermWeylLawLean.NearWall

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

open Impact

variable {d : ℕ} {Ω : Set (V d)} {o : Orbit d} {z : State d} {s t C r : ℝ} {M : ℝ≥0∞}

theorem reflect_abs {N u : V d} (hn : ⟪N,N⟫ = 1) :
    |⟪N,reflect N u⟫| = |⟪N,u⟫| := by
  rw [reflect,inner_sub_right,real_inner_smul_right,hn,real_inner_comm u N,
    show ⟪u,N⟫ - 2 * ⟪u,N⟫ * 1 = -⟪u,N⟫ by ring,abs_neg]

theorem flight_incidence (ho : IsOpen Ω) (h : Regular Ω z o) {i : ℤ}
    (ht : t ∈ Icc (o.t i) (o.t (i+1))) :
    incidence Ω (flow Ω t z) = |⟪normal Ω (o.atFlight i t),o.u i⟫| := by
  rw [incidence,flight_position ho h ht]
  rcases ht.2.eq_or_lt with rfl|he
  · have hp := flow_at ho h (T := o.t (i+1)) (i := i+1) ⟨le_rfl,h.mono (by omega)⟩
    have hv : (flow Ω (o.t (i+1)) z).2.val = o.u (i+1) := congrArg Prod.snd hp
    rw [h.endpt,hv,h.step,reflect_abs (h.unitNormal _)]
  have hv : (flow Ω t z).2.val = o.u i :=
    congrArg Prod.snd (flow_at ho h (i := i) ⟨ht.1,he⟩)
  rw [hv]

theorem on_flight {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V d → F) (o : Orbit d) (i : ℤ) (hst : s ≤ t)
    (hd : ∀ u ∈ Icc s t, DifferentiableAt ℝ f (o.atFlight i u) ∧
      ‖fderiv ℝ f (o.atFlight i u) (o.u i)‖ ≤ C) :
    ‖f (o.atFlight i t) - f (o.atFlight i s)‖ ≤ C * (t-s) := by
  have hf (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivAt (f ∘ o.atFlight i) (fderiv ℝ f (o.atFlight i u) (o.u i)) u := by
    have h : HasDerivAt (o.atFlight i) (o.u i) u := by
      have hd' := (((hasDerivAt_id' u).sub_const (o.t i)).smul_const (o.u i)).const_add (o.y i)
      rw [one_smul] at hd'
      exact hd'
    exact (hd u hu).1.hasFDerivAt.comp_hasDerivAt u h
  have hle := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hf u hu).differentiableAt) (C := C)
    (fun u hu => by rw [(hf u hu).deriv]; exact (hd u hu).2)
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] using hle

theorem incidence_growth (ho : IsOpen Ω) (h : Regular Ω z o)
    (hb : Bounds Ω r C M) (hst : s ≤ t) (hx : ∀ u ∈ Icc s t, sd Ω (flow Ω u z).1 ≤ r) :
    incidence Ω (flow Ω t z) - incidence Ω (flow Ω s z) ≤ C * (t-s) := by
  apply along h (fun u => incidence Ω (flow Ω u z)) C hst
  intro i u v hsu huv hvt hu hv
  rw [flight_incidence ho h (t := u) (i := i) ⟨hu,huv.trans hv⟩,
    flight_incidence ho h (t := v) (i := i) ⟨hu.trans huv,hv⟩]
  apply le_of_abs_le
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [h.speed,mul_one]
  apply on_flight (normal Ω) o i huv
  intro w hw
  rw [← flight_position ho h (t := w) (i := i) ⟨hu.trans hw.1,hw.2.trans hv⟩]
  have hh := (hb.smooth _ (flow_closure ho h w) (hx _ (Icc_subset_Icc hsu hvt hw))).2
  refine ⟨hh.1,((fderiv ℝ (normal Ω) _).le_opNorm _).trans ?_⟩
  rw [h.speed,mul_one]
  exact hh.2

theorem depth_growth (ho : IsOpen Ω) (h : Regular Ω z o)
    (hb : Bounds Ω r C M) (hst : s ≤ t) {b : ℝ}
    (hx : ∀ u ∈ Icc s t, flow Ω u z ∈ thin Ω r b) :
    sd Ω (flow Ω t z).1 - sd Ω (flow Ω s z).1 ≤ b * (t-s) := by
  apply along h (fun u => sd Ω (flow Ω u z).1) b hst
  intro i u v hsu huv hvt hu hv
  rw [flight_position ho h (t := u) (i := i) ⟨hu,huv.trans hv⟩,
    flight_position ho h (t := v) (i := i) ⟨hu.trans huv,hv⟩]
  apply le_of_abs_le
  rw [← Real.norm_eq_abs]
  apply on_flight (sd Ω) o i huv
  intro w hw
  have hw' : w ∈ Icc (o.t i) (o.t (i+1)) := ⟨hu.trans hw.1,hw.2.trans hv⟩
  have hh := hx w (Icc_subset_Icc hsu hvt hw)
  constructor
  · rw [← flight_position ho h hw']
    exact (hb.smooth _ (flow_closure ho h w) hh.1).1
  · have he := hh.2
    rw [flight_incidence ho h hw',Variation.normal_eval,abs_neg] at he
    exact he

end Collar
end Weyl
