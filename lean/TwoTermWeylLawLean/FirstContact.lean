module

public import TwoTermWeylLawLean.Tangency
public import TwoTermWeylLawLean.Staged

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {x y v : V d} {z : State d}

def entering (Ω : Set (V d)) (x v : V d) : Prop :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Ω

theorem enter_inside (ho : IsOpen Ω) (hx : x ∈ Ω) (v : V d) : entering Ω x v := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  exact hc.continuousWithinAt.preimage_mem_nhdsWithin (ho.mem_nhds (by simpa))

theorem slope_wall (hΩ : Domain Ω) (hy : y ∈ frontier Ω) (v : V d) :
    Tendsto (fun t : ℝ => t⁻¹ * sd Ω (y + t • v)) (𝓝[>] 0) (𝓝 (-⟪v,normal Ω y⟫)) := by
  have hd : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y)
  have hw : HasDerivAt (fun t : ℝ => sd Ω (y + t • v)) (-⟪v,normal Ω y⟫) 0 := by
    have h := (hΩ.2.2.2.2 y hy).differentiableAt (by simp)
    have he := (show DifferentiableAt ℝ (sd Ω) (y + (0 : ℝ) • v) by simpa).hasFDerivAt
    rw [real_inner_comm,Variation.normal_eval,neg_neg]
    simpa only [Function.comp_def,zero_smul,add_zero] using he.comp_hasDerivAt 0 hd
  simpa only [zero_add,zero_smul,add_zero,sd_boundary hy,sub_zero,smul_eq_mul] using
    hw.tendsto_slope_zero_right

theorem enter_outgoing (hΩ : Domain Ω) (hy : y ∈ frontier Ω)
    (hv : ⟪v,normal Ω y⟫ < 0) : entering Ω y v := by
  have he := (slope_wall hΩ hy v).eventually_const_lt (neg_pos.mpr hv)
  filter_upwards [he,self_mem_nhdsWithin] with t h ht
  apply (sd_positive hΩ.2.2.1 ⟨y,outside_frontier hΩ.2.2.1 hy⟩).mp
  exact pos_of_mul_pos_right h (inv_nonneg.mpr (le_of_lt ht))

theorem enter_sign (hΩ : Domain Ω) (hy : y ∈ frontier Ω) (he : entering Ω y v) :
    ⟪v,normal Ω y⟫ ≤ 0 := by
  apply neg_nonneg.mp
  apply ge_of_tendsto (slope_wall hΩ hy v)
  filter_upwards [he,self_mem_nhdsWithin] with t h ht
  rw [sd_inside h]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) infDist_nonneg

/-- The first exit includes an isolated touch. Boundedness gives
nonemptiness of the closed exit set away from the departure time. -/
theorem first_contact (hΩ : Domain Ω) (hv : ‖v‖ = 1) (he : entering Ω x v) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ frontier Ω ∧
      (∀ s ∈ Ioo 0 t, x + s • v ∈ Ω) ∧ 0 ≤ ⟪v,normal Ω (x + t • v)⟫ := by
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < a at ha
  let f := fun t : ℝ => x + t • v
  have hc : Continuous f := by unfold f; fun_prop
  let S := Ici a ∩ f ⁻¹' Ωᶜ
  have hs : IsClosed S := isClosed_Ici.inter (hΩ.2.2.1.isClosed_compl.preimage hc)
  have hb : BddBelow S := ⟨a,fun _ h => h.1⟩
  have hn : S.Nonempty := by
    obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hΩ.2.2.2.1
    obtain ⟨r,hr⟩ := exists_gt (max a (C + ‖x‖))
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
    refine ⟨r,h₁.le,?_⟩
    intro h
    have hle := (norm_sub_le (f r) x).trans (add_le_add_left (hC (f r) h) ‖x‖)
    rw [show f r - x = r • v from add_sub_cancel_left _ _,norm_smul,hv,mul_one,
      Real.norm_eq_abs,abs_of_pos (ha.trans h₁)] at hle
    exact h₂.not_ge hle
  let t := sInf S
  have ht : t ∈ S := hs.csInf_mem hn hb
  have hp : 0 < t := ha.trans_le ht.1
  have hseg : ∀ s ∈ Ioo 0 t, f s ∈ Ω := by
    intro s h
    rcases lt_or_ge s a with hl|hl
    · exact hh ⟨h.1,hl⟩
    · by_contra hne
      exact h.2.not_ge (csInf_le hb ⟨hl,hne⟩)
  have hy : f t ∈ frontier Ω := by
    refine ⟨?_,fun h => ht.2 (interior_subset h)⟩
    have hcl : closure (Ioo 0 t) ⊆ f ⁻¹' closure Ω :=
      closure_minimal (fun s h => subset_closure (hseg s h)) (isClosed_closure.preimage hc)
    exact hcl (by rw [closure_Ioo hp.ne]; exact right_mem_Icc.mpr hp.le)
  have hr : entering Ω (f t) (-v) := by
    filter_upwards [Ioo_mem_nhdsGT hp] with s h
    have heq : f t + s • -v = f (t-s) := by unfold f; module
    rw [heq]
    exact hseg _ ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩
  refine ⟨t,hp,hy,hseg,?_⟩
  simpa only [inner_neg_left,neg_nonpos] using enter_sign hΩ hy hr

end Impact
end Weyl
