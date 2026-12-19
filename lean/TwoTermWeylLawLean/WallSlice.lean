module

public import TwoTermWeylLawLean.Occupation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

variable {d : ℕ} {Ω U : Set (V d)} {x y e : V d} {a : ℝ}

theorem exterior_nonempty (hΩ : Domain Ω) : Ωᶜ.Nonempty := by
  obtain ⟨x,hx⟩ := hΩ.2.1
  let i : Fin d := ⟨0,by have := hΩ.1; omega⟩
  have he : ‖axis i‖ = 1 := by simp [axis]
  obtain ⟨t,_,hy,_⟩ := Impact.first_contact hΩ he (Impact.enter_inside hΩ.2.2.1 hx _)
  exact ⟨_,outside_frontier hΩ.2.2.1 hy⟩

theorem sd_cont (Ω : Set (V d)) : Continuous (sd Ω) :=
  (continuous_infDist_pt _).sub (continuous_infDist_pt _)

def transversal (Ω U : Set (V d)) (e : V d) : Prop :=
  ∀ x ∈ U, DifferentiableAt ℝ (sd Ω) x ∧ fderiv ℝ (sd Ω) x e ≤ -(1/2)

theorem wall_ball (hΩ : Domain Ω) (hy : y ∈ frontier Ω) :
    ∃ r : ℝ, 0 < r ∧ transversal Ω (ball y r) (normal Ω y) := by
  have h₁ : ContDiffAt ℝ 1 (sd Ω) y := (hΩ.2.2.2.2 y hy).of_le (by simp)
  have hc : ContinuousAt (fun x => fderiv ℝ (sd Ω) x (normal Ω y)) y :=
    (h₁.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hy' : fderiv ℝ (sd Ω) y (normal Ω y) < -(1/2) := by
    have hn := normal_self hΩ hy
    rw [Variation.normal_eval] at hn
    linarith
  have h : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ (sd Ω) x ∧
      fderiv ℝ (sd Ω) x (normal Ω y) ≤ -(1/2) := by
    filter_upwards [h₁.eventually (by simp),hc.eventually (gt_mem_nhds hy')] with x hd hl
    exact ⟨hd.differentiableAt one_ne_zero,le_of_lt hl⟩
  exact mem_nhds_iff.mp h

theorem wall_slice (ho : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hu : Convex ℝ U)
    (he : transversal Ω U e) (x : V d) (s t : ℝ)
    (hs : x+s • e ∈ U ∩ {z ∈ Ω | sd Ω z ≤ a})
    (ht : x+t • e ∈ U ∩ {z ∈ Ω | sd Ω z ≤ a}) : |t-s| ≤ 2*a := by
  let D := {r : ℝ | x+r • e ∈ U}
  let f := fun r : ℝ => sd Ω (x+r • e)
  have hd : Convex ℝ D := by
    intro u hu' v hv b c hb hc' hbc
    have hh := hu hu' hv hb hc' hbc
    rw [show b • (x+u • e) + c • (x+v • e) = x+(b • u + c • v) • e by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hbc,one_smul,smul_smul,smul_smul,
        ← add_smul,smul_eq_mul,smul_eq_mul]] at hh
    exact hh
  have hf (r : ℝ) (hr : r ∈ D) : HasDerivAt f (fderiv ℝ (sd Ω) (x+r • e) e) r := by
    have h : HasDerivAt (fun s : ℝ => x+s • e) e r := by
      simpa using ((hasDerivAt_id' r).smul_const e).const_add x
    exact (he _ hr).1.hasFDerivAt.comp_hasDerivAt r h
  have hm := hd.image_sub_le_mul_sub_of_deriv_le
    (f := f) (C := -(1/2)) (fun r hr => (hf r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hf r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    (fun r hr => (hf r (interior_subset hr)).deriv.trans_le (he _ (show r ∈ D from interior_subset hr)).2)
  have h₁ : f s ∈ Ioc 0 a := ⟨(sd_positive ho hc).mpr hs.2.1,hs.2.2⟩
  have h₂ : f t ∈ Ioc 0 a := ⟨(sd_positive ho hc).mpr ht.2.1,ht.2.2⟩
  rcases le_total s t with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith [hm s hs.1 t ht.1 hl,h₁.2,h₂.1]
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith [hm t ht.1 s hs.1 hl,h₂.2,h₁.1]

end Collar
end Weyl
