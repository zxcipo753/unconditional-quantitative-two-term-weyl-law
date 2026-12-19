module

public import TwoTermWeylLawLean.FirstContact

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {a b : Stamp d}

theorem missed_measurable (ho : IsOpen Ω) : MeasurableSet (missed Ω) := by
  have hm : Measurable (fun z : State d => (z,(0 : ℝ))) := by fun_prop
  have he : missed Ω = (fun z => (z,0)) ⁻¹' (pull Ω univ)ᶜ := by
    ext z
    simp [missed,pull]
  rw [he]
  exact hm (pull_measurable ho MeasurableSet.univ).compl

theorem missed_tangent (hΩ : Domain Ω) (he : entering Ω z.1 z.2.val)
    (hm : z ∈ missed Ω) :
    ∃ t : ℝ, 0 < t ∧ z.1 + t • z.2.val ∈ frontier Ω ∧
      ⟪z.2.val,normal Ω (z.1 + t • z.2.val)⟫ = 0 := by
  obtain ⟨t,ht,hy,hs,ha⟩ := first_contact hΩ (by simp) he
  refine ⟨t,ht,hy,?_⟩
  by_contra hne
  let u : Dir d := ⟨reflect (normal Ω (z.1 + t • z.2.val)) z.2.val,by
    rw [mem_sphere_zero_iff_norm,reflect_norm hΩ hy]
    simp⟩
  apply hm
  refine ⟨((z.1 + t • z.2.val,u),t),ht,hy,?_,lt_of_le_of_ne ha (Ne.symm hne),rfl,?_⟩
  · simp [line]
  · intro s h
    simpa only [line,sub_zero] using hs s h

/-- First singular-contact nullity in the interior. -/
theorem first_null (hΩ : Domain Ω) :
    liouville Ω ((Ω ×ˢ univ) ∩ missed Ω) = 0 := by
  have hm := (hΩ.2.2.1.measurableSet.prod MeasurableSet.univ).inter
    (missed_measurable hΩ.2.2.1)
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  have : IsFiniteMeasure (dx Ω) := isFiniteMeasure_restrict.mpr hΩ.2.2.2.1.measure_lt_top.ne
  rw [liouville,Measure.prod_apply_symm hm]
  refine (lintegral_congr (g := fun _ => 0) ?_).trans (by simp)
  intro v
  apply le_antisymm _ (bot_le)
  refine le_trans (Measure.restrict_le_self (μ := volume) (s := Ω) _) (le_of_eq ?_)
  apply measure_mono_null _ (tangent_lines_null hΩ v.val)
  rintro x ⟨⟨hx,_⟩,hm'⟩
  obtain ⟨t,_,hy,ht⟩ := missed_tangent hΩ (enter_inside hΩ.2.2.1 hx _) hm'
  exact ⟨(x + t • v.val,t),⟨hy,ht⟩,add_sub_cancel_right _ _⟩

theorem Leg.departure (hl : Leg Ω a b) (hΩ : Domain Ω) :
    entering Ω b.1.1 b.1.2.val := by
  apply enter_outgoing hΩ hl.2.1
  rw [hl.2.2.2.2.1,reflect,inner_sub_left,real_inner_smul_left,normal_self hΩ hl.2.1]
  linarith [hl.2.2.2.1]

theorem Leg.next_tangent (hl : Leg Ω a b) (hΩ : Domain Ω) (hm : b.1 ∈ missed Ω) :
    ∃ s : ℝ, b.2 < s ∧ line b s ∈ frontier Ω ∧ ⟪b.1.2.val,normal Ω (line b s)⟫ = 0 := by
  obtain ⟨t,ht,hy,ha⟩ := missed_tangent hΩ (hl.departure hΩ) hm
  refine ⟨t+b.2,by linarith,?_⟩
  simpa only [line,add_sub_cancel_right] using And.intro hy ha

/-- A requires only the single remaining section exception and
transport, in addition to ordinary periodic nullity. -/
theorem theoremA_of_section
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      FluxIdentities Ω (outgoing Ω) ∧ outgoing Ω univ ≠ ⊤ ∧
      outgoing Ω (missed Ω) = 0 ∧ liouville Ω {z | RegularReturn Ω z} = 0) :
    TheoremA := by
  apply theoremA_of_flux
  intro d Ω hΩ
  obtain ⟨hf,hν,hn,hp⟩ := h d Ω hΩ
  exact ⟨hf,hν,first_null hΩ,hn,hp⟩

end Impact
end Weyl
