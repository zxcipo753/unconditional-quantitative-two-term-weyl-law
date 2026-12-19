module

public import TwoTermWeylLawLean.WallSlice
public import TwoTermWeylLawLean.Strip

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

open scoped Pointwise

variable {d : ℕ} {Ω U : Set (V d)} {y : V d}

def layer (Ω : Set (V d)) (a : ℝ) : Set (V d) := {x ∈ Ω | sd Ω x ≤ a}

theorem layer_measurable (ho : IsOpen Ω) (a : ℝ) : MeasurableSet (layer Ω a) :=
  ho.measurableSet.inter (isClosed_le (sd_cont Ω) continuous_const).measurableSet

def control (Ω U : Set (V d)) : Prop :=
  ∃ r C : ℝ, ∃ M : ℝ≥0∞, 0 < r ∧ 0 < C ∧ M ≠ ⊤ ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ r → volume (U ∩ layer Ω a) ≤ M * ENNReal.ofReal a) ∧
    ∀ x ∈ U, sd Ω x ≤ r → DifferentiableAt ℝ (sd Ω) x ∧
      DifferentiableAt ℝ (normal Ω) x ∧ ‖fderiv ℝ (normal Ω) x‖ ≤ C

theorem wall_control (hΩ : Domain Ω) (hy : y ∈ frontier Ω) :
    ∃ U ∈ 𝓝[closure Ω] y, control Ω U := by
  obtain ⟨r,hr,he⟩ := wall_ball hΩ hy
  let K := closure Ω + closedBall (0 : V d) 1
  have hk : IsCompact K := hΩ.2.2.2.1.isCompact_closure.add (isCompact_closedBall _ _)
  let C := ‖fderiv ℝ (normal Ω) y‖ + 1
  have hn := Variation.normal_C1 hΩ hy
  have hn' := (hn.continuousAt_fderiv one_ne_zero).norm
  have hb : ∀ᶠ x in 𝓝 y, ‖fderiv ℝ (normal Ω) x‖ < C :=
    hn'.eventually (gt_mem_nhds (lt_add_one _))
  let W := {x | ContDiffAt ℝ 1 (normal Ω) x ∧ ‖fderiv ℝ (normal Ω) x‖ < C}
  have hw : W ∈ 𝓝 y := (hn.eventually (by simp)).and hb
  refine ⟨ball y r ∩ W,mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds _ hr) hw),
    1,C,ENNReal.ofReal 4 * volume K,one_pos,by unfold C; positivity,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.measure_lt_top.ne,?_,?_⟩
  · intro a _ _
    have hs : MeasurableSet (ball y r ∩ layer Ω a) := measurableSet_ball.inter (layer_measurable hΩ.2.2.1 a)
    have hi : ball y r ∩ layer Ω a ⊆ closure Ω := fun _ h => subset_closure h.2.1
    refine (measure_mono (inter_subset_inter inter_subset_left (Subset.refl (layer Ω a)))).trans
      ((strip_volume hs hΩ.2.2.2.1.isCompact_closure hi (normal_norm hΩ hy)
        (wall_slice hΩ.2.2.1 (exterior_nonempty hΩ) (convex_ball _ _) he)).trans ?_)
    rw [show 2*(2*a) = 4*a by ring,ENNReal.ofReal_mul (by norm_num)]
    exact le_of_eq (by unfold K; ac_rfl)
  · exact fun x hx _ => ⟨(he _ hx.1).1,hx.2.1.differentiableAt one_ne_zero,hx.2.2.le⟩

theorem interior_control (hΩ : Domain Ω) (hy : y ∈ Ω) :
    ∃ U ∈ 𝓝[closure Ω] y, control Ω U := by
  have hp := (sd_positive hΩ.2.2.1 (exterior_nonempty hΩ)).mpr hy
  let r := sd Ω y / 2
  have h : ∀ᶠ x in 𝓝 y, r < sd Ω x :=
    (sd_cont Ω).continuousAt.eventually (lt_mem_nhds (half_lt_self hp))
  refine ⟨{x | r < sd Ω x},mem_nhdsWithin_of_mem_nhds h,
    r,1,0,half_pos hp,one_pos,ENNReal.zero_ne_top,?_,?_⟩
  · intro a _ ha
    have he : {x | r < sd Ω x} ∩ layer Ω a = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x h => (not_le.mpr h.1) (h.2.2.trans ha)
    simp [he]
  exact fun x hx hh => (not_le.mpr hx hh).elim

end Collar
end Weyl
