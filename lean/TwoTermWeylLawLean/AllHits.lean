module

public import TwoTermWeylLawLean.Bundles

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)}

/-- For any finite number of transverse reflections, the exceptional
set for the next hit has zero volume. No flux formula is used. -/
theorem later_null (hΩ : Domain Ω) (n : ℕ) :
    liouville Ω (liftTo Ω n (Prod.fst ⁻¹' missed Ω)) = 0 := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  have hm : MeasurableSet (Prod.fst ⁻¹' missed Ω : Set (Stamp d)) :=
    measurable_fst (missed_measurable hΩ.2.2.1)
  apply source_null hΩ.2.2.1 hm
  apply null_image_of_local
  intro x hx
  obtain ⟨U,hu,hs,hU,hj⟩ := terminal_piece hΩ hm hx
  refine ⟨source '' U,?_,Filter.mem_of_superset hu fun y hy => mem_image_of_mem _ hy⟩
  apply le_antisymm _ bot_le
  refine (bundle_volume hΩ hU hs hj).trans (le_of_eq ?_)
  have ht := hU.image_of_continuousOn_injOn (terminal_cont d).continuousOn hj
  rw [ambient,Measure.prod_apply_symm ht]
  refine (lintegral_congr (g := fun _ => 0) ?_).trans (by simp)
  intro v
  apply measure_mono_null _ (tangent_lines_null hΩ v)
  rintro u ⟨p,hp,he⟩
  have hb := hs hp
  obtain ⟨a,_,hl⟩ := hb.1
  obtain ⟨s,_,hy,ha⟩ := hl.next_tangent hΩ hb.2.1
  have ho : line p.1.2 0 = u := congrArg Prod.fst he
  have hv : p.2 • p.1.2.1.2.val = v := congrArg Prod.snd he
  refine ⟨(line p.1.2 s,s/p.2),⟨hy,?_⟩,?_⟩
  · change ⟪v,normal Ω (line p.1.2 s)⟫ = 0
    rw [← hv,real_inner_smul_left,ha,mul_zero]
  · change line p.1.2 s - (s/p.2) • v = u
    rw [← hv,← ho,← free_at p.1.2 hb.2.2.1 s]
    exact add_sub_cancel_right _ _

theorem finite_hits (hΩ : Domain Ω) :
    ∀ᵐ z ∂liouville Ω, z.1 ∈ Ω → AllStages Ω z := by
  have h₀ : ∀ᵐ z ∂liouville Ω, z ∉ ((Ω ×ˢ univ) ∩ missed Ω) :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using first_null hΩ)
  have h₁ : ∀ᵐ z ∂liouville Ω, ∀ n, z ∉ liftTo Ω n (Prod.fst ⁻¹' missed Ω) := by
    rw [ae_all_iff]
    intro n
    exact ae_iff.mpr (by simpa using later_null hΩ n)
  filter_upwards [h₀,h₁] with z h0 h1
  intro hz n
  induction n with
  | zero =>
    have he : ∃ b, Leg Ω (z,0) b := by
      by_contra hh
      exact h0 ⟨⟨hz,mem_univ _⟩,hh⟩
    obtain ⟨b,hb⟩ := he
    exact ⟨b,(z,0),⟨hz,rfl⟩,hb⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    have he : ∃ b, Leg Ω (a.1,0) b := by
      by_contra hh
      exact h1 n ⟨a,hh,ha⟩
    obtain ⟨b,hb⟩ := he
    exact ⟨_,a,ha,hb.translate a.2⟩

end Impact
end Weyl
