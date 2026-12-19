module

public import TwoTermWeylLawLean.TubeData

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Collar

variable {d : ℕ} {Ω U V' : Set (V d)}

theorem control.mono (h : control Ω U) (hs : V' ⊆ U) : control Ω V' := by
  obtain ⟨r,C,M,hr,hC,hM,hv,hd⟩ := h
  exact ⟨r,C,M,hr,hC,hM,fun a ha hb =>
    (measure_mono (inter_subset_inter hs (Subset.refl _))).trans (hv a ha hb),
    fun x hx => hd x (hs hx)⟩

theorem control.union (h : control Ω U) (h' : control Ω V') : control Ω (U ∪ V') := by
  obtain ⟨r,C,M,hr,hC,hM,hv,hd⟩ := h
  obtain ⟨r',C',M',hr',hC',hM',hv',hd'⟩ := h'
  refine ⟨min r r',max C C',M+M',lt_min hr hr',hC.trans_le (le_max_left _ _),
    ENNReal.add_ne_top.mpr ⟨hM,hM'⟩,?_,?_⟩
  · intro a ha hb
    rw [union_inter_distrib_right,add_mul]
    exact (measure_union_le _ _).trans
      (add_le_add (hv a ha (le_min_iff.mp hb).1) (hv' a ha (le_min_iff.mp hb).2))
  · intro x hx hs
    rcases hx with hx|hx
    · obtain ⟨h₁,h₂,h₃⟩ := hd x hx (le_min_iff.mp hs).1
      exact ⟨h₁,h₂,h₃.trans (le_max_left _ _)⟩
    · obtain ⟨h₁,h₂,h₃⟩ := hd' x hx (le_min_iff.mp hs).2
      exact ⟨h₁,h₂,h₃.trans (le_max_right _ _)⟩

structure Bounds (Ω : Set (V d)) (r C : ℝ) (M : ℝ≥0∞) : Prop where
  radius : 0 < r
  positive : 0 < C
  finite : M ≠ ⊤
  volume_le : ∀ a : ℝ, 0 ≤ a → a ≤ r → volume (layer Ω a) ≤ M * ENNReal.ofReal a
  smooth : ∀ x ∈ closure Ω, sd Ω x ≤ r → DifferentiableAt ℝ (sd Ω) x ∧
    DifferentiableAt ℝ (normal Ω) x ∧ ‖fderiv ℝ (normal Ω) x‖ ≤ C

theorem uniform (hΩ : Domain Ω) : ∃ r C M, Bounds Ω r C M := by
  have h : control Ω (closure Ω) := by
    refine hΩ.2.2.2.1.isCompact_closure.induction_on (p := control Ω) ?_
      (fun _ _ hs h => h.mono hs) (fun _ _ h g => h.union g) ?_
    · exact ⟨1,1,0,one_pos,one_pos,ENNReal.zero_ne_top,by simp,by simp⟩
    · intro y hy
      by_cases hh : y ∈ Ω
      · exact interior_control hΩ hh
      exact wall_control hΩ ⟨hy,fun hi => hh (interior_subset hi)⟩
  obtain ⟨r,C,M,hr,hC,hM,hv,hd⟩ := h
  refine ⟨r,C,M,hr,hC,hM,?_,hd⟩
  intro a ha hb
  have hs : layer Ω a ⊆ closure Ω := fun _ hx => subset_closure hx.1
  simpa only [inter_eq_right.mpr hs] using hv a ha hb

end Collar
end Weyl
