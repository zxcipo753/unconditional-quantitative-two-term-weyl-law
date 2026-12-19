module
public import TwoTermWeylLawLean.R9Ivrii.Strata
public import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! ## Upper and lower dimension of a regular level

The straightening map differs from the identity by a correction in a
linear complement of the kernel. This also identifies the dimension of
any set containing a relatively open piece of the level. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Ivrii
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {f : X → Y} {D : X →L[ℝ] Y} {x : X} {S : Set X}

omit [FiniteDimensional ℝ Y] in
theorem kernel_rank (hs : Function.Surjective D) :
    Module.finrank ℝ D.ker = Module.finrank ℝ X - Module.finrank ℝ Y := by
  have he := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at he
  change Module.finrank ℝ D.toLinearMap.ker = _
  omega

omit [FiniteDimensional ℝ X] in
theorem straighten (hf : HasStrictFDerivAt f D x) (hs : Function.Surjective D) :
    ∃ G : X → X, HasStrictFDerivAt G (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) x ∧
      ∀ y, D (G y) = f y - f x := by
  obtain ⟨R, hR⟩ :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  refine ⟨fun y => y + R (f y - f x - D y), ?_, ?_⟩
  · have h0 : HasStrictFDerivAt (fun y => f y - f x - D y) (0 : X →L[ℝ] Y) x := by
      simpa only [sub_self, Pi.sub_def] using! (hf.sub_const (f x)).sub D.hasStrictFDerivAt
    simpa [Pi.add_def, Function.comp_def] using!
      (hasStrictFDerivAt_id (𝕜 := ℝ) x).add (R.hasStrictFDerivAt.comp x h0)
  · intro y
    rw [map_add, hR, add_sub_cancel]

theorem regular_level_upper {c : Y} (he : ∀ x ∈ S, f x = c)
    (h : ∀ x ∈ S, ∃ D : X →L[ℝ] Y, HasStrictFDerivAt f D x ∧ Function.Surjective D) :
    dimH S ≤ ((Module.finrank ℝ X - Module.finrank ℝ Y : ℕ) : ℝ≥0∞) := by
  apply dimension_local
  intro x hx
  obtain ⟨D, hf, hs⟩ := h x hx
  obtain ⟨G, hg, heq⟩ := straighten hf hs
  let H := hg.localInverse G (ContinuousLinearEquiv.refl ℝ X) x
  obtain ⟨K, V, hv, hl⟩ := hg.to_localInverse.exists_lipschitzOnWith
  let W := D.ker
  let U := {y | H (G y) = y} ∩ G ⁻¹' V
  have hu : U ∈ 𝓝 x := inter_mem hg.eventually_left_inverse (hg.continuousAt hv)
  refine ⟨U ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin, ?_⟩
  have ht : U ∩ S ⊆ H '' (V ∩ (W.subtypeL '' (univ : Set W))) := by
    rintro y ⟨⟨hy, hy'⟩, hys⟩
    have hmem : G y ∈ W := by
      change D (G y) = 0
      rw [heq, he y hys, he x hx, sub_self]
    exact ⟨_, ⟨hy', ⟨⟨G y, hmem⟩, mem_univ _, rfl⟩⟩, hy⟩
  refine (dimH_mono ht).trans (((hl.mono inter_subset_left).dimH_image_le).trans
    ((dimH_mono inter_subset_right).trans ((W.subtypeL.lipschitzWith.dimH_image_le _).trans ?_)))
  rw [Real.dimH_univ_eq_finrank, kernel_rank hs]

theorem regular_level_lower (hf : HasStrictFDerivAt f D x) (hs : Function.Surjective D)
    (h : ∀ᶠ y in 𝓝 x, f y = f x → y ∈ S) :
    ((Module.finrank ℝ X - Module.finrank ℝ Y : ℕ) : ℝ≥0∞) ≤ dimH S := by
  obtain ⟨G, hg, heq⟩ := straighten hf hs
  obtain ⟨K, V, hv, hl⟩ := hg.exists_lipschitzOnWith
  let W := D.ker
  have hx : G x ∈ W := by
    change D (G x) = 0
    rw [heq, sub_self]
  let U := W.subtypeL ⁻¹' (G '' (V ∩ S))
  have hu : U ∈ 𝓝 (⟨G x, hx⟩ : W) := by
    have hm : G '' (V ∩ {y | f y = f x → y ∈ S}) ∈ 𝓝 (G x) := by
      rw [← hg.map_nhds_eq_of_equiv]
      exact image_mem_map (inter_mem hv h)
    filter_upwards [W.subtypeL.continuous.continuousAt.preimage_mem_nhds hm] with y hy
    obtain ⟨z, ⟨hz, hzs⟩, he⟩ := hy
    refine ⟨z, ⟨hz, hzs ?_⟩, he⟩
    apply sub_eq_zero.mp
    rw [← heq, he]
    exact y.property
  have hi : Isometry W.subtypeL := fun _ _ => rfl
  have him : W.subtypeL '' U ⊆ G '' (V ∩ S) := image_preimage_subset _ _
  rw [← kernel_rank hs, ← Real.dimH_of_mem_nhds hu, ← hi.dimH_image]
  exact (dimH_mono him).trans (((hl.mono inter_subset_left).dimH_image_le).trans
    (dimH_mono inter_subset_right))

theorem regular_level_bounds {c : Y} (he : ∀ x ∈ S, f x = c)
    (h : ∀ x ∈ S, ∃ D : X →L[ℝ] Y, HasStrictFDerivAt f D x ∧ Function.Surjective D) :
    DimensionBounds (Module.finrank ℝ X - Module.finrank ℝ Y) S := by
  refine ⟨regular_level_upper he h, ?_⟩
  have h' := regular_level_upper (S := S ×ˢ (univ : Set ℝ)) (f := f ∘ Prod.fst) (c := c)
    (fun w hw => he w.1 hw.1) (by
      intro w hw
      obtain ⟨D, hf, hs⟩ := h w.1 hw.1
      refine ⟨_, hf.comp w (ContinuousLinearMap.fst ℝ X ℝ).hasStrictFDerivAt, ?_⟩
      intro y
      obtain ⟨z, hz⟩ := hs y
      exact ⟨(z, 0), hz⟩)
  rw [Module.finrank_prod, Module.finrank_self] at h'
  exact h'.trans (Nat.cast_le.mpr (by omega))

end Ivrii
