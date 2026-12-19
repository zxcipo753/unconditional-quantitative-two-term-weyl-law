module
public import TwoTermWeylLawLean.R9Ivrii.Dimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! ## Dimension estimates for regular zero sets, §18.4 -/

public section
noncomputable section
open Filter Set MeasureTheory TopologicalSpace
open scoped ENNReal Topology ContDiff
namespace Ivrii

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem dimension_local {S : Set X} {r : ℝ≥0∞}
    (h : ∀ x ∈ S, ∃ T ∈ 𝓝[S] x, dimH T ≤ r) : dimH S ≤ r := by
  choose! T hT hdim using h
  obtain ⟨s, hs, hc, hu⟩ := countable_cover_nhdsWithin hT
  refine (dimH_mono hu).trans ?_
  rw [dimH_bUnion hc]
  exact iSup_le fun x => iSup_le fun hx => hdim x (hs hx)

theorem ker_dim (l : X →L[ℝ] ℝ) (hn : l ≠ 0) :
    dimH {y | l y = 0} ≤ ((Module.finrank ℝ X - 1 : ℕ) : ℝ≥0∞) := by
  let W := LinearMap.ker (l : X →ₗ[ℝ] ℝ)
  have hne : (l : X →ₗ[ℝ] ℝ) ≠ 0 := by
    intro hz
    exact hn (ContinuousLinearMap.ext fun x => LinearMap.congr_fun hz x)
  have he : Module.finrank ℝ W = Module.finrank ℝ X - 1 := by
    have hr : Module.finrank ℝ W + 1 = Module.finrank ℝ X :=
      Module.Dual.finrank_ker_add_one_of_ne_zero hne
    omega
  have hs : {y | l y = 0} ⊆ W.subtypeL '' (univ : Set W) :=
    fun y hy => ⟨⟨y, hy⟩, mem_univ _, rfl⟩
  refine (dimH_mono hs).trans ((W.subtypeL.lipschitzWith.dimH_image_le _).trans ?_)
  rw [Real.dimH_univ_eq_finrank, he]

/-- Straighten the zero set by a map with identity derivative at x.
A strict inverse is Lipschitz on a neighborhood of the image. -/
theorem local_zero_dim {f : X → ℝ} {l : X →L[ℝ] ℝ} {x : X}
    (hf : HasStrictFDerivAt f l x) (hn : l ≠ 0) :
    ∃ U ∈ 𝓝 x, dimH (U ∩ {y | f y = 0}) ≤ ((Module.finrank ℝ X - 1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨v, hv⟩ : ∃ v, l v = 1 := surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self ℝ)
    (show (l : X →ₗ[ℝ] ℝ) ≠ 0 from fun hz =>
      hn (ContinuousLinearMap.ext fun y => LinearMap.congr_fun hz y)) 1
  let G : X → X := fun y => y + (f y - l y) • v
  have hg : HasStrictFDerivAt G (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) x := by
    have h0 : HasStrictFDerivAt (fun y => f y - l y) (0 : X →L[ℝ] ℝ) x := by
      simpa only [sub_self, Pi.sub_def] using! hf.sub l.hasStrictFDerivAt
    have h1 := (hasStrictFDerivAt_id (𝕜 := ℝ) x).add (h0.smul_const v)
    simpa [G, Pi.add_def] using! h1
  let H := hg.localInverse G (ContinuousLinearEquiv.refl ℝ X) x
  obtain ⟨K, T, hT, hLip⟩ := hg.to_localInverse.exists_lipschitzOnWith
  let U := {y | H (G y) = y} ∩ G ⁻¹' T
  refine ⟨U, inter_mem hg.eventually_left_inverse (hg.continuousAt hT), ?_⟩
  have hs : U ∩ {y | f y = 0} ⊆ H '' (T ∩ {y | l y = 0}) := by
    rintro y ⟨⟨hy, hyt⟩, hf0⟩
    refine ⟨G y, ⟨hyt, ?_⟩, hy⟩
    change f y = 0 at hf0
    change l (G y) = 0
    simp [G, hf0, hv]
  exact (dimH_mono hs).trans (((hLip.mono inter_subset_left).dimH_image_le).trans
    ((dimH_mono inter_subset_right).trans (ker_dim l hn)))

/-- A vector-valued equation needs just one nonzero derivative direction.
The scalar functional may depend on the point. -/
theorem regular_zero_dim {S : Set X} {f : X → Y}
    (hz : ∀ x ∈ S, f x = 0)
    (hd : ∀ x ∈ S, ∃ D : X →L[ℝ] Y, HasStrictFDerivAt f D x ∧ D ≠ 0) :
    dimH S ≤ ((Module.finrank ℝ X - 1 : ℕ) : ℝ≥0∞) := by
  apply dimension_local
  intro x hx
  obtain ⟨D, hf, hn⟩ := hd x hx
  obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨g, _, hg⟩ := exists_dual_vector ℝ (D v) (norm_ne_zero_iff.mpr hv)
  have hne : g.comp D ≠ 0 := by
    intro he
    have hv0 : g (D v) = 0 := DFunLike.congr_fun he v
    exact norm_ne_zero_iff.mpr hv (hg.symm.trans hv0)
  obtain ⟨U, hu, hdim⟩ := local_zero_dim (g.hasStrictFDerivAt.comp x hf) hne
  refine ⟨_, ?_, hdim⟩
  apply inter_mem (mem_nhdsWithin_of_mem_nhds hu)
  exact mem_of_superset self_mem_nhdsWithin fun y hy => by
    change g (f y) = 0
    rw [hz y hy, map_zero]

end Ivrii
