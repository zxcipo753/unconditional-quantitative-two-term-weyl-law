module
public import TwoTermWeylLawLean.R9Ivrii.LevelSet

/-! ## Finite-order zeros in Euclidean coordinates, §18.4
We keep track of a free time coordinate separately, without requiring
a general equality for Hausdorff dimensions of products. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal Topology ContDiff
namespace Ivrii

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ} {S T : Set X}

/-- Bounds on a set and on its cylinder over the time axis. -/
def DimensionBounds (r : ℕ) (S : Set X) : Prop :=
  dimH S ≤ (r : ℝ≥0∞) ∧ dimH (S ×ˢ (univ : Set ℝ)) ≤ ((r+1 : ℕ) : ℝ≥0∞)

omit [NormedSpace ℝ X] in
theorem DimensionBounds.mono (h : DimensionBounds r S) (hT : T ⊆ S) :
    DimensionBounds r T :=
  ⟨(dimH_mono hT).trans h.1, (dimH_mono (prod_mono_left hT)).trans h.2⟩

omit [NormedSpace ℝ X] in
theorem DimensionBounds.iUnion {ι : Type} [Countable ι] {s : ι → Set X}
    (h : ∀ i, DimensionBounds r (s i)) : DimensionBounds r (⋃ i, s i) := by
  constructor
  · rw [dimH_iUnion]
    exact iSup_le fun i => (h i).1
  · have hs : (⋃ i, s i) ×ˢ (univ : Set ℝ) ⊆ ⋃ i, s i ×ˢ (univ : Set ℝ) := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, hi, ht⟩
    refine (dimH_mono hs).trans ?_
    rw [dimH_iUnion]
    exact iSup_le fun i => (h i).2

theorem DimensionBounds.image (h : DimensionBounds r S) {p : X → Y}
    (hp : DifferentiableOn ℝ p S) : DimensionBounds r (p '' S) := by
  refine ⟨hp.dimH_image_le.trans h.1, ?_⟩
  let F : X × ℝ → Y × ℝ := fun w => (p w.1, w.2)
  have hf : DifferentiableOn ℝ F (S ×ˢ (univ : Set ℝ)) :=
    (hp.comp differentiable_fst.differentiableOn (fun x (hw : x ∈ S ×ˢ (univ : Set ℝ)) => hw.1)).prodMk
      differentiable_snd.differentiableOn
  have hs : (p '' S) ×ˢ (univ : Set ℝ) ⊆ F '' (S ×ˢ (univ : Set ℝ)) := by
    rintro ⟨_, t⟩ ⟨⟨x, hx, rfl⟩, ht⟩
    exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
  exact (dimH_mono hs).trans (hf.dimH_image_le.trans h.2)

variable [FiniteDimensional ℝ X]

theorem DimensionBounds.of_local
    (h : ∀ x ∈ S, ∃ T ∈ 𝓝[S] x, DimensionBounds r T) : DimensionBounds r S := by
  constructor
  · apply dimension_local
    intro x hx
    obtain ⟨T, hT, hd⟩ := h x hx
    exact ⟨T, hT, hd.1⟩
  · apply dimension_local
    intro w hw
    obtain ⟨T, hT, hd⟩ := h w.1 hw.1
    have ht : Tendsto Prod.fst (𝓝[S ×ˢ (univ : Set ℝ)] w) (𝓝[S] w.1) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hy => hy.1)
    exact ⟨T ×ˢ (univ : Set ℝ), mem_of_superset (ht hT) (fun _ hy => ⟨hy, mem_univ _⟩), hd.2⟩

theorem regular_zero_bounds {f : X → Y} (hz : ∀ x ∈ S, f x = 0)
    (hd : ∀ x ∈ S, ∃ D : X →L[ℝ] Y, HasStrictFDerivAt f D x ∧ D ≠ 0) :
    DimensionBounds (Module.finrank ℝ X - 1) S := by
  refine ⟨regular_zero_dim hz hd, ?_⟩
  have h := regular_zero_dim (S := S ×ˢ (univ : Set ℝ)) (f := f ∘ Prod.fst)
    (fun w hw => hz w.1 hw.1) (by
      intro w hw
      obtain ⟨D, hf, hn⟩ := hd w.1 hw.1
      refine ⟨_, hf.comp w (ContinuousLinearMap.fst ℝ X ℝ).hasStrictFDerivAt, ?_⟩
      intro he
      exact hn (ContinuousLinearMap.ext fun x => DFunLike.congr_fun he (x, (0 : ℝ))))
  rw [Module.finrank_prod, Module.finrank_self] at h
  exact h.trans (Nat.cast_le.mpr (by omega))

/-- One stratum of the zero locus, before applying the dimension theorem. -/
def derivativeStratum (f : X → Y) (i : ℕ) : Set X :=
  {x | iteratedFDeriv ℝ i f x = 0 ∧ ContDiffAt ℝ (↑(i+1)) f x ∧
    iteratedFDeriv ℝ (i+1) f x ≠ 0}

theorem stratum_bounds (f : X → Y) (i : ℕ) :
    DimensionBounds (Module.finrank ℝ X - 1) (derivativeStratum f i) := by
  refine regular_zero_bounds (f := iteratedFDeriv ℝ i f) (fun _ hx => hx.1) ?_
  rintro x ⟨_, hd, hn⟩
  have hc : ContDiffAt ℝ 1 (iteratedFDeriv ℝ i f) x :=
    hd.iteratedFDeriv_right (by rw [Nat.cast_add, Nat.cast_one, add_comm])
  refine ⟨_, hc.hasStrictFDerivAt_fderiv one_ne_zero, ?_⟩
  intro hz
  apply hn
  ext m
  rw [iteratedFDeriv_succ_apply_left, hz]
  rfl

omit [FiniteDimensional ℝ X] in
theorem mem_strata {f : X → Y} {x : X} {k : ℕ} (hz : f x = 0)
    (hd : ContDiffAt ℝ k f x) (hn : iteratedFDeriv ℝ k f x ≠ 0) :
    x ∈ ⋃ i, derivativeStratum f i := by
  induction k with
  | zero =>
    apply (hn ?_).elim
    ext m
    rw [iteratedFDeriv_zero_apply, hz]
    rfl
  | succ i ih =>
    by_cases he : iteratedFDeriv ℝ i f x = 0
    · exact mem_iUnion.mpr ⟨i, he, hd, hn⟩
    · exact ih (hd.of_le (Nat.cast_le.mpr (Nat.le_succ _))) he

theorem finite_order_bounds {f : X → Y} (hz : ∀ x ∈ S, f x = 0)
    (hd : ∀ x ∈ S, ∃ k : ℕ, ContDiffAt ℝ k f x ∧ iteratedFDeriv ℝ k f x ≠ 0) :
    DimensionBounds (Module.finrank ℝ X - 1) S := by
  apply (DimensionBounds.iUnion (stratum_bounds f)).mono
  intro x hx
  obtain ⟨k, hc, hn⟩ := hd x hx
  exact mem_strata (hz x hx) hc hn

end Ivrii
