module
public import TwoTermWeylLawLean.R9Ivrii.IteratedForm
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! ## Recurrence without a global volume normalization

For disjoint timeslices, fix source and target coordinates. Their
transferred volumes sum to at most the volume of the compact target.
Consequently almost every source point eventually misses each target
window. A finite cover then implies nullity in source coordinates. -/

public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Ivrii

variable {d : ℕ} {Ω : Set (E d)} {S : Set (State d)} {n : ℕ → ℕ}

theorem Window.source_sum (A C : Window Ω) (h : Domain ∞ Ω)
    (hm : MeasurableSet S) (hs : S ⊆ live Ω)
    (hd : Pairwise (fun i j => Disjoint ((regularMap Ω)^[n i] '' S)
      ((regularMap Ω)^[n j] '' S))) :
    (∑' i, chartVolume A.p (A.source C (n i) S)) < ⊤ := by
  let T (i : ℕ) := A.transfer C (n i) '' A.source C (n i) S
  have ht (i : ℕ) : MeasurableSet (T i) ∧
      chartVolume C.p (T i) = chartVolume A.p (A.source C (n i) S) :=
    A.transfer_volume C h (n i) hm hs
  have hsub : (⋃ i, T i) ⊆ C.K := by
    intro x hx
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact (A.transfer_spec C hs hy).1
  have hd' : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨y,hy,hey⟩ ⟨z,hz,hez⟩
    have hi : C.p x ∈ (regularMap Ω)^[n i] '' S :=
      ⟨_,hy.2.1,(A.transfer_spec C hs hy).2.symm.trans (congrArg C.p hey)⟩
    exact disjoint_left.mp (hd hij) hi
      ⟨_,hz.2.1,(A.transfer_spec C hs hz).2.symm.trans (congrArg C.p hez)⟩
  have hl := (measure_mono hsub).trans_lt (chartVolume_finite C.patch C.compact C.sub)
  rw [measure_iUnion hd' (fun i => (ht i).1)] at hl
  rwa [tsum_congr (fun i => (ht i).2.symm)]

theorem Window.wandering_null (A : Window Ω) (h : Domain ∞ Ω)
    (hm : MeasurableSet S) (hs : S ⊆ live Ω)
    (hd : Pairwise (fun i j => Disjoint ((regularMap Ω)^[n i] '' S)
      ((regularMap Ω)^[n j] '' S))) : chartVolume A.p (A.coords S) = 0 := by
  obtain ⟨s,hcover⟩ := h.windows
  have he : ∀ᵐ x ∂chartVolume A.p, ∀ C ∈ s, ∀ᶠ i in atTop, x ∉ A.source C (n i) S := by
    apply (eventually_all_finset s).mpr
    intro C _
    exact ae_eventually_notMem (A.source_sum C h hm hs hd).ne
  have hn : ∀ᵐ x ∂chartVolume A.p, x ∉ A.coords S := by
    filter_upwards [he] with x hx
    intro hy
    obtain ⟨i,hi⟩ := ((eventually_all_finset s).mpr hx).exists
    have hz := (hs hy.2 (n i)).1
    obtain ⟨C,hC,hv⟩ := hcover _ ⟨hz.1,hz.2.1⟩
    exact hi C hC ⟨hy.1,hy.2,hv⟩
  simp only [ae_iff,not_not] at hn
  exact hn

theorem Window.surface_image_null (A : Window Ω) (h : Domain ∞ Ω)
    (hm : MeasurableSet S) (hs : S ⊆ live Ω) (hn : chartVolume A.p (A.coords S) = 0) :
    μH[((2*d-2 : ℕ) : ℝ)] (A.p '' A.coords S) = 0 := by
  let D := A.coords S
  let ρ := fun x => ENNReal.ofReal (density A.p x)
  let μ : Measure (E (2*d-2)) := volume
  have hD : MeasurableSet D := A.measurable_coords hm
  have hc : ContinuousOn ρ D :=
    ENNReal.continuous_ofReal.comp_continuousOn ((density_continuous A.patch).mono
      (show D ⊆ A.U from inter_subset_left))
  have ha : μ.restrict D ≪ (μ.restrict D).withDensity ρ :=
    withDensity_absolutelyContinuous' (hc.aemeasurable hD) (by
      filter_upwards [ae_restrict_mem hD] with x hx
      exact (ENNReal.ofReal_pos.mpr (density_pos h rfl A.patch A.into hx.1
        (live_step (hs hx.2)).1)).ne')
  have h0 : (μ.restrict D).withDensity ρ univ = 0 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rwa [chartVolume,withDensity_apply _ hD] at hn
  have h1 := ha h0
  rw [Measure.restrict_apply_univ] at h1
  have habs : μH[Module.finrank ℝ (E (2*d-2))] ≪ μ :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  apply smooth_image_null (Nat.cast_nonneg _)
  · simpa only [finrank_euclideanSpace_fin] using habs h1
  · intro x hx
    exact (A.patch.2.1.contDiffAt (A.patch.1.mem_nhds hx.1)).of_le (by simp)

theorem Domain.wandering_surface_null (h : Domain ∞ Ω) (hm : MeasurableSet S)
    (hs : S ⊆ live Ω) (hd : Pairwise (fun i j => Disjoint ((regularMap Ω)^[n i] '' S)
      ((regularMap Ω)^[n j] '' S))) : μH[((2*d-2 : ℕ) : ℝ)] S = 0 := by
  obtain ⟨s,hcover⟩ := h.windows
  have he : S ⊆ ⋃ A : s, A.val.p '' A.val.coords S := by
    intro z hz
    have hz' := (live_step (hs hz)).1
    have hb : z ∈ boundaryUnit Ω := ⟨hz'.1,hz'.2.1⟩
    obtain ⟨A,hA,ha⟩ := hcover _ hb
    obtain ⟨hk,hk'⟩ := A.encode z hb ha
    refine mem_iUnion.mpr ⟨⟨A,hA⟩,A.a z,⟨A.sub hk,?_⟩,hk'⟩
    exact show A.p (A.a z) ∈ S by rwa [hk']
  apply measure_mono_null he
  exact measure_iUnion_null fun A => A.val.surface_image_null h hm hs
    (A.val.wandering_null h hm hs hd)

end Ivrii
