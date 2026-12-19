module

public import TwoTermWeylLawLean.Band

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {T : ℝ} {U : Set (Cylinder d)}

def finiteMass (Ω : Set (V d)) (T : ℝ) (U : Set (Cylinder d)) : Prop :=
  (∑' n : ℕ, ambient d (source '' band Ω n (U ∩ window Ω T))) ≠ ⊤

theorem patch_mass (hΩ : Domain Ω) (T : ℝ) (hU : Patch U) : finiteMass Ω T U := by
  have : PolishSpace (Dir d) := isClosed_sphere.polishSpace
  obtain ⟨hm,e,l,C,hu,hb⟩ := hU
  let K := window Ω T
  let B := U ∩ K
  have hs : B ⊆ chartSet e l := inter_subset_left.trans hu
  have hK : IsCompact K := window_compact hΩ T
  have hB : MeasurableSet B := hm.inter hK.measurableSet
  have ha (n : ℕ) : MeasurableSet (code e '' band Ω n B) :=
    (band_measurable hΩ.2.2.1 n hB).image_of_continuousOn_injOn
      (code_cont e).continuousOn (code_injective hΩ.2.2.1 hs n)
  have hsub : (⋃ n : ℕ, code e '' band Ω n B) ⊆ encode e '' K := by
    intro x hx
    obtain ⟨n,p,hp,rfl⟩ := mem_iUnion.mp hx
    exact ⟨stampOf p,hp.2.2,rfl⟩
  have hfin : ambient d (encode e '' K) ≠ ⊤ := by
    unfold ambient
    exact (hK.image (encode_cont e)).measure_lt_top.ne
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hfin)
  refine (tsum_le_tsum fun n => band_volume hΩ hB hs (C := C) (fun c h => hb c h.1) n).trans ?_
  rw [ENNReal.tsum_mul_left,← measure_iUnion (code_disjoint hΩ.2.2.1 hs) ha]
  exact mul_le_mul_right (measure_mono hsub) _

theorem window_mass (hΩ : Domain Ω) (T : ℝ) :
    (∑' n : ℕ, ambient d (source '' band Ω n (window Ω T))) ≠ ⊤ := by
  suffices hf : finiteMass Ω T (window Ω T) by simpa [finiteMass] using hf
  refine (window_compact hΩ T).induction_on (p := finiteMass Ω T) ?_ ?_ ?_ ?_
  · simp [finiteMass,band]
  · intro U V hUV hV
    apply ne_top_of_le_ne_top hV
    apply tsum_le_tsum
    intro n
    exact measure_mono (image_mono (inter_subset_inter (Subset.refl _)
      (preimage_mono (inter_subset_inter hUV (Subset.refl _)))))
  · intro U V hU hV
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hU,hV⟩)
    rw [← tsum_add]
    apply tsum_le_tsum
    intro n
    have he : band Ω n ((U ∪ V) ∩ window Ω T) =
        band Ω n (U ∩ window Ω T) ∪ band Ω n (V ∩ window Ω T) := by
      rw [union_inter_distrib_right,band,preimage_union,inter_union_distrib_left]
      rfl
    dsimp only
    rw [he,image_union]
    exact measure_union_le _ _
  · intro c hc
    obtain ⟨U,hU,hp⟩ := local_patch hΩ hc
    exact ⟨U,hU,patch_mass hΩ T hp⟩

end Impact
end Weyl
