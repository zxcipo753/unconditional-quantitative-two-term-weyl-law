module
public import TwoTermWeylLawLean.R9Ivrii.Strata

/-! ## From finite-order detection to both periodic null sets

A point of order k may have its own C^k chart. Faà di Bruno allows us
to work on a whole patch with one chart even though the original witness
was not chosen uniformly. We count the orders and periods separately.
-/

public section
noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal Topology ContDiff
namespace Ivrii

theorem jet_of_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : X} {k : ℕ}
    {f : X → X} {g : X → Y} (hk : 0 < k) (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g (f x)) (hn : iteratedFDeriv ℝ k (g ∘ f) x ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ i ≤ k ∧ iteratedFDeriv ℝ i g (f x) ≠ 0 := by
  by_contra! he
  apply hn
  rw [iteratedFDeriv_comp hg hf le_rfl, FormalMultilinearSeries.taylorComp]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hz : ftaylorSeries ℝ g (f x) c.length = 0 :=
    he c.length (c.length_pos hk) c.length_le
  ext v
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply, hz]
  rfl

variable {d q k : ℕ} {Ω : Set (E d)} {U W : Set (E (2*d-2))}
    {p w : E (2*d-2) → State d} {x y : E (2*d-2)}

theorem Chart.transition {r : ℕ∞ω} (hp : Chart r Ω U p) (hw : Chart r Ω W w)
    (hx : x ∈ U) (hy : y ∈ W) (he : p x = w y) :
    ∃ b : E (2*d-2) → E (2*d-2), b y = x ∧ ContDiffAt ℝ r b y ∧
      p ∘ b =ᶠ[𝓝 y] w := by
  obtain ⟨a, ha, hda⟩ := hp.1.2.2
  have hws := hw.1.2.1.contDiffAt (hw.1.1.mem_nhds hy)
  obtain ⟨V, hV, hpV⟩ := hp.2
  obtain ⟨D, hD, hd⟩ := hda x hx
  refine ⟨a ∘ w, by rw [Function.comp_apply, ← he, ha hx], ?_, ?_⟩
  · exact (hd.contDiffAt (he ▸ hD : D ∈ 𝓝 (w y))).comp y hws
  · have hwy : w y ∈ V := by
      rw [← he]
      exact (show p x ∈ sectionSpace Ω ∩ V from hpV ▸ mem_image_of_mem p hx).2
    obtain ⟨T, _, hwT⟩ := hw.2
    filter_upwards [hw.1.1.mem_nhds hy, hws.continuousAt (hV.mem_nhds hwy)] with t ht htV
    have hsec : w t ∈ sectionSpace Ω ∩ T := hwT ▸ mem_image_of_mem w ht
    have hm : w t ∈ p '' U := hpV.symm ▸ (show w t ∈ sectionSpace Ω ∩ V from ⟨hsec.1, htV⟩)
    obtain ⟨s, hs, hst⟩ := hm
    simp only [Function.comp_apply, ← hst, ha hs]

theorem Detected.in_chart (hp : Chart k Ω U p) (hx : x ∈ U)
    (h : Detected Ω q (p x) k) :
    ∃ i : ℕ, ContDiffAt ℝ i (displacement Ω q ∘ p) x ∧
      iteratedFDeriv ℝ i (displacement Ω q ∘ p) x ≠ 0 := by
  obtain ⟨hk, W, w, y, hw, hy, he, _, hs, hn⟩ := h
  obtain ⟨b, hb, hb', hbq⟩ := hp.transition hw hx hy he.symm
  obtain ⟨a, ha, ha', hap⟩ := hw.transition hp hy hx he
  have hd : ContDiffAt ℝ k (displacement Ω q ∘ p) x := by
    rw [← ha] at hs
    exact (hs.comp x ha').congr_of_eventuallyEq (hap.symm.fun_comp (displacement Ω q))
  have hn' : iteratedFDeriv ℝ k ((displacement Ω q ∘ p) ∘ b) y ≠ 0 := by
    rw [Function.comp_assoc, ((hbq.fun_comp (displacement Ω q)).iteratedFDeriv ℝ k).eq_of_nhds]
    exact hn
  obtain ⟨i, _, hi, hi'⟩ := jet_of_comp hk hb' (by rw [hb]; exact hd) hn'
  rw [hb] at hi'
  exact ⟨i, hd.of_le (Nat.cast_le.mpr hi), hi'⟩

theorem detected_bounds (q k : ℕ) (Ω : Set (E d)) :
    DimensionBounds (2*d-3) {z | z ∈ fixed Ω q ∧ Detected Ω q z k} := by
  let S := {z | z ∈ fixed Ω q ∧ Detected Ω q z k}
  apply DimensionBounds.of_local
  rintro z ⟨_, hk, U, p, x, hp, hx, rfl, _⟩
  obtain ⟨V, hv, hV⟩ := hp.2
  have hvx : p x ∈ sectionSpace Ω ∩ V := hV ▸ mem_image_of_mem p hx
  let T := U ∩ p ⁻¹' S
  have hb : DimensionBounds (Module.finrank ℝ (E (2*d-2)) - 1) T := by
    apply finite_order_bounds (f := displacement Ω q ∘ p)
    · intro y hy
      change (B Ω)^[q] (p y) - p y = 0
      exact sub_eq_zero.mpr (show p y ∈ S from hy.2).1.2
    · intro y hy
      exact Detected.in_chart hp hy.1 (show p y ∈ S from hy.2).2
  rw [finrank_euclideanSpace_fin, Nat.sub_sub] at hb
  refine ⟨p '' T, ?_, hb.image ?_⟩
  · apply mem_of_superset (inter_mem_nhdsWithin _ (hv.mem_nhds hvx.2))
    rintro w ⟨hw, hwV⟩
    have hw' : w ∈ S := hw
    have hm : w ∈ p '' U := by rw [hV]; exact ⟨hw'.1.1.1, hwV⟩
    obtain ⟨y, hy, rfl⟩ := hm
    exact ⟨y, ⟨hy, hw'⟩, rfl⟩
  · exact (hp.1.2.1.differentiableOn (by exact_mod_cast hk.ne')).mono inter_subset_left

theorem fixed_bounds (Ω : Set (E d)) (q : ℕ)
    (h : ∀ z ∈ fixed Ω q, ∃ k, Detected Ω q z k) :
    DimensionBounds (2*d-3) (fixed Ω q) := by
  apply (DimensionBounds.iUnion (fun k => detected_bounds q k Ω)).mono
  intro z hz
  obtain ⟨k, hk⟩ := h z hz
  exact mem_iUnion.mpr ⟨k, hz, hk⟩

theorem DimensionBounds.flow {S : Set (State d)} {r : ℕ} (h : DimensionBounds r S) :
    dimH (suspend Ω S) ≤ ((r+1 : ℕ) : ℝ≥0∞) := by
  have hs : suspend Ω S ⊆ along '' (S ×ˢ (univ : Set ℝ)) := by
    rintro w ⟨z, hz, t, _, rfl⟩
    exact ⟨(z,t), ⟨hz, mem_univ _⟩, rfl⟩
  exact (dimH_mono hs).trans
    ((along_smooth.differentiable (by simp)).differentiableOn.dimH_image_le.trans h.2)

theorem FiniteOrder.dimensions (hd : 2 ≤ d) (h : FiniteOrder Ω) :
    dimH (periodic Ω) ≤ ((2*d-3 : ℕ) : ℝ≥0∞) ∧
    dimH (periodicFlow Ω) ≤ ((2*d-2 : ℕ) : ℝ≥0∞) := by
  have hb : DimensionBounds (2*d-3) (periodic Ω) :=
    DimensionBounds.iUnion fun q => fixed_bounds Ω (q+1) (h _ (Nat.succ_pos _))
  exact ⟨hb.1, by simpa only [periodicFlow, show 2*d-3+1 = 2*d-2 by omega] using hb.flow (Ω := Ω)⟩

theorem FiniteOrder.nullity (hd : 2 ≤ d) (h : FiniteOrder Ω) : IvriiNull Ω :=
  ⟨section_null_of_dim hd (h.dimensions hd).1, flow_null_of_dim hd (h.dimensions hd).2⟩

end Ivrii
