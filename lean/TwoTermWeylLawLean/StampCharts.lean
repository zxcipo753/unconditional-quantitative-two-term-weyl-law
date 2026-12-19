module

public import TwoTermWeylLawLean.Bundles

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

/-! Bound the volume of terminal data without normalizing the boundary
measure. Encode a speed r in [0,1] with radius 1+r to keep these
coordinates regular even at zero. -/

abbrev Cylinder (d : ℕ) := Stamp d × ℝ

variable {d : ℕ} {Ω : Set (V d)} {T : ℝ}

def window (Ω : Set (V d)) (T : ℝ) : Set (Cylinder d) :=
  ((frontier Ω ×ˢ univ) ×ˢ Icc 0 T) ×ˢ Icc 0 1

theorem window_compact (hΩ : Domain Ω) (T : ℝ) : IsCompact (window Ω T) := by
  have : CompactSpace (Dir d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hw : IsCompact (frontier Ω) :=
    hΩ.2.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  exact ((hw.prod isCompact_univ).prod isCompact_Icc).prod isCompact_Icc

def encode (e : V d) (c : Cylinder d) : Phase d :=
  (c.1.1.1 - c.1.2 • e, (1 + c.2) • c.1.1.2.val)

def unitDir (v : V d) := ‖v‖⁻¹ • v

def decode (e : V d) (l : V d → ℝ) (p : Phase d) : Phase d :=
  (p.1 + l p.1 • e - l p.1 • unitDir p.2,(‖p.2‖ - 1) • unitDir p.2)

theorem encode_cont (e : V d) : Continuous (encode e) := by unfold encode; fun_prop

theorem encoded_norm (e : V d) {c : Cylinder d} (hr : 0 ≤ c.2) :
    ‖(encode e c).2‖ = 1 + c.2 := by
  simp [encode,norm_smul,abs_of_pos (by linarith : 0 < 1 + c.2)]

theorem encoded_dir (e : V d) {c : Cylinder d} (hr : 0 ≤ c.2) :
    unitDir (encode e c).2 = c.1.1.2.val := by
  rw [unitDir,encoded_norm e hr]
  change (1+c.2)⁻¹ • (1+c.2) • c.1.1.2.val = _
  exact inv_smul_smul₀ (by linarith : (1+c.2) ≠ 0) _

def chartSet (e : V d) (l : V d → ℝ) : Set (Cylinder d) :=
  {c | 0 ≤ c.2 ∧ l (encode e c).1 = c.1.2}

theorem encode_inj (e : V d) (l : V d → ℝ) : InjOn (encode e) (chartSet e l) := by
  intro c hc b hb he
  have hr : c.2 = b.2 := by
    apply add_left_cancel (a := (1 : ℝ))
    rw [← encoded_norm e hc.1,he,encoded_norm e hb.1]
  have ht : c.1.2 = b.1.2 := by rw [← hc.2,he,hb.2]
  have hv : c.1.1.2 = b.1.1.2 := Subtype.ext (by
    rw [← encoded_dir e hc.1,he,encoded_dir e hb.1])
  have hy : c.1.1.1 = b.1.1.1 := by
    have h : c.1.1.1 - c.1.2 • e = b.1.1.1 - b.1.2 • e := congrArg Prod.fst he
    rw [ht] at h
    exact sub_left_inj.mp h
  exact Prod.ext (Prod.ext (Prod.ext hy hv) ht) hr

theorem decode_free {e : V d} {l : V d → ℝ} {c : Cylinder d} (hc : c ∈ chartSet e l) :
    decode e l (encode e c) = free c.1 c.2 := by
  rw [decode,hc.2,encoded_norm e hc.1,encoded_dir e hc.1]
  simp [encode,free,line,sub_eq_add_neg]

theorem decode_smooth {e : V d} {l : V d → ℝ} {p : Phase d}
    (hl : ContDiffAt ℝ 1 l p.1) (hn : p.2 ≠ 0) : ContDiffAt ℝ 1 (decode e l) p := by
  have h₁ : ContDiffAt ℝ 1 (fun z : Phase d => ‖z.2‖) p := contDiffAt_snd.norm ℝ hn
  have h₂ : ContDiffAt ℝ 1 (fun z : Phase d => unitDir z.2) p :=
    (h₁.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_snd
  have h₃ := hl.comp p (contDiffAt_fst (𝕜 := ℝ))
  exact ((contDiffAt_fst.add (h₃.smul contDiffAt_const)).sub (h₃.smul h₂)).prodMk
    ((h₁.sub contDiffAt_const).smul h₂)

def Patch (U : Set (Cylinder d)) : Prop :=
  MeasurableSet U ∧ ∃ (e : V d) (l : V d → ℝ) (C : ℝ),
    U ⊆ chartSet e l ∧ ∀ c ∈ U,
      DifferentiableAt ℝ (decode e l) (encode e c) ∧
      |(fderiv ℝ (decode e l) (encode e c)).det| ≤ C

theorem local_patch (hΩ : Domain Ω) {c : Cylinder d} (hc : c ∈ window Ω T) :
    ∃ U ∈ 𝓝[window Ω T] c, Patch U := by
  let K := window Ω T
  obtain ⟨e,l,h₁,h₂⟩ := Variation.wall_chart hΩ hc.1.1.1 c.1.2
  have hl : ContDiffAt ℝ 1 l (encode e c).1 := h₂.self_of_nhds.1
  have hn : (encode e c).2 ≠ 0 := norm_ne_zero_iff.mp (by
    rw [encoded_norm e hc.2.1]
    linarith [hc.2.1])
  have hd := decode_smooth (e := e) hl hn
  let J := fun p => |(fderiv ℝ (decode e l) p).det|
  have hj : ContinuousAt J (encode e c) :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hd.continuousAt_fderiv one_ne_zero)).abs
  let C := J (encode e c) + 1
  have hb : ∀ᶠ p in 𝓝 (encode e c), J p < C :=
    hj.eventually (gt_mem_nhds (lt_add_one _))
  have hw : Continuous (fun a : Cylinder d => (a.1.1.1,a.1.2)) := by fun_prop
  have he : ∀ᶠ a in 𝓝[K] c, a ∈ chartSet e l ∧
      DifferentiableAt ℝ (decode e l) (encode e a) ∧ J (encode e a) ≤ C := by
    filter_upwards [self_mem_nhdsWithin,hw.continuousWithinAt.eventually h₁,
      (encode_cont e).continuousWithinAt.eventually ((hd.eventually (by simp)).and hb)]
      with a ha h ha'
    exact ⟨⟨ha.2.1,h ha.1.1.1⟩,ha'.1.differentiableAt one_ne_zero,ha'.2.le⟩
  obtain ⟨W,hW,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  have hsub := (inter_subset_inter (interior_subset (s := W)) (Subset.refl K)).trans hs
  have hmem : interior W ∩ K ∈ 𝓝[K] c := by
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (interior_mem_nhds.mpr hW)
  exact ⟨interior W ∩ K,hmem,isOpen_interior.measurableSet.inter
      (window_compact hΩ T).measurableSet,e,l,C,fun _ h => (hsub h).1,fun _ h => (hsub h).2⟩

end Impact
end Weyl
