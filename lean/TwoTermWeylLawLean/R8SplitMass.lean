module
public import TwoTermWeylLawLean.R8WallRank

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

theorem wall_split (hΩ : Domain Ω) {η : ℝ} (he : 0 < η) :
    ∃ k w : Func d, ContDiff ℝ ∞ k ∧ (∀ x, ‖k x‖ ≤ 1) ∧ mass Ω k < η ∧
      ContDiff ℝ ∞ w ∧ tsupport w ⊆ Ω ∧ (∀ x ∈ Ω, ‖w x‖^2 ≤ 1) ∧
      ∀ f : Func d, ContDiff ℝ ∞ f → mass Ω f ≤ mass Ω (w*f) + 4*mass Ω (k*f) := by
  obtain ⟨g,hg,hb,hn,hi⟩ := small_collar hΩ he
  obtain ⟨v,hv,hs,hh⟩ := deep_cut hΩ hg.continuous (fun x hx => (hb x hx).ge)
  let w : Func d := fun x => v x
  let k : Func d := fun x => g x
  have hk : ContDiff ℝ ∞ k := Complex.ofRealCLM.contDiff.comp hg
  have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp hv
  refine ⟨k,w,hk,fun x => ?_,?_,hw,(tsupport_comp_subset (g:=Complex.ofReal) rfl v).trans hs,
    fun x hx => ?_,fun f hf => ?_⟩
  · simpa [k] using hn x
  · simpa only [mass,k,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi
  · simpa only [w,Complex.norm_real,Real.norm_eq_abs,sq_abs] using sub_nonneg.mp (hh x hx).1
  have h {u : Func d} (hu : ContDiff ℝ ∞ u) :=
    (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hu.continuous).norm.integrable_sq
  unfold mass
  rw [← integral_const_mul,← integral_add (h (u:=w*f) (hw.mul hf)) ((h (u:=k*f) (hk.mul hf)).const_mul _)]
  refine integral_mono_ae (h hf) ((h (u:=w*f) (hw.mul hf)).add ((h (u:=k*f) (hk.mul hf)).const_mul _)) ?_
  filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
  simp only [Pi.mul_apply,w,k,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right (hh x hx).2 (sq_nonneg ‖f x‖)]

theorem interior_clamp (hΩ : Domain Ω) (hk : ContDiff ℝ ∞ k) (hs : tsupport k ⊆ Ω)
    (hf : ContDiff ℝ ∞ f) (m : ℕ) : clamped Ω m (k*f) := by
  refine ⟨hk.mul hf,fun y hy j _ J => ?_⟩
  have hn : y ∉ tsupport k := mt (@hs y) (outside_frontier hΩ.2.2.1 hy)
  have he : k*f =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport k).isOpen_compl.mem_nhds hn] with x hx
    simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport k from hx)]
  rw [coordJet,(he.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  simp

end Weyl.Packets
