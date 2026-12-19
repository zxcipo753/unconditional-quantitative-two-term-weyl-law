module
public import TwoTermWeylLawLean.WindowWeights

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}

variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d} {T U : Operator Ω}

open Boundary Dirichlet

theorem PositiveWeights.complex (h : PositiveWeights Ω D S) (hΩ : Domain Ω)
    (hS : BasisFor Ω D σ S) {ψ : Func d} (hψ : ContDiff ℝ ∞ ψ) :
    WeightedLaw Ω D S .closed ψ := by
  let F := fun r : ℝ => (∫ x, diagonal S .closed r x • ψ x ∂dx Ω) -
    (a d * r^d) • (∫ x, ψ x ∂dx Ω) -
    (b d * r^(d-1)) • ((∫ x in frontier Ω \ D, ψ x ∂area Ω) - ∫ x in D, ψ x ∂area Ω)
  have hi : Integrable ψ (dx Ω) :=
    (hψ.continuous.continuousOn.integrableOn_compact hΩ.2.2.2.1.isCompact_closure).mono_set
      subset_closure
  have hj := wall_int hΩ hψ.continuous
  have hp (L : ℂ →L[ℝ] ℝ) : (fun t => L (F t)) =o[atTop] (fun t : ℝ => t^(d-1)) := by
    have hh := h.signed hΩ hS (L.contDiff.comp hψ)
    refine IsLittleO.congr' hh (Eventually.of_forall fun r => ?_) (EventuallyEq.refl ..)
    simp only [F,bulkTest,Function.comp_apply,map_sub,map_smul,
      ← L.integral_comp_comm hi,← L.integral_comp_comm hj.restrict,
      ← L.integral_comp_comm (bulk_int hΩ hS hψ.continuous r),smul_eq_mul]
    simp only [mul_comm (diagonal S .closed r _)]
    ring
  have hs : F =o[atTop] (fun t : ℝ => t^(d-1)) := by
    apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [isLittleO_iff.mp (hp Complex.reCLM) (half_pos hε),
      isLittleO_iff.mp (hp Complex.imCLM) (half_pos hε)] with t ht ht'
    apply (Complex.norm_le_abs_re_add_abs_im (F t)).trans
    change |(F t).re| ≤ _ at ht
    change |(F t).im| ≤ _ at ht'
    linarith
  refine IsLittleO.congr' hs (Eventually.of_forall fun r => ?_) (EventuallyEq.refl ..)
  simp only [F,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,
    mul_comm (diagonal S .closed r _ : ℂ)]

def NaturalMeans (Ω D : Set (V d)) : Prop :=
  ∃ S, BasisFor Ω D 0 S ∧ PositiveWeights Ω D S

theorem natural_iff (hΩ : Domain Ω) : NaturalMeans Ω D ↔ NaturalWeighted Ω D := by
  constructor
  · rintro ⟨S,hS,h⟩
    exact ⟨S,hS,fun _ hw => h.complex hΩ hS hw⟩
  rintro ⟨S,hS,h⟩
  refine ⟨S,hS,fun w hw hp => ?_⟩
  exact (means_iff (le_trans (by decide) hΩ.1) (bulk_mono hΩ hS hw.continuous hp)).mpr
    (real_weight (h _ (Complex.ofRealCLM.contDiff.comp hw)))

end Weyl.Windows
