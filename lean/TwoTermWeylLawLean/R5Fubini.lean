module
public import TwoTermWeylLawLean.R5Joint

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

abbrev offsetMeasure := (volume : Measure ℝ).restrict (Icc (-1:ℝ) 2)

theorem span_integrable (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) (n : ℕ) :
    Integrable (fun p : V d × ℝ => sectionDiag S p.1 (n+p.2))
      ((dx Ω).prod offsetMeasure) := by
  have : IsFiniteMeasure offsetMeasure := by unfold offsetMeasure; infer_instance
  obtain ⟨F,hF,h⟩ := joint_representative hΩ hs n
  have ha : ∀ᵐ p ∂(dx Ω).prod offsetMeasure, p.1 ∈ Ω :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hΩ.2.2.1.measurableSet)
  have hb : ∀ᵐ p ∂(dx Ω).prod offsetMeasure, p.2 ∈ Icc (-1:ℝ) 2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  refine ((diag_integrable hs ((n:ℝ)+2)).comp_fst offsetMeasure).mono'
    (hF.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [ha,hb] with p hp hp'
    exact h _ hp _ hp'
  filter_upwards [hb] with p hp
  have ht : ((n:ℝ)+p.2)^2 ≤ ((n:ℝ)+2)^2 := by
    rw [sq_le_sq,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+2),abs_le]
    constructor <;> linarith [hp.1,hp.2,Nat.cast_nonneg (α:=ℝ) n]
  change ‖diagonal S .closed (n+p.2) p.1‖ ≤ diagonal S .closed (n+2) p.1
  rw [diagonal_finite _ _ _ (finite_below hs _ _),
    diagonal_finite _ _ _ (finite_below hs _ _),Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro i hi
  simp only [Set.Finite.mem_toFinset,below,mem_ofPred_eq,Cut.test] at hi ⊢
  exact hi.trans ht

theorem span_gap_integrable {τ : V d → ℝ} (hΩ : Domain Ω)
    (hs : BasisFor Ω D σ S) (hr : BasisFor Ω D τ R) (n : ℕ) :
    Integrable (fun p : V d × ℝ => discrepancy d (sectionDiag R p.1) (sectionDiag S p.1) n p.2)
      ((dx Ω).prod offsetMeasure) :=
  ((span_integrable hΩ hr n).sub (span_integrable hΩ hs n)).abs.div_const _

theorem span_bulk_integrable (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) (n : ℕ) :
    Integrable (bulkError S n) (dx Ω) := by
  have := Dirichlet.finite_dx hΩ.2.2.2.1
  have hi : Integrable (fun s : ℝ => principal d (n+s)) offsetMeasure :=
    (show Continuous (fun s : ℝ => principal d (n+s)) by unfold principal; fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc
  exact (((span_integrable hΩ hs n).sub (hi.comp_snd (dx Ω))).abs.div_const
    ((n:ℝ)^(d-1))).integral_prod_left


end Weyl.Windows
