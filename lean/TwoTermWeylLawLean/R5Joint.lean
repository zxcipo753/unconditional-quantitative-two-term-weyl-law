module
public import TwoTermWeylLawLean.R5Translate
public import TwoTermWeylLawLean.R5Mixed

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

def sectionDiag (S : Spectrum d) (x : V d) (t : ℝ) := diagonal S .closed t x

def spanError (d : ℕ) (N M : ℝ → ℝ) (n : ℕ) :=
  ∫ s in Icc (-1:ℝ) 2, discrepancy d N M n s

def principal (d : ℕ) (t : ℝ) := a d*t^d

def bulkError (S : Spectrum d) (n : ℕ) (x : V d) :=
  spanError d (sectionDiag S x) (principal d) n

def spanGap (R S : Spectrum d) (n : ℕ) (x : V d) :=
  spanError d (sectionDiag R x) (sectionDiag S x) n

theorem mode_meas (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) (i : ℕ) :
    Measurable (Ω.indicator (fun x => ‖(S.φ i).f x‖^2)) := by
  let f := fun x => ‖(S.φ i).f x‖^2
  have hf : ContinuousOn f Ω := (hs.1 i).2.1.continuousOn.norm.pow _
  refine measurable_of_isOpen fun U hu => ?_
  have ho := hf.isOpen_inter_preimage hΩ.2.2.1 hu
  change MeasurableSet (Ω.indicator f ⁻¹' U)
  by_cases h : (0:ℝ) ∈ U
  · rw [show Ω.indicator f ⁻¹' U = (Ω ∩ f ⁻¹' U) ∪ Ωᶜ by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx,h]]
    exact ho.measurableSet.union hΩ.2.2.1.measurableSet.compl
  rw [show Ω.indicator f ⁻¹' U = Ω ∩ f ⁻¹' U by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx,h]]
  exact ho.measurableSet

theorem joint_representative (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) (n : ℕ) :
    ∃ F : V d × ℝ → ℝ, Measurable F ∧
      ∀ x ∈ Ω, ∀ s ∈ Icc (-1:ℝ) 2, F (x,s) = sectionDiag S x (n+s) := by
  let I := (finite_below hs .closed ((n:ℝ)+2)).toFinset
  let G := fun i (p : V d × ℝ) => if S.μ i ≤ ((n:ℝ)+p.2)^2 then
    Ω.indicator (fun x => ‖(S.φ i).f x‖^2) p.1 else 0
  refine ⟨fun p => ∑ i ∈ I, G i p,Finset.measurable_fun_sum _ (fun i _ => ?_),?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      ((mode_meas hΩ hs i).comp measurable_fst) measurable_const
  intro x hx s h
  unfold sectionDiag diagonal
  simp only [ite_true,G,indicator_of_mem hx]
  symm
  apply finsum_eq_sum_of_support_subset
  rw [Function.support_subset_iff']
  intro i hi
  have ht : ((n:ℝ)+s)^2 ≤ ((n:ℝ)+2)^2 := by
    rw [sq_le_sq,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+2),abs_le]
    constructor <;> linarith [h.1,h.2,Nat.cast_nonneg (α:=ℝ) n]
  exact ite_eq_right (fun he => hi ((finite_below hs .closed _).mem_toFinset.mpr (le_trans he ht)))

theorem bulk_error_meas (hΩ : Domain Ω) (hs : BasisFor Ω D σ S) (n : ℕ) (b : ℝ) :
    MeasurableSet {x ∈ Ω | b < |bulkError S n x - 0|} := by
  obtain ⟨F,hF,he⟩ := joint_representative hΩ hs n
  let g := fun p : V d × ℝ => |F p - principal d (n+p.2)| / (n:ℝ)^(d-1)
  have hg : Measurable g := by unfold g principal; fun_prop
  let f := fun x => ∫ s in Icc (-1:ℝ) 2, g (x,s)
  have hf : Measurable f := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hh : {x ∈ Ω | b < |bulkError S n x - 0|} = Ω ∩ {x | b < |f x - 0|} := by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff]
    apply and_congr_right
    intro hx
    have h : bulkError S n x = f x := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs'
      simp only [g,he x hx s hs',discrepancy]
    rw [h]
  rw [hh]
  exact hΩ.2.2.1.measurableSet.inter (measurableSet_lt measurable_const
    (hf.sub measurable_const).abs)


end Weyl.Windows
