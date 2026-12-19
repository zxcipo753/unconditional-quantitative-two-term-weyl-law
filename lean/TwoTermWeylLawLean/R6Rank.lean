module
public import TwoTermWeylLawLean.R6Selection
public import TwoTermWeylLawLean.R6Blend

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows Module
variable {w : V d → ℝ} {I : Finset ℕ}

theorem loss_int (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hw : ContDiff ℝ ∞ w) (z : Coefs I) :
    Integrable (fun x => (1-w x^2)*‖blend S I z x‖^2) (dx Ω) ∧
    (∫ x, (1-w x^2)*‖blend S I z x‖^2 ∂dx Ω) =
      ‖z‖^2 - mass Ω (trial S I w z) := by
  have hi := (blend_lp h z).norm.integrable_sq
  have ht : MemLp (trial S I w z) 2 (dx Ω) := scale_mem (blend_lp h z)
    hw.continuous hΩ ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun _ hx => subset_closure hx)
  have he (x) : (1-w x^2)*‖blend S I z x‖^2 =
      ‖blend S I z x‖^2 - ‖trial S I w z x‖^2 := by
    simp [trial_eval,mul_pow,sq_abs,sub_mul]
  simp_rw [he]
  rw [integral_sub hi ht.norm.integrable_sq,← blend_mass h z]
  exact ⟨hi.sub ht.norm.integrable_sq,rfl⟩

theorem mass_space (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hw : ContDiff ℝ ∞ w) (hn : ∀ x ∈ Ω, 0 ≤ 1-w x^2) (t : ℝ) :
    let L := (finite_below h .closed t).toFinset
    ∃ W : Submodule ℂ (Coefs L),
      count S.μ .closed 1 t - 2 * bulkTest Ω S (fun x => 1-w x^2) t ≤ finrank ℂ W ∧
      ∀ z ∈ W, ‖z‖ = 1 → 1/2 ≤ mass Ω (trial S L w z) := by
  intro L
  have hr : (finrank ℂ (Coefs L) : ℝ) = count S.μ .closed 1 t := by
    unfold Coefs
    rw [finrank_euclideanSpace,Fintype.card_coe]
    simp only [count,pow_one,mul_one]
    exact congrArg Nat.cast (Set.ncard_eq_toFinset_card _ (finite_below h .closed t)).symm
  rw [← hr]
  apply select_rank
  intro n v hv he
  have hi (j) := loss_int hΩ h hw (v j)
  let f := fun j x => (1-w x^2)*‖blend S L (v j) x‖^2
  have hb : (n:ℝ)*(1/2) ≤ ∑ j, ∫ x, f j x ∂dx Ω := by
    rw [show (n:ℝ)*(1/2) = ∑ _ : Fin n, (1:ℝ)/2 by simp]
    apply Finset.sum_le_sum
    intro j _
    unfold f
    rw [(hi j).2,hv.1 j,one_pow]
    have hh : ¬ 1/2 ≤ mass Ω (trial S L w (v j)) := he j
    linarith
  rw [← integral_finsetSum _ (fun j _ => (hi j).1)] at hb
  have hu : (n:ℝ)*(1/2) ≤ bulkTest Ω S (fun x => 1-w x^2) t := by
    refine hb.trans (integral_mono_ae (integrable_finsetSum _ (fun j _ => (hi j).1))
      (real_int hΩ h (continuous_const.sub (hw.continuous.pow 2)) t) ?_)
    filter_upwards [ae_restrict_mem hΩ.2.2.1.measurableSet] with x hx
    rw [← Finset.mul_sum,diagonal_finite .closed t x (finite_below h .closed t)]
    exact mul_le_mul_of_nonneg_left (blend_bessel hv S x) (hn x hx)
  linarith only [hu]

end Weyl.Packets
