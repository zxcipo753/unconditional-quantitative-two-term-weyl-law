module
public import TwoTermWeylLawLean.StrainCut

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

theorem graph_budget (hΩ : Domain Ω) (hu : ∀ i, H1 Ω (u.entry i))
    {k : V d → ℝ} (hk : ContDiff ℝ ∞ k) (hz : ∀ y ∈ frontier Ω, k y = 0)
    (hk' : ∀ x, |k x| ≤ 1) {L : ℝ} (hl : ∀ i x, |slope k i x| ≤ L) (i : Fin d) :
    let v := cut hΩ hu hk hz
    ‖v i‖^2 ≤ ‖incl Ω (v i)‖^2 +
      d * (3 * (16*strain Ω u + 8*L^2*velocityMass Ω u)) := by
  intro v
  let M := 16*strain Ω u + 8*L^2*velocityMass Ω u
  have hd (j : Fin d) : ‖(v j).val (some j)‖^2 ≤ M := by
    have hh : ‖(v j).val (some j) + (v j).val (some j)‖^2 ≤ M :=
      cut_pair hΩ hu hk hz hk' hl j j
    rw [← two_smul ℂ,norm_smul,Complex.norm_ofNat] at hh
    linarith [sq_nonneg ‖(v j).val (some j)‖]
  have hp (j : Fin d) : ‖(v i).val (some j)‖^2 ≤ 3*M := by
    have hh : ‖(v i).val (some j) + (v j).val (some i)‖^2 ≤ M :=
      cut_pair hΩ hu hk hz hk' hl i j
    exact (pair_bound hΩ v i j).trans (by linarith only [hh,hd i,hd j])
  change ‖(v i).val‖^2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hp j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact add_le_add le_rfl hs

theorem absorb (hΩ : Domain Ω) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ r : ℝ in atTop,
    ∀ {u : VectorField d} (hu : ∀ i, H1 Ω (u.entry i)) {k : V d → ℝ}
      (hk : ContDiff ℝ ∞ k) (hz : ∀ y ∈ frontier Ω, k y = 0),
      (∀ x ∈ Ω, a/r ≤ sd Ω x → k x = 1) →
      strain Ω u ≤ r^2 * velocityMass Ω u →
      velocityMass Ω u ≤ C * size (cut hΩ hu hk hz) := by
  obtain ⟨C,hC,h⟩ := interior hΩ
  let a := Real.sqrt (1/(8*C))
  have ha : 0 < a := by unfold a; positivity
  have he : 8*C*a^2 = 1 := by
    rw [show a^2 = 1/(8*C) from Real.sq_sqrt (by positivity)]
    field_simp
  have ht : Tendsto (fun r : ℝ => a/r) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono fun r hr => div_pos ha hr⟩
  refine ⟨2*C,a,by positivity,ha,?_⟩
  filter_upwards [ht.eventually h,eventually_gt_atTop 0] with r hr hp
  intro u hu k hk hz he' hs
  have hb := hr hu hk hz he'
  have hh := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ C*(a/r)^2*4 by positivity)
  rw [← mul_assoc _ (r^2),show C*(a/r)^2*4*r^2 = 1/2 by
    rw [div_pow]; field_simp; linarith] at hh
  linarith

end Weyl.Strain
