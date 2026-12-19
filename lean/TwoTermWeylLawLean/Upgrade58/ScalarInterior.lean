module
public import TwoTermWeylLawLean.Upgrade58.InteriorCount
public import TwoTermWeylLawLean.Reduction
public import TwoTermWeylLawLean.Upgrade58.WindowLocalization
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}


theorem neumann_remainder (Ω : Set (V d)) (S : Spectrum d) (c : Cut) :
    mixedRemainder Ω ∅ S c = remainder Ω (count S.μ c 1) (a d) (b d) := by
  have he : (area Ω).restrict (frontier Ω) = area Ω := by
    rw [area,Measure.restrict_smul,Measure.restrict_restrict_of_subset Subset.rfl]
  have ha : (area Ω).real (frontier Ω) = surf Ω := by
    rw [surf,measureReal_def,measureReal_def]
    conv_rhs => rw [← he, Measure.restrict_apply_univ]
  funext r
  simp only [mixedRemainder,remainder,sdiff_empty,measureReal_empty,sub_zero,ha]
  ring

/-- For the entire scalar part of B, only interior pointwise asymptotics
for one Neumann basis are used in addition to A and C. -/
theorem scalar_of_neumann_interior (hA : TheoremA) (hC : TheoremC)
    (hΩ : Domain Ω) (hs : BasisFor Ω ∅ 0 S) (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x) :
    ScalarB Ω := by
  have h := dirichlet_neumann_of_A_C hA hC d Ω hΩ
  have hc : mixedRemainder Ω ∅ S .closed =o[atTop] (fun t : ℝ => t^(d-1)) := by
    rw [neumann_remainder]
    simpa only [Law,Wall.sign,one_mul] using (h .neumann).2 S hs .closed 1 le_rfl
  refine ⟨h,fun σ hσ => ?_⟩
  obtain ⟨U,ht,_,hm⟩ := multiplier hσ
  apply all_powers
  refine ⟨robin_basis hΩ MeasurableSet.empty hσ, fun R hR c => ?_⟩
  have he := count_of_local hΩ MeasurableSet.empty hs hc hl ht
    ((multiplier_iff MeasurableSet.empty hm).mpr hR) c
  rwa [neumann_remainder] at he

theorem small_perturb (hΩ : Domain Ω) (hD : MeasurableSet D)
    (hs : BasisFor Ω D 0 S)
    (hc : mixedRemainder Ω D S .closed =o[atTop] (fun t : ℝ => t^(d-1)))
    (hl : ∀ᵐ x ∂dx Ω, LocalLaw S .closed x) (hR : Realization Ω D U R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ L : Finset ℕ,
      (∀ i ∈ L, r^2 ≤ R.μ i ∧ R.μ i ≤ (r+1)^2) → bandMass hR L ≤ ε*r^d := by
  have hS := (constantOp_iff hD 0).mpr hs
  have hw := small_of_tests hΩ hS hc (tests_of_local hΩ hs hc hl)
  obtain ⟨K,hK,h⟩ := window_localization hΩ hS hR
  intro ε hε
  filter_upwards [hw (K+1) (by linarith) (ε/4) (by positivity),eventually_ge_atTop (K+1)]
    with r hr hr'
  intro L hL
  obtain ⟨F,hF,hm⟩ := h r (by linarith) L hL
  have hh : shell S r (K+1) F := by
    intro i hi
    obtain ⟨hl,hu⟩ := hF i hi
    have hn : 0 < S.μ i := sqrt_pos.mp (by linarith)
    rw [← Real.sq_sqrt hn.le]
    exact ⟨pow_lt_pow_left₀ (by linarith) (by linarith) (by decide),
      pow_le_pow_left₀ (by positivity) (by linarith) _⟩
  exact hm.trans ((mul_le_mul_of_nonneg_left (hr F hh) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring))

end Weyl.Upgrade58.NonlocalRobinTraceNorm

