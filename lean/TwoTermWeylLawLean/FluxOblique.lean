module
public import TwoTermWeylLawLean.FluxIdentity
public import TwoTermWeylLawLean.StrainCut

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

namespace Flux

theorem oblique (hΩ : Domain Ω) {y : V d} (hy : y ∈ frontier Ω)
    (i j : Fin d) (c b : ℝ) (hn : inner ℝ (normal Ω y) (direction i j c b) ≠ 0) :
    ∃ U ∈ 𝓝[frontier Ω] y, ∃ C : ℝ, 0 < C ∧ ∀ z : traceGraph Ω, ∀ t : ℝ, 1 ≤ t →
      (∫ x in U, ‖z.val.2 x‖^2 ∂area Ω) ≤ C *
        (‖(c:ℂ) • z.val.1 (some i) + (b:ℂ) • z.val.1 (some j)‖^2/t + t*‖z.val.1 none‖^2) := by
  let e := direction i j c b
  have he : 0 < ‖e‖ := norm_pos_iff.mpr (fun hz => hn (by change inner ℝ _ e = _; rw [hz,inner_zero_right]))
  let a := ‖e‖⁻¹
  have ha : 0 < a := by unfold a; positivity
  have heq : direction i j (a*c) (a*b) = a • e := by
    simp only [direction,e,smul_add,smul_smul]
  have hu : ‖direction i j (a*c) (a*b)‖ = 1 := by
    rw [heq,norm_smul,Real.norm_of_nonneg ha.le,inv_mul_cancel₀ he.ne']
  have hv : inner ℝ (normal Ω y) (direction i j (a*c) (a*b)) ≠ 0 := by
    rw [heq,inner_smul_right]
    exact mul_ne_zero ha.ne' hn
  obtain ⟨U,hU,C,hC,h⟩ := local_along hΩ hy hu hv
  refine ⟨U,hU,C*(1+a^2),by positivity,fun z t ht => ?_⟩
  have hp : 0 < t := by linarith
  refine (h _ _ _ (Lp.memLp z.val.2) (directional hΩ z i j (a*c) (a*b)) t ht).trans ?_
  rw [Complex.ofReal_mul,Complex.ofReal_mul,← smul_smul,← smul_smul,← smul_add,
    norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,mul_pow,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [mul_div_assoc,mul_add (1+_)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))

def wallLift (hΩ : Domain Ω) (hu : (∀ i, H1 Ω (u.entry i))) (i : Fin d) : traceGraph Ω :=
  ⟨_,mem_traceGraph hΩ (hu i)⟩

theorem combined (hΩ : Domain Ω) {y : V d} (hy : y ∈ frontier Ω)
    (i j : Fin d) (c b : ℝ) (hn : inner ℝ (normal Ω y) (direction i j c b) ≠ 0) :
    ∃ U ∈ 𝓝[frontier Ω] y, ∃ C : ℝ, 0 < C ∧ ∀ u : VectorField d, (∀ i, H1 Ω (u.entry i)) →
      ∀ t : ℝ, 1 ≤ t →
      (∫ x in U, ‖(c:ℂ)*(u.entry i).tr x + (b:ℂ)*(u.entry j).tr x‖^2 ∂area Ω) ≤
        C * (strain Ω u/t + t*velocityMass Ω u) := by
  obtain ⟨U,hU,C,hC,h⟩ := oblique hΩ hy i j c b hn
  let m := |c|+|b|
  let L := 1+4*(m^2)^2+m^2
  have hm : 0 ≤ m := by unfold m; positivity
  have hL : 0 < L := by unfold L; positivity
  refine ⟨U,hU,C*L,by positivity,fun u hu t ht => ?_⟩
  let w := wallLift hΩ hu
  let z := combine w i j c b
  have ht' : 0 < t := by linarith
  have hv := velocity_nonneg Ω u
  have hs := strain_nonneg Ω u
  have hw (k) : ‖(w k).val.1 none‖ ≤ Real.sqrt (velocityMass Ω u) := by
    apply Real.le_sqrt_of_sq_le
    have he : ⇑((w k).val.1 none) =ᵐ[dx Ω] (u.entry k).f := (hu k).1.coeFn_toLp
    rw [Clamped.mass_eq he]
    exact entry_mass Ω u k
  have hx : ‖z.val.1 none‖^2 ≤ L*velocityMass Ω u := by
    have he : ‖z.val.1 none‖ ≤ m*Real.sqrt (velocityMass Ω u) := by
      change ‖(c:ℂ) • (w i).val.1 none + (b:ℂ) • (w j).val.1 none‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      unfold m
      rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,add_mul]
      gcongr <;> apply hw
    refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
    rw [mul_pow,Real.sq_sqrt hv]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hv
  have hg : ‖(c:ℂ) • z.val.1 (some i) + (b:ℂ) • z.val.1 (some j)‖^2 ≤ L*strain Ω u := by
    have hh := quadratic (lift hΩ hu) i j c b
      (fun k l => Real.le_sqrt_of_sq_le (symm_le hΩ hu k l))
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
    rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc,mul_comm _ 4]
    exact mul_le_mul_of_nonneg_right (by unfold L m; linarith [sq_nonneg (|c|+|b|)]) hs
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ((h z t ht).trans ?_)
  · have he (l) : ⇑((w l).val.2) =ᵐ[area Ω] (u.entry l).tr := (hu l).2.1.coeFn_toLp
    let f := fun l => (w l).val.2
    have hz : ⇑(z.val.2) =ᵐ[area Ω] fun x => (c:ℂ)*(u.entry i).tr x + (b:ℂ)*(u.entry j).tr x := by
      filter_upwards [Lp.coeFn_add ((c:ℂ) • f i) ((b:ℂ) • f j),Lp.coeFn_smul (c:ℂ) (f i),
        Lp.coeFn_smul (b:ℂ) (f j),he i,he j] with x ha hb hc hi hj
      change ((c:ℂ) • f i + (b:ℂ) • f j) x = _
      rw [ha,Pi.add_apply,hb,hc]
      change (c:ℂ)*(w i).val.2 x + (b:ℂ)*(w j).val.2 x = _
      rw [hi,hj]
    filter_upwards [ae_restrict_of_ae hz] with x hxx
    rw [hxx]
  · rw [mul_assoc C,mul_add L,← mul_div_assoc,mul_left_comm L t]
    gcongr

end Flux

end Weyl.Strain
