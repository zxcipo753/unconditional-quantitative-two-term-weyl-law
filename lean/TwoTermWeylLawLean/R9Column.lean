module
public import TwoTermWeylLawLean.R9Wavelength
public import TwoTermWeylLawLean.R7InteriorMean
public import TwoTermWeylLawLean.R6Moment
public import TwoTermWeylLawLean.R8Stability

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {T : Operator Ω} {S : Spectrum d}
  {w k : V d → ℝ} {r : ℝ}

def bulk (d : ℕ) (m r : ℝ) := 2/((d:ℝ)+2)*a d*m*r^(d+2)

theorem graph_symbol (hΩ : Domain Ω) (u : graph Ω) (r : ℝ) :
    Integrable (fun ξ => (r^2-rho ξ^2)*‖transform Ω (incl Ω u) ξ‖^2) ∧
    (∫ ξ, (r^2-rho ξ^2)*‖transform Ω (incl Ω u) ξ‖^2) =
      (r^2+1)*‖incl Ω u‖^2-‖u‖^2 := by
  have ho := hΩ.2.2.1
  have hb := hΩ.2.2.2.1
  let g := fun (i : Fin d) ξ => ‖transform Ω (u.val (some i)) ξ‖ ^ 2
  have hj (i : Fin d) : Integrable (g i) := (transform_sq ho hb _).1
  have he (ξ) : (r^2-rho ξ^2)*‖transform Ω (incl Ω u) ξ‖^2 =
      r^2 * ‖transform Ω (incl Ω u) ξ‖^2 - ∑ i, g i ξ := by
    rw [sub_mul,← frequency_eq,Clamped.frequency,Finset.sum_mul]
    simp only [g,transform_graph ho hb,norm_mul,norm_neg,mul_pow]
  simp_rw [he]
  have hi := (transform_sq ho hb (incl Ω u)).1.const_mul (r^2)
  have hh := integrable_finsetSum Finset.univ (fun i _ => hj i)
  refine ⟨hi.sub hh,?_⟩
  rw [integral_sub hi hh,integral_const_mul,integral_finsetSum _ fun i _ => hj i]
  simp only [g,(transform_sq ho hb _).2]
  rw [show ‖u‖^2 = ‖u.val‖^2 from rfl,PiLp.norm_sq_eq_of_L2,Fintype.sum_option,
    show u.val none = incl Ω u from rfl]
  ring

theorem column_upper (hΩ : Domain Ω) (hS : Realization Ω D T S)
    (hw : Continuous w) (v : ℕ → graph Ω)
    (hv : ∀ i, ⇑(incl Ω (v i)) =ᵐ[dx Ω] (scaleField w (S.φ i)).f)
    (I : Finset ℕ) (hr : 1 ≤ r) :
    (∑ i ∈ I, ((r^2+1)*‖incl Ω (v i)‖^2-‖v i‖^2)) ≤ bulk d (∫ x, w x^2 ∂dx Ω) r := by
  let m := ∫ x, w x^2 ∂dx Ω
  obtain ⟨hi,he⟩ := riesz_flat (d:=d) (lt_of_lt_of_le (by decide) hΩ.1) m hr
  have hj (i) (_ : i ∈ I) := (graph_symbol hΩ (v i) r).1
  unfold bulk
  rw [← he]
  simp_rw [← (graph_symbol hΩ _ r).2]
  rw [← integral_finsetSum _ hj]
  apply integral_mono (integrable_finsetSum _ hj) hi
  intro ξ
  dsimp only
  rw [← Finset.mul_sum]
  by_cases hh : ξ ∈ ball (0 : V d) (radius r)
  · rw [flat,indicator_of_mem hh]
    rw [mem_ball,dist_zero_right] at hh
    have hl : rho ξ ≤ r := by
      simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hh.le
        (by positivity : 0 ≤ 2*Real.pi)
    exact mul_le_mul_of_nonneg_left (column_bessel hΩ hS hw v hv I ξ)
      (sub_nonneg.mpr (pow_le_pow_left₀ (rho_nonneg ξ) hl 2))
  rw [flat,indicator_of_notMem hh,mul_zero]
  rw [mem_ball,dist_zero_right,not_lt] at hh
  have hl : r ≤ rho ξ := by
    simpa only [rho,radius_eq] using mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ 2*Real.pi)
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀
    (by linarith : 0 ≤ r) hl 2)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Weyl.Riesz
