module
public import TwoTermWeylLawLean.R8Variational

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Riesz
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {J : H →L[ℂ] X} {A : H →L[ℂ] H} {s : ℕ → ℝ} {u : ℕ → H}
    {a E b : ℝ} {I : Finset ℕ}

theorem sum_majorant (h : Decomposition J A (fun i => s i + a) u)
    (ha : ∀ x, 0 ≤ ⟪x,A x⟫.re) (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (hI : ∀ i, s i < E → i ∈ I) (hi : ∀ i ∈ I, s i ≤ E)
    {v : ℕ → H} (hv : Orthonormal ℂ (fun j => J (v j))) (L : Finset ℕ) :
    ∑ j ∈ L, (E+a - ⟪v j,A (v j)⟫.re) ≤ ∑ i ∈ I, (E-s i) := by
  have he (j) := majorant h ha hs hI (v j)
  simp only [hv.1,one_pow,mul_one] at he
  refine (Finset.sum_le_sum (s:=L) (fun j _ => he j)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi' => ?_
  rw [← Finset.mul_sum]
  apply mul_le_of_le_one_right (sub_nonneg.mpr (hi i hi'))
  have hl := hv.sum_inner_products_le (s:=L) (J (u i))
  rw [h.orth.1 i,one_pow] at hl
  exact (le_of_eq (Finset.sum_congr rfl fun j _ => congrArg (fun x : ℝ => x^2)
    (norm_inner_symm (𝕜:=ℂ) _ _))).trans hl

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

def total (hS : Realization Ω D T S) (t : ℝ) :=
  ∑ i ∈ lowSet hS .closed t, (t^2-S.μ i)

theorem total_ordered_cost (hΩ : Domain Ω) (ht : T.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R) {k : ℝ}
    (hk : ∀ x, ⟪x,(T-U) x⟫.re ≤ k * ‖x‖^2) (t : ℝ) :
    total hR t - total hS t ≤ k * bandMass hR (lowSet hR .closed t) := by
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  obtain ⟨c,B,hb,hB,hc⟩ := mixed_form hΩ hg D T ht
  let v := fun j => insertField hΩ hg (hR.1 j).1.choose
  let J := entry G D
  have hv : Orthonormal ℂ (fun j => J (v j)) := mode_orth hR
  have hp (x) : 0 ≤ ⟪x,B x⟫.re := by linarith [hc x,sq_nonneg ‖x‖]
  have hh := sum_majorant (E:=t^2) (hS.decomposition hΩ hg hb) hp hB
    (fun i hi => (hS.finite .closed t).mem_toFinset.mpr hi.le) (fun _ => in_low hS .closed t)
    (v:=v) hv (lowSet hR .closed t)
  rw [sub_le_comm,total,bandMass,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun j _ => ?_).trans hh
  let W := wallVector hR j
  have he := (hR.1 j).1.choose_spec (R.φ j) (hR.1 j).1.choose
  have hq : wallMap G D (v j) = W := hg.field hΩ (hR.1 j).1.choose.1
  have hvj : ⟪v j,v j⟫ = 1 + ∑ i, pair Ω ((R.φ j).g i) ((R.φ j).g i) := by
    change ⟪(v j).val,(v j).val⟫ = _
    rw [PiLp.inner_apply,Fintype.sum_option]
    apply congrArg₂ (· + ·)
    · exact (orthonormal_iff_ite.mp hv j j).trans (ite_eq_left rfl)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_pair]
    exact pair_congr ((hR.1 j).1.choose.1.2.2 i).1.coeFn_toLp
      ((hR.1 j).1.choose.1.2.2 i).1.coeFn_toLp
  rw [hR.2.1,ite_eq_left rfl,mul_one] at he
  have hJ : ⟪entry G D (v j),entry G D (v j)⟫ = 1 :=
    (orthonormal_iff_ite.mp hv j j).trans (ite_eq_left rfl)
  have hu : ⟪v j,B (v j)⟫ = ((R.μ j+c:ℝ):ℂ) + ⟪W,(T-U) W⟫ := by
    rw [hb,hq,hJ,hvj,show (T-U) W = T W - U W from rfl,inner_sub_right]
    push_cast
    unfold W wallVector
    linear_combination he
  have h := hk W
  rw [hu,Complex.add_re,Complex.ofReal_re]
  unfold W at *
  linarith

theorem total_bound (hΩ : Domain Ω) (ht : T.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R) (t : ℝ) :
    total hR t - total hS t ≤ ‖T-U‖ * bandMass hR (lowSet hR .closed t) := by
  refine total_ordered_cost hΩ ht hS hR (fun W => ?_) t
  have h := (Complex.re_le_norm ⟪W,(T-U) W⟫).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((T-U).le_opNorm W) (norm_nonneg _)))
  exact h.trans_eq (by ring)

end Weyl.Riesz
