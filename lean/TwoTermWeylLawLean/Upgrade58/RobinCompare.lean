module

public import TwoTermWeylLawLean.Upgrade58.RobinRealization

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem Realization.finite (hS : Realization Ω D T S) (c : Cut) (t : ℝ) :
    (below S c t).Finite := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hS.2.2.2.eventually (eventually_gt_atTop (t^2)))
  refine (finite_Iio n).subset fun j hj => ?_
  change j < n
  apply lt_of_not_ge
  intro he
  cases c
  · exact (hn j he).not_ge hj
  · exact (hn j he).not_ge (le_of_lt hj)

/-- Compare the two forms on the same essential space with the same shift.
Only the smaller form needs to be coercive after shifting. -/
theorem count_antitone (hΩ : Domain Ω) (ht : T.IsSymmetric)
    (hS : Realization Ω D T S) (hR : Realization Ω D U R)
    (hle : ∀ x, ⟪x,T x⟫.re ≤ ⟪x,U x⟫.re) (c : Cut) (t : ℝ) :
    count R.μ c 1 t ≤ count S.μ c 1 t := by
  obtain ⟨G,hg⟩ := bounded_trace hΩ
  obtain ⟨a,A,ha,hA,hc⟩ := mixed_form hΩ hg D T ht
  have := mixed_complete hΩ G D
  let Q := wallMap G D
  let B := A + Q.adjoint.comp ((U-T).comp Q)
  have hb : MixedForm G D U a B := by
    intro x y
    change ⟪x,A y + Q.adjoint (U (Q y) - T (Q y))⟫ = _
    rw [inner_add_right,ContinuousLinearMap.adjoint_inner_right,inner_sub_right,ha]
    unfold Q
    ring
  have hl (x) : ⟪x,A x⟫.re ≤ ⟪x,B x⟫.re := by
    rw [ha,hb,Complex.add_re,Complex.add_re,Complex.add_re,Complex.add_re]
    exact add_le_add_left (add_le_add_right (hle _) _) _
  have hp (x) : 0 ≤ ⟪x,A x⟫.re := by nlinarith [hc x,sq_nonneg ‖x‖]
  have hd := hS.decomposition hΩ hg ha
  have hd' := hR.decomposition hΩ hg hb
  simp only [count,pow_one,mul_one]
  apply Nat.cast_le.mpr
  have hf := hR.finite c t
  by_cases hn : (below R c t).Nonempty
  · obtain ⟨j,hj,hmax⟩ := hf.toFinset.exists_max_image R.μ (by simpa using hn)
    simp only [hf.mem_toFinset] at hj hmax
    refine hd.compare hd' hp hA hl (R.μ j + a) (hS.finite c t) hf ?_ ?_
    · intro i hi
      have he : S.μ i ≤ R.μ j := le_of_add_le_add_right hi
      cases c
      · exact he.trans hj
      · exact he.trans_lt hj
    · exact fun i hi => add_le_add_left (hmax i hi) _
  · change (below R c t).ncard ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty]
    exact Nat.zero_le _

def constantOp (Ω : Set (V d)) (r : ℝ) : Operator Ω :=
  (r : ℂ) • ContinuousLinearMap.id ℂ (SpaceY Ω)

theorem constantOp_symm (Ω : Set (V d)) (r : ℝ) : (constantOp Ω r).IsSymmetric := by
  intro x y
  change ⟪(r : ℂ) • x,y⟫ = ⟪x,(r : ℂ) • y⟫
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem constantOp_iff (hD : MeasurableSet D) (r : ℝ) :
    Realization Ω D (constantOp Ω r) S ↔ BasisFor Ω D (fun _ => r) S :=
  multiplier_iff hD fun x => Lp.coeFn_smul (r : ℂ) x

theorem constantOp_diag (r : ℝ) (x : SpaceY Ω) :
    ⟪x,constantOp Ω r x⟫.re = r * ‖x‖^2 := by
  change ⟪x,(r : ℂ) • x⟫.re = _
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
  change ((r : ℂ) * ((‖x‖^2:ℝ):ℂ)).re = _
  rw [← Complex.ofReal_mul,Complex.ofReal_re]

theorem count_bounds (hΩ : Domain Ω) (ht : T.IsSymmetric)
    (hS : Realization Ω D T S) (hD : MeasurableSet D)
    {P M : Spectrum d} (hp : BasisFor Ω D (fun _ => ‖T‖) P)
    (hm : BasisFor Ω D (fun _ => -‖T‖) M) (c : Cut) (t : ℝ) :
    count P.μ c 1 t ≤ count S.μ c 1 t ∧ count S.μ c 1 t ≤ count M.μ c 1 t := by
  have hb (x : SpaceY Ω) : |⟪x,T x⟫.re| ≤ ‖T‖ * ‖x‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
  constructor
  · refine count_antitone hΩ ht hS ((constantOp_iff hD _).mpr hp) (fun x => ?_) c t
    rw [constantOp_diag]
    exact (abs_le.mp (hb x)).2
  · refine count_antitone hΩ (constantOp_symm _ _) ((constantOp_iff hD _).mpr hm) hS
      (fun x => ?_) c t
    rw [constantOp_diag,neg_mul]
    exact (abs_le.mp (hb x)).1

end Weyl.Upgrade58.NonlocalRobinTraceNorm
