module
public import TwoTermWeylLawLean.StrainInterior
public import TwoTermWeylLawLean.StrainFourier

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

variable {k : V d → ℝ}

theorem scalar_bound (a b c f g : ℂ) (k x y L : ℝ) (hk : |k| ≤ 1)
    (hx : |x| ≤ L) (hy : |y| ≤ L) (he : c = (a+b)/2) :
    ‖((k:ℂ)*a+x*f) + ((k:ℂ)*b+y*g)‖^2 ≤
      16 * ‖c‖^2 + 4*L^2*(‖f‖^2+‖g‖^2) := by
  have hL := (abs_nonneg _).trans hx
  rw [show ((k:ℂ)*a+x*f) + ((k:ℂ)*b+y*g) = (k:ℂ)*(2*c) + ((x:ℂ)*f+(y:ℂ)*g)
    by rw [he]; ring]
  have h := (norm_add_le ((k:ℂ)*(2*c)) ((x:ℂ)*f+(y:ℂ)*g)).trans
    (add_le_add le_rfl (norm_add_le _ _))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat] at h
  have hl := h.trans (add_le_add (mul_le_of_le_one_left (by positivity) hk)
    (add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hy (norm_nonneg _))))
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
  linarith only [sq_nonneg (2*‖c‖-(L*‖f‖+L*‖g‖)),sq_nonneg (L*‖f‖-L*‖g‖),sq_nonneg ‖c‖]

theorem entry_mass (Ω : Set (V d)) (u : VectorField d) (i : Fin d) :
    mass Ω (u.entry i).f ≤ velocityMass Ω u := by
  unfold velocityMass
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  exact fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem cut_pair (hΩ : Domain Ω) (hu : ∀ i, H1 Ω (u.entry i))
    (hk : ContDiff ℝ ∞ k) (hz : ∀ y ∈ frontier Ω, k y = 0)
    (hk' : ∀ x, |k x| ≤ 1) {L : ℝ} (hl : ∀ i x, |slope k i x| ≤ L) (i j : Fin d) :
    let v := cut hΩ hu hk hz
    ‖(v i).val (some j) + (v j).val (some i)‖^2 ≤
      16 * strain Ω u + 8*L^2*velocityMass Ω u := by
  intro v
  let g := fun i j => (v i).val (some j)
  let a := fun x => ((u.entry i).g j x + (u.entry j).g i x)/2
  have ha : MemLp a 2 (dx Ω) := by
    simp only [a,div_eq_mul_inv]
    exact (((hu i).2.2 j).1.add ((hu j).2.2 i).1).mul_const _
  have he (i j) : ⇑(g i j) =ᵐ[dx Ω] (scaleField k (u.entry i)).g j :=
    ((cut_essential hΩ hu hk hz i).1.2.2 j).1.coeFn_toLp
  have h : mass Ω a ≤ strain Ω u := by
    have hh := symm_le hΩ hu i j
    rw [symm_sq] at hh
    exact le_of_mul_le_mul_left hh (by norm_num)
  refine le_trans (b := 16*mass Ω a + 4*L^2*(mass Ω (u.entry i).f + mass Ω (u.entry j).f))
    ?_ (by linarith only [h,mul_le_mul_of_nonneg_left (entry_mass Ω u i) (sq_nonneg L),
      mul_le_mul_of_nonneg_left (entry_mass Ω u j) (sq_nonneg L)])
  rw [← L2_sq,mass,mass,mass,← integral_add (hu i).1.norm.integrable_sq
    (hu j).1.norm.integrable_sq,← integral_const_mul,← integral_const_mul,← integral_add]
  · refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) ?_ ?_
    · exact (ha.norm.integrable_sq.const_mul _).add
        (((hu i).1.norm.integrable_sq.add (hu j).1.norm.integrable_sq).const_mul _)
    · filter_upwards [Lp.coeFn_add (g i j) (g j i),he i j,he j i] with x hx hi hj
      change ‖(g i j + g j i) x‖^2 ≤ _
      rw [hx,Pi.add_apply,hi,hj]
      exact scalar_bound _ _ _ _ _ _ _ _ _ (hk' x) (hl j x) (hl i x) rfl
  · exact ha.norm.integrable_sq.const_mul _
  · exact ((hu i).1.norm.integrable_sq.add (hu j).1.norm.integrable_sq).const_mul _

end Weyl.Strain
