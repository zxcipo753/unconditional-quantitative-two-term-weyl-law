module
public import TwoTermWeylLawLean.R9PhaseEnergy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Fringe
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Packets
variable {d : ℕ} {Ω D : Set (V d)} {S : Spectrum d} {φ : Func d}


def data (h : BasisFor Ω D 0 S) (j : ℕ) := liftData (h.1 j).1.1

theorem data_inner (h : BasisFor Ω D 0 S) (i j : ℕ) :
    ⟪data h i,data h j⟫ = ((S.μ j:ℂ)+1) * ⟪vec h i,vec h j⟫ := by
  have he := (h.1 j).2.2 _ (h.1 i).1
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero] at he
  rw [PiLp.inner_apply,Fintype.sum_option,add_mul,one_mul,add_comm]
  refine congrArg (· + ⟪vec h i,vec h j⟫) ?_
  rw [inner_pair,pair_congr (vec_ae h j) (vec_ae h i),← he]
  exact Finset.sum_congr rfl fun a _ => (inner_pair _ _).trans
    (pair_congr ((h.1 j).1.1.2.2 a).1.coeFn_toLp ((h.1 i).1.1.2.2 a).1.coeFn_toLp)

theorem graph_mass (h : BasisFor Ω D 0 S) (j : ℕ) : ‖data h j‖^2 = S.μ j+1 := by
  have hh := data_inner h j j
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,(orth h).1 j] at hh
  apply Complex.ofReal_injective
  simpa using hh

theorem graph_estimate (h : BasisFor Ω D 0 S) (v : Data Ω) (I : Finset ℕ) :
    ∑ j ∈ I, (‖⟪v,data h j⟫‖ / ‖data h j‖)^2 ≤ ‖v‖^2 := by
  have hn (j) : 0 < ‖data h j‖ := by
    nlinarith [norm_nonneg (data h j),graph_mass h j,(Riesz.normalized h j).2]
  let u := fun j => ((‖data h j‖:ℂ)⁻¹) • data h j
  have hu : Orthonormal ℂ u := by
    constructor
    · intro j
      unfold u
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hn j).le,
        inv_mul_cancel₀ (hn j).ne']
    intro i j hij
    unfold u
    rw [inner_smul_right,inner_smul_left,data_inner,(orth h).2 hij,mul_zero,mul_zero,mul_zero]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    (hu.sum_inner_products_le (s:=I) v)
  unfold u
  rw [norm_inner_symm _ v,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (hn j).le,div_eq_mul_inv,mul_comm]


end Weyl.Fringe
