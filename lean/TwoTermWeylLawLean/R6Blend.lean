module
public import TwoTermWeylLawLean.R6Leading

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

variable {I : Finset ℕ} {w : V d → ℝ}

abbrev Coefs (I : Finset ℕ) := EuclideanSpace ℂ I

def blend (S : Spectrum d) (I : Finset ℕ) : Coefs I →ₗ[ℂ] Func d where
  toFun z := ∑ i : I, z i • (S.φ i).f
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.smul_sum,smul_smul]

def trial (S : Spectrum d) (I : Finset ℕ) (w : V d → ℝ) : Coefs I →ₗ[ℂ] Func d :=
  (LinearMap.mul ℂ (Func d) (fun x => (w x : ℂ))).comp (blend S I)

theorem trial_eval (S : Spectrum d) (z : Coefs I) (w : V d → ℝ) (x : V d) :
    trial S I w z x = w x * blend S I z x := rfl

theorem blend_eval (S : Spectrum d) (z : Coefs I) (x : V d) :
    blend S I z x = ∑ i : I, z i * (S.φ i).f x := by
  simp [blend,Finset.sum_apply]

theorem blend_lp (h : BasisFor Ω D σ S) (z : Coefs I) :
    MemLp (blend S I z) 2 (dx Ω) := by
  simp_rw [show blend S I z = fun x => ∑ i : I, z i * (S.φ i).f x from funext (blend_eval S z)]
  exact memLp_finsetSum _ fun i _ => (h.1 i).1.1.1.const_mul _

theorem blend_mass (h : BasisFor Ω D σ S) (z : Coefs I) : mass Ω (blend S I z) = ‖z‖^2 := by
  let v := fun i : I => vec h i
  have hv : Orthonormal ℂ v := (orth h).comp Subtype.val Subtype.val_injective
  let u := ∑ i : I, z i • v i
  have he : ⇑u =ᵐ[dx Ω] blend S I z := by
    refine (Lp.coeFn_finsetSum Finset.univ (fun i : I => z i • v i)).trans ?_
    filter_upwards [ae_all_iff.mpr (fun i : I => Lp.coeFn_smul (z i) (v i)),
      ae_all_iff.mpr (fun i : I => vec_ae h i)] with x hx hx'
    rw [Finset.sum_apply,blend_eval]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i,Pi.smul_apply,smul_eq_mul]; unfold v; rw [hx' i]
  rw [← Clamped.mass_eq he,PiLp.norm_sq_eq_of_L2]
  apply Complex.ofReal_injective
  have hh := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) u
  rw [← RCLike.ofReal_pow] at hh
  refine hh.symm.trans ?_
  unfold u
  rw [sum_inner,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_smul_left,hv.inner_right_sum (fun j => z j) hi,Complex.conj_mul',Complex.ofReal_pow]

theorem blend_bessel {n : ℕ} {v : Fin n → Coefs I} (hv : Orthonormal ℂ v)
    (S : Spectrum d) (x : V d) :
    ∑ j, ‖blend S I (v j) x‖^2 ≤ ∑ i ∈ I, ‖(S.φ i).f x‖^2 := by
  let y : Coefs I := WithLp.toLp 2 fun i => conj ((S.φ i).f x)
  have he (j) : ⟪y,v j⟫ = blend S I (v j) x := by
    simp [PiLp.inner_apply,y,blend_eval]
  have hh := hv.sum_inner_products_le (s:=Finset.univ) y
  simp_rw [norm_inner_symm (𝕜:=ℂ) (v _) y,he] at hh
  rw [PiLp.norm_sq_eq_of_L2] at hh
  rw [← Finset.sum_coe_sort I (fun i => ‖(S.φ i).f x‖^2)]
  simpa [y] using hh

end Weyl.Packets
