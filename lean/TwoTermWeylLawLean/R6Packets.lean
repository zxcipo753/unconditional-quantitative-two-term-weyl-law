module
public import TwoTermWeylLawLean.R5ClampCoeff

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

def vec (h : BasisFor Ω D σ S) (i : ℕ) := fieldL2 (h.1 i).1.1

theorem vec_ae (h : BasisFor Ω D σ S) (i : ℕ) :
    ⇑(vec h i) =ᵐ[dx Ω] (S.φ i).f := (h.1 i).1.1.1.coeFn_toLp

theorem interior (hΩ : Domain Ω) (h : BasisFor Ω D σ S) (i : ℕ) :
    InteriorEquation Ω (S.μ i) (vec h i) := by
  have hu := (h.1 i).1.1
  let u : bulk Ω := ⟨liftData hu,⟨⟨_,mem_traceGraph hΩ hu⟩,rfl⟩⟩
  apply bulk_helmholtz (u:=u) hΩ
  intro v hv
  have hz := hv.2
  rw [show (area Ω).restrict (frontier Ω) = area Ω by
    unfold area
    rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset Subset.rfl]] at hz
  have he := (h.1 i).2.2 v ⟨hv.1,ae_restrict_of_ae hz⟩
  rw [integral_eq_zero_of_ae (by
    filter_upwards [ae_restrict_of_ae hz] with x hx
    simp [hx]),add_zero] at he
  have hvv : ⇑(inc Ω u) =ᵐ[dx Ω] (S.φ i).f := vec_ae h i
  rw [pair_congr hvv EventuallyEq.rfl,← he]
  exact Finset.sum_congr rfl fun j _ =>
    pair_congr (hu.2.2 j).1.coeFn_toLp EventuallyEq.rfl

theorem orth (h : BasisFor Ω D σ S) : Orthonormal ℂ (vec h) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [vec,vec,field_inner,h.2.1]
  simp only [eq_comm]

theorem parseval (h : BasisFor Ω D σ S) (x : Space Ω) :
    HasSum (fun i => ‖⟪x,vec h i⟫‖^2) (‖x‖^2) := by
  have ht : (Submodule.span ℂ (range (vec h)))ᗮ = ⊥ := by
    refine bot_unique fun y hy => (Submodule.mem_bot _).mpr ?_
    apply Lp.ext
    refine EventuallyEq.trans (h.2.2.1 y (Lp.memLp y) ?_) (Lp.coeFn_zero _ _ _).symm
    intro i
    have hh : ⟪vec h i,y⟫ = 0 :=
      (Submodule.span ℂ (range (vec h))).inner_right_of_mem_orthogonal
        (Submodule.subset_span (mem_range_self i)) hy
    rw [inner_pair] at hh
    exact (pair_congr EventuallyEq.rfl (vec_ae h i).symm).trans hh
  have hh := (HilbertBasis.mkOfOrthogonalEqBot (orth h) ht).hasSum_norm_inner_sq x
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at hh
  simpa only [norm_inner_symm (𝕜:=ℂ) (vec h _) x] using hh

theorem packet_sum (hΩ : Domain Ω) (h : BasisFor Ω D σ S)
    (hp : ContDiff ℝ ∞ φ) (ξ : V d) :
    HasSum (fun i => ‖locF (vec h i) φ ξ‖^2) (mass Ω φ) := by
  have hm : MemLp (φ * phase ξ) 2 (dx Ω) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (hp.mul (phase_smooth ξ)).continuous
  have hh := parseval h (test Ω (φ * phase ξ))

  have he : ‖test Ω (φ * phase ξ)‖^2 = mass Ω φ := by
    rw [← L2_sq,test,dite_eq_left hm]
    apply integral_congr_ae
    filter_upwards [hm.star.coeFn_toLp] with x hx
    rw [hx]
    simp [phase]
  rw [he] at hh
  refine hh.congr_fun fun i => ?_
  rw [test_eq hm]
  rfl

end Weyl.Packets
