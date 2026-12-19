module

public import TwoTermWeylLawLean.Upgrade58.SpectralProjection

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

theorem bulk_multiplier {σ : Func d} (hσ : MemLp σ ⊤ (dx Ω)) :
    ∃ T : Space Ω →L[ℂ] Space Ω, ‖T‖ ≤ lpNorm σ ⊤ (dx Ω) ∧
      ∀ x : Space Ω, ⇑(T x) =ᵐ[dx Ω] fun y => (σ y : ℂ) * x y := by
  let M := lpNorm σ ⊤ (dx Ω)
  let f := fun (x : Space Ω) y => (σ y : ℂ) * x y
  have h (x : Space Ω) : ∀ᵐ y ∂dx Ω, ‖f x y‖ ≤ M * ‖x y‖ := by
    filter_upwards [ae_le_lpNorm_exponent_top hσ] with y hy
    rw [show f x y = (σ y : ℂ) * x y from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hi (x : Space Ω) : MemLp (f x) 2 (dx Ω) :=
    MemLp.of_le_mul (Lp.memLp x)
      (hσ.aestronglyMeasurable.mul (Lp.memLp x).aestronglyMeasurable) (h x)
  let t := fun x => (hi x).toLp (f x)
  have ht (x) : ⇑(t x) =ᵐ[dx Ω] f x := (hi x).coeFn_toLp
  let A : Space Ω →ₗ[ℂ] Space Ω :=
    { toFun := t
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [ht (x+y),Lp.coeFn_add x y,Lp.coeFn_add (t x) (t y),ht x,ht y]
          with z ha hb hc hd he
        rw [ha,hc,Pi.add_apply,hd,he]
        simp only [f,hb,Pi.add_apply,mul_add]
      map_smul' := by
        intro a x
        apply Lp.ext
        change ⇑(t (a • x)) =ᵐ[dx Ω] ⇑(a • t x)
        filter_upwards [ht (a • x),Lp.coeFn_smul a x,Lp.coeFn_smul a (t x),ht x]
          with z ha hb hc hd
        rw [ha,hc,Pi.smul_apply,hd]
        simp [f,hb,mul_left_comm] }
  have hA (x) : ‖A x‖ ≤ M * ‖x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht x,h x] with y hy hy'
    exact (congrArg norm hy).le.trans hy'
  let T := A.mkContinuous M hA
  have he (x : Space Ω) : ⇑(T x) =ᵐ[dx Ω] f x := ht x
  exact ⟨T,T.opNorm_le_bound lpNorm_nonneg hA,he⟩
variable {ψ : Func d} {K : Submodule ℂ (Space Ω)} [FiniteDimensional ℂ K]
  {c : Cut} {r : ℝ} {hS : Realization Ω D T S} {hR : Realization Ω D U R}

def compressed (K : Submodule ℂ (Space Ω)) [FiniteDimensional ℂ K]
    (A : Space Ω →L[ℂ] Space Ω) : K →ₗ[ℂ] K :=
  K.orthogonalProjectionOnto.toLinearMap.comp (A.toLinearMap.comp K.subtype)

theorem compressed_weight {A : Space Ω →L[ℂ] Space Ω}
    (ha : ∀ x : Space Ω, ⇑(A x) =ᵐ[dx Ω] fun y => ψ y * x y)
    (hk : range (lowVectors hS c r) ⊆ K) :
    LinearMap.trace ℂ K (compressed K A ∘ₗ projector (inside hk)) =
      ∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω := by
  let f := fun i y => ψ y * ((‖(S.φ i).f y‖^2 : ℝ) : ℂ)
  have he (i) : (fun y => A (modeVector hS i) y * conj (modeVector hS i y)) =ᵐ[dx Ω] f i := by
    have hv : ⇑(modeVector hS i) =ᵐ[dx Ω] (S.φ i).f := (hS.1 i).1.choose.1.1.coeFn_toLp
    filter_upwards [ha (modeVector hS i),hv] with y hy hy'
    rw [hy,hy',mul_assoc,Complex.mul_conj,← Complex.sq_norm]
  have hf (i) : Integrable (f i) (dx Ω) :=
    ((Lp.memLp (A (modeVector hS i))).integrable_mul (Lp.memLp (modeVector hS i)).star).congr (he i)
  have hdiag (y) : ψ y * (diagonal S c r y : ℂ) = ∑ i ∈ lowSet hS c r, f i y := by
    simp only [diagonal_finite c r y (hS.finite c r),Complex.ofReal_sum,Finset.mul_sum,f,lowSet]
  rw [weighted_projection]
  simp_rw [hdiag]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  refine Finset.sum_bij (fun i _ => i.val) (fun i _ => i.property)
    (fun _ _ _ _ heq => Subtype.ext heq) (fun i hi => ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩) ?_
  intro i _
  change ⟪inside hk i,K.orthogonalProjectionOnto (A (modeVector hS i.val))⟫ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change ⟪modeVector hS i.val,A (modeVector hS i.val)⟫ = _
  rw [inner_pair]
  exact integral_congr_ae (he i.val)

/-- The ambient weighted traces are integrals of the native diagonals.
The two projectors may be compressed onto any finite common space. -/
theorem weighted_difference (hψ : MemLp ψ ⊤ (dx Ω))
    (hk : range (lowVectors hS c r) ⊆ K) (hl : range (lowVectors hR c r) ⊆ K) :
    ‖(∫ y, ψ y * (diagonal R c r y : ℂ) ∂dx Ω) -
      (∫ y, ψ y * (diagonal S c r y : ℂ) ∂dx Ω)‖ ≤
      lpNorm ψ ⊤ (dx Ω) * traceNorm (projector (inside hl) - projector (inside hk)) := by
  obtain ⟨A,hA,ha⟩ := bulk_multiplier hψ
  rw [← compressed_weight ha hl,← compressed_weight ha hk,← map_sub,← LinearMap.comp_sub]
  refine norm_trace_comp_le_op_mul_traceNorm _ _ lpNorm_nonneg (fun x => ?_)
  exact (K.norm_orthogonalProjectionOnto_apply_le (A x.val)).trans
    ((A.le_opNorm x.val).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))

end Weyl.Upgrade58.NonlocalRobinTraceNorm
