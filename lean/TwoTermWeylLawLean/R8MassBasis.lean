module
public import TwoTermWeylLawLean.R6Plate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

open Classical in
def ambient (Ω : Set (V d)) (f : Func d) : Space Ω :=
  if h : MemLp f 2 (dx Ω) then h.toLp f else 0

theorem ambient_ae (hΩ : Domain Ω) (hf : ContDiff ℝ ∞ f) :
    ⇑(ambient Ω f) =ᵐ[dx Ω] f := by
  have h := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hf.continuous
  rw [ambient,dite_eq_left h]
  exact h.coeFn_toLp

/-- Choose representatives from the original trial space. Only the
bulk norm needs to be positive definite on this space. -/
theorem mass_basis {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (hΩ : Domain Ω) (L : E →ₗ[ℂ] Func d) (hs : ∀ z, ContDiff ℝ ∞ (L z))
    (hp : ∀ z, z ≠ 0 → 0 < mass Ω (L z)) :
    ∃ z : Fin (finrank ℂ E) → E, (∀ i, z i ≠ 0) ∧
      Orthonormal ℂ (fun i => ambient Ω (L (z i))) := by
  have he (z) := ambient_ae hΩ (hs z)
  let T : E →ₗ[ℂ] Space Ω :=
    { toFun := fun z => ambient Ω (L z)
      map_add' := by
        intro x y
        apply Lp.ext
        refine (he (x+y)).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        rw [map_add]
        exact (he x).symm.add (he y).symm
      map_smul' := by
        intro c x
        apply Lp.ext
        refine (he (c • x)).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
        rw [map_smul]
        exact (he x).symm.const_smul _ }
  have ht : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    by_contra hn
    have hh : ‖T z‖^2 = mass Ω (L z) := Clamped.mass_eq (he z)
    rw [hz,norm_zero,zero_pow (by decide)] at hh
    exact (hp z hn).ne hh
  let e := LinearEquiv.ofInjective T ht
  let b := stdOrthonormalBasis ℂ T.range
  have h : finrank ℂ E = finrank ℂ T.range := e.finrank_eq
  let v := b.reindex (finCongr h.symm)
  refine ⟨fun i => e.symm (v i),fun i hi => v.orthonormal.ne_zero i
    (e.symm.injective (hi.trans (map_zero _).symm)),?_⟩
  have hv (i) : ambient Ω (L (e.symm (v i))) = (v i).val :=
    congrArg Subtype.val (e.apply_symm_apply (v i))
  simp_rw [hv]
  exact v.orthonormal

end Weyl.Packets
