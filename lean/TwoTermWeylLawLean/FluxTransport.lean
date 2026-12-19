module
public import TwoTermWeylLawLean.FluxAxis
public import TwoTermWeylLawLean.FluxRotation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

namespace Flux
open scoped RealInnerProductSpace

def Along (Ω : Set (V d)) (e : V d) (f : Func d) (P Q : ℝ) : Prop :=
  0 ≤ P ∧ 0 ≤ Q ∧ ∀ φ : Func d, ContDiff ℝ ∞ φ →
    ‖∫ x, f x * φ x * (⟪normal Ω x,e⟫:ℂ) ∂area Ω‖^2 ≤
      2 * (P * ‖test Ω φ‖^2 + Q * ‖test Ω (fun x => fderiv ℝ φ x e)‖^2)

variable (R : V d ≃ₗᵢ[ℝ] V d)

theorem rotate_test (hΩ : Domain Ω) {φ : Func d} (hφ : Continuous φ) :
    ‖test Ω φ‖^2 = ‖test (R ⁻¹' Ω) (φ ∘ R)‖^2 := by
  have h := rotate_domain R hΩ
  rw [test_norm (bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 hφ),
    test_norm (bounded_memLp h.2.2.1 h.2.2.2.1 (hφ.comp R.continuous))]
  exact ((rotate_dx R (Ω:=Ω)).integral_comp (emb R) (fun x => ‖φ x‖^2)).symm

theorem transport (hΩ : Domain Ω) {i : Fin d} {f : Func d} {P Q : ℝ}
    (hf : Along Ω (R (axis i)) f P Q) :
    DataAt (R ⁻¹' Ω) i (f ∘ R) P Q := by
  refine ⟨hf.1,hf.2.1,fun φ hφ => ?_⟩
  let ψ := φ ∘ R.symm
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp R.symm.contDiff
  have he : ψ ∘ R = φ := funext fun x => by simp [ψ]
  have hd : (fun x => fderiv ℝ ψ x (R (axis i))) ∘ R = partialAt i φ := by
    funext x
    have hh := fderiv_comp x (hψ.differentiable (by simp) (R x)) R.differentiableAt
    rw [he,R.hasFDerivAt.fderiv] at hh
    rw [partialAt,hh]
    rfl
  have h := hf.2.2 ψ hψ
  rw [rotate_test R hΩ hψ.continuous,he,rotate_test R hΩ
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const),hd] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  rw [← (rotate_area R (Ω:=Ω)).integral_comp (emb R)]
  apply integral_congr_ae
  filter_upwards [wall_ae (R ⁻¹' Ω)] with x hx
  rw [weight,rotate_normal R hΩ hx,show ψ (R x) = φ x from congrFun he x]
  rfl

theorem local_along (hΩ : Domain Ω) {y e : V d} (hy : y ∈ frontier Ω)
    (he : ‖e‖ = 1) (hn : ⟪normal Ω y,e⟫ ≠ 0) :
    ∃ U ∈ 𝓝[frontier Ω] y, ∃ C : ℝ, 0 < C ∧ ∀ (w : Func d) (P Q : ℝ),
      MemLp w 2 (area Ω) → Along Ω e w P Q → ∀ t : ℝ, 1 ≤ t →
      (∫ x in U, ‖w x‖^2 ∂area Ω) ≤ C * (P/t + t*Q) := by
  cases d with
  | zero => have := hΩ.1; omega
  | succ n =>
    let i : Fin (n+1) := 0
    let O := (ℝ ∙ (axis i - e))ᗮ.reflection
    have ho : O (axis i) = e := Submodule.reflection_sub (by simp [axis,he])
    have hy' : O.symm y ∈ frontier (O ⁻¹' Ω) := by rw [← rotate_wall]; simpa using hy
    have hne : normal (O ⁻¹' Ω) (O.symm y) i ≠ 0 := by
      rw [rotate_normal O hΩ hy',ho,O.apply_symm_apply]
      exact hn
    obtain ⟨W,hw,C,hC,h⟩ := axis_local (rotate_domain O hΩ) hy' hne
    refine ⟨O '' W,?_,C,hC,fun w P Q hm hf t ht => ?_⟩
    · have ht : ContinuousWithinAt O.symm (frontier Ω) y := O.symm.continuous.continuousWithinAt
      have hs : MapsTo O.symm (frontier Ω) (frontier (O ⁻¹' Ω)) := by
        intro x hx
        rw [← rotate_wall]; simpa using hx
      exact mem_of_superset ((ht.tendsto_nhdsWithin hs) hw)
        (fun x hx => ⟨O.symm x,hx,O.apply_symm_apply x⟩)
    · have hw' := (rotate_area O (Ω:=Ω)).restrict_image_emb (emb O) W
      rw [← hw'.integral_comp (emb O)]
      rw [← ho] at hf
      exact h _ _ _ (hm.comp_measurePreserving (rotate_area O)) (transport O hΩ hf) t ht

end Flux

end Weyl.Strain
