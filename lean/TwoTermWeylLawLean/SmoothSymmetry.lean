module

public import TwoTermWeylLawLean.SpecGate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

/-! Symmetry of the ordinary real Fréchet derivatives at finite
smoothness. Adjacent transpositions reduce to symmetry of a Hessian. -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {n : ℕ}

theorem second_pair (hf : ContDiffAt ℝ (n+2 : ℕ) f x) (v : Fin (n+2) → E) :
    iteratedFDeriv ℝ (n+2) f x v =
      fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x (v 0) (Fin.tail v 0)
        (Fin.tail (Fin.tail v)) := by
  have hd : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) x :=
    hf.iteratedFDeriv_right (by push_cast; rw [add_comm])
  let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm
  have he := L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    ((hd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [iteratedFDeriv_succ_apply_left,iteratedFDeriv_succ_eq_comp_left]
  rw [show fderiv ℝ (L ∘ fderiv ℝ (iteratedFDeriv ℝ n f)) x = _ from he.fderiv]
  rfl

theorem swap_initial (hf : ContDiffAt ℝ (n+2 : ℕ) f x) (v : Fin (n+2) → E) :
    iteratedFDeriv ℝ (n+2) f x (v ∘ Equiv.swap 0 (Fin.succ 0)) =
      iteratedFDeriv ℝ (n+2) f x v := by
  have hd : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) x :=
    hf.iteratedFDeriv_right (by push_cast; rw [add_comm])
  have ht : Fin.tail (Fin.tail (v ∘ Equiv.swap 0 (Fin.succ 0))) = Fin.tail (Fin.tail v) := by
    funext i
    change v (Equiv.swap 0 (Fin.succ 0) i.succ.succ) = v i.succ.succ
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))]
  rw [second_pair hf,second_pair hf,ht,Function.comp_apply,Equiv.swap_apply_left]
  have h₀ : Fin.tail (v ∘ Equiv.swap 0 (Fin.succ 0)) 0 = v 0 :=
    congrArg v (Equiv.swap_apply_right _ _)
  rw [h₀,(hd.isSymmSndFDerivAt (by simp)).eq]
  rfl

theorem adjacent (hf : ContDiffAt ℝ (n+1 : ℕ) f x)
    (i : Fin n) (v : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+1) f x (v ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (n+1) f x v := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero]
      exact swap_initial hf v
    | succ i =>
      rw [Fin.castSucc_succ]
      have h₁ : ContDiffAt ℝ (n+1 : ℕ) f x := hf.of_le (by simp)
      have hd := hf.differentiableAt_iteratedFDeriv (m := n+1) (by exact_mod_cast Nat.lt_succ_self (n+1))
      have ht : Fin.tail (v ∘ Equiv.swap i.castSucc.succ i.succ.succ) =
          (Fin.tail v) ∘ Equiv.swap i.castSucc i.succ := by
        funext k
        exact congrArg v ((Fin.succ_injective _).map_swap _ _ k).symm
      have he : (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.tail v ∘ Equiv.swap i.castSucc i.succ))
          =ᶠ[𝓝 x] (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.tail v)) :=
        (h₁.eventually (by simp)).mono fun _ h => ih h i (Fin.tail v)
      rw [hd.iteratedFDeriv_succ_apply_left',hd.iteratedFDeriv_succ_apply_left',ht,
        he.fderiv_eq,Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]

theorem smooth_permute (hf : ContDiffAt ℝ n f x) (σ : Equiv.Perm (Fin n))
    (v : Fin n → E) : iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  cases n with
  | zero =>
    rw [iteratedFDeriv_zero_apply,iteratedFDeriv_zero_apply]
  | succ n =>
    have hs : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    induction hs using Submonoid.closure_induction generalizing v with
    | mem σ h =>
      obtain ⟨i,rfl⟩ := h
      exact adjacent hf i v
    | one => rfl
    | mul σ τ _ _ hσ hτ =>
      rw [Equiv.Perm.coe_mul,← Function.comp_assoc,hτ,hσ]

end Jet
end Weyl
