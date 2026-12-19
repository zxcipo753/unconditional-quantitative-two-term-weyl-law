module
public import TwoTermWeylLawLean.R9Ivrii.CollisionForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## The section form has no radical at transverse states

The derivative of a full chart fills both tangent constraints. For a
variation (a,b) choose (-b + αv, a − βn) with α and β restoring those
constraints. Its pairing with (a,b) is the sum of two squared norms. -/

public section
noncomputable section
open Filter Set InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d m : ℕ} {Ω : Set (E d)} {U : Set (E m)} {p : E m → State d} {x : E m}

theorem Patch.derivative_injective (hp : Patch ∞ U p) (hx : x ∈ U) :
    Function.Injective (fderiv ℝ p x) := by
  obtain ⟨a,ha,hc⟩ := hp.2.2
  obtain ⟨W,hw,hW⟩ := hc x hx
  have he : a ∘ p =ᶠ[𝓝 x] id := (hp.1.eventually_mem hx).mono fun _ h => ha h
  have hd := (hW.contDiffAt hw).differentiableAt (by simp)
  have hdp := (hp.2.1.contDiffAt (hp.1.mem_nhds hx)).differentiableAt (by simp)
  have ht := (hd.hasFDerivAt.comp x hdp.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq he)
  exact Function.LeftInverse.injective (g := fderiv ℝ a (p x)) (fun u => DFunLike.congr_fun ht u)

theorem Patch.pair_injective (hp : Patch ∞ U p) (hx : x ∈ U) :
    Function.Injective ((fderiv ℝ (pos ∘ p) x).prod (fderiv ℝ (vel ∘ p) x)) := by
  have hd := (hp.2.1.contDiffAt (hp.1.mem_nhds hx)).differentiableAt (by simp)
  have hf : fderiv ℝ (pos ∘ p) x = (Ball.location d).comp (fderiv ℝ p x) :=
    ((Ball.location d).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have hg : fderiv ℝ (vel ∘ p) x = (Ball.direction d).comp (fderiv ℝ p x) :=
    ((Ball.direction d).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hf,hg]
  intro a b he
  exact hp.derivative_injective hx ((WithLp.prodContinuousLinearEquiv 2 ℝ (E d) (E d)).injective he)

theorem tangent_pair_onto {n v : E d} (hn : ‖n‖ = 1) (hv : ‖v‖ = 1)
    {D G : E m →L[ℝ] E d} (hk : m = 2*d-2) (hj : Function.Injective (D.prod G))
    (ha : ∀ u, ⟪n,D u⟫ = 0) (hb : ∀ u, ⟪v,G u⟫ = 0)
    {a b : E d} (ha' : ⟪n,a⟫ = 0) (hb' : ⟪v,b⟫ = 0) :
    ∃ u, D u = a ∧ G u = b := by
  let P : E d × E d →L[ℝ] ℝ × ℝ :=
    ((toDual ℝ (E d) n).comp (ContinuousLinearMap.fst ℝ (E d) (E d))).prod
      ((toDual ℝ (E d) v).comp (ContinuousLinearMap.snd ℝ (E d) (E d)))
  have hs : Function.Surjective P := by
    rintro ⟨r,s⟩
    refine ⟨(r • n,s • v),?_⟩
    change (⟪n,r • n⟫,⟪v,s • v⟫) = (r,s)
    simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,hn,hv,one_pow,mul_one]
  let J := (D.prod G).toLinearMap
  have he : LinearMap.range J = P.ker := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨u,rfl⟩
      exact Prod.ext (ha u) (hb u)
    · rw [LinearMap.finrank_range_of_inj (show Function.Injective J from hj),kernel_rank hs,
        Module.finrank_prod,Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin]
      simp only [finrank_euclideanSpace_fin]
      omega
  have hm : (a,b) ∈ P.ker := Prod.ext ha' hb'
  obtain ⟨u,hu⟩ := (show (a,b) ∈ LinearMap.range J from he.symm ▸ hm)
  exact ⟨u,congrArg Prod.fst hu,congrArg Prod.snd hu⟩

theorem sectionForm_nondegenerate (h : Domain ∞ Ω) (hk : m = 2*d-2)
    (hp : Patch ∞ U p) (hm : MapsTo p U (boundaryUnit Ω)) (hx : x ∈ U)
    (hz : p x ∈ sectionSpace Ω) : (sectionForm p x).Nondegenerate := by
  let n := normal Ω (pos (p x))
  let v := vel (p x)
  let D := fderiv ℝ (pos ∘ p) x
  let G := fderiv ℝ (vel ∘ p) x
  have hn : ‖n‖ = 1 := h.normal_unit hz.1
  have hv : ‖v‖ = 1 := hz.2.1
  have ht : 0 < ⟪n,v⟫ := hz.2.2
  have hd := (hp.2.1.contDiffAt (hp.1.mem_nhds hx)).differentiableAt (by simp)
  have he := (hp.1.eventually_mem hx).mono (fun _ hy => hm hy)
  have ha (u : E m) : ⟪n,D u⟫ = 0 := by
    rw [real_inner_comm]
    exact boundary_derivative h ((pos_smooth.differentiable (by simp)).differentiableAt.comp x hd)
      (he.mono fun _ hy => hy.1) u
  have hb (u : E m) : ⟪v,G u⟫ = 0 := unit_derivative
    ((vel_smooth.differentiable (by simp)).differentiableAt.comp x hd)
    (he.mono fun _ hy => hy.2) u
  have hl : (sectionForm p x).SeparatingLeft := by
    intro u hu
    let α := ⟪n,G u⟫ / ⟪n,v⟫
    let β := ⟪v,D u⟫ / ⟪n,v⟫
    obtain ⟨w,hw,hw'⟩ := tangent_pair_onto hn hv hk (hp.pair_injective hx) ha hb
      (a := α • v - G u) (b := D u - β • n)
      (by rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ ht.ne',sub_self])
      (by rw [inner_sub_right,real_inner_smul_right,real_inner_comm n v,
        div_mul_cancel₀ _ ht.ne',sub_self])
    specialize hu w
    change ⟪D u,G w⟫ - ⟪D w,G u⟫ = 0 at hu
    change D w = _ at hw
    change G w = _ at hw'
    rw [hw,hw',inner_sub_right,real_inner_smul_right,inner_sub_left,
      real_inner_smul_left,real_inner_comm n (D u),ha,hb,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hu
    have h1 : D u = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖G u‖])
    have h2 : G u = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖D u‖])
    apply hp.pair_injective hx
    rw [map_zero]
    exact Prod.ext h1 h2
  refine ⟨hl,fun a ha => hl a fun b => ?_⟩
  have hba := ha b
  rw [sectionForm_apply,phaseForm] at hba ⊢
  exact sub_eq_zero.mpr (sub_eq_zero.mp hba).symm

end Ivrii
