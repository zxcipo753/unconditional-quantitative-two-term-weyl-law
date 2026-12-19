module

public import TwoTermWeylLawLean.RobinSpace
public import TwoTermWeylLawLean.FormBasis

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Boundary
open Dirichlet Upgrade58.NonlocalRobinTraceNorm ContinuousLinearMap

variable {d : ℕ} {Ω D : Set (V d)} {G : bulk Ω →L[ℂ] SpaceY Ω}

def entry (G : bulk Ω →L[ℂ] SpaceY Ω) (D : Set (V d)) :
    mixedSpace G D →L[ℂ] Space Ω := (inc Ω).comp (toBulk G D)

def wallMap (G : bulk Ω →L[ℂ] SpaceY Ω) (D : Set (V d)) :
    mixedSpace G D →L[ℂ] SpaceY Ω := G.comp (toBulk G D)

def insertField (hΩ : Domain Ω) (hg : IsTrace Ω G) {v : Field d} (hv : Essential Ω D v) :
    mixedSpace G D := by
  refine ⟨liftData hv.1,embedField hΩ hv.1,?_,rfl⟩
  change ∀ᵐ y ∂(area Ω).restrict D, G (embedField hΩ hv.1) y = 0
  rw [hg.field hΩ hv.1]
  filter_upwards [ae_restrict_of_ae hv.1.2.1.coeFn_toLp,hv.2] with x hx hy
  exact hx.trans hy

theorem entry_total (hΩ : Domain Ω) (hg : IsTrace Ω G) {x : Space Ω}
    (h : ∀ u : mixedSpace G D, ⟪entry G D u,x⟫ = 0) : x = 0 := by
  apply incl_total hΩ
  intro v
  have hv : (v.val,0) ∈ traceGraph Ω := by
    intro i φ hφ
    exact (v.property i φ hφ).trans (inner_zero_right _).symm
  let w : bulk Ω := ⟨v.val,⟨⟨_,hv⟩,rfl⟩⟩
  let z : traceGraph Ω := ⟨_,hg w⟩ - ⟨_,hv⟩
  have hz : z.val.1 none = 0 := sub_self (v.val none)
  have ht : G w = 0 := sub_eq_zero.mp (zero_trace hΩ hz)
  have hw : w ∈ essentialSubspace G D := by
    change ∀ᵐ y ∂(area Ω).restrict D, G w y = 0
    rw [ht]; exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)
  exact h ⟨w.val,w,hw,rfl⟩

theorem mixed_complete (hΩ : Domain Ω) (G : bulk Ω →L[ℂ] SpaceY Ω) (D : Set (V d)) :
    CompleteSpace (mixedSpace G D) := by
  exact (mixed_closed hΩ G D).completeSpace_coe

def MixedForm (G : bulk Ω →L[ℂ] SpaceY Ω) (D : Set (V d)) (T : Operator Ω)
    (a : ℝ) (A : mixedSpace G D →L[ℂ] mixedSpace G D) : Prop :=
  ∀ x y, ⟪x,A y⟫ = ⟪x,y⟫ + ⟪wallMap G D x,T (wallMap G D y)⟫ +
    ((a-1:ℝ) : ℂ) * ⟪entry G D x,entry G D y⟫

theorem shifted_operator {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : H →L[ℂ] Space Ω) (Q : H →L[ℂ] SpaceY Ω)
    (T : Operator Ω) (ht : T.IsSymmetric) (C : ℝ)
    (h : ∀ x, ‖Q x‖^2 ≤ C * ‖x‖ * ‖J x‖) :
    ∃ (a : ℝ) (A : H →L[ℂ] H), (∀ x y, ⟪x,A y⟫ = ⟪x,y⟫ + ⟪Q x,T (Q y)⟫ +
      ((a-1:ℝ) : ℂ) * ⟪J x,J y⟫) ∧
      (∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) ∧ ∀ x, ‖x‖^2 ≤ 2 * ⟪x,A x⟫.re := by
  let a := (‖T‖ * C)^2 + 1
  let A := ContinuousLinearMap.id ℂ H +
    Q.adjoint.comp (T.comp Q) + (((a-1:ℝ):ℂ)) • J.adjoint.comp J
  have he : ∀ x y, ⟪x,A y⟫ = ⟪x,y⟫ + ⟪Q x,T (Q y)⟫ +
      ((a-1:ℝ) : ℂ) * ⟪J x,J y⟫ := by
    intro x y
    change ⟪x,y + Q.adjoint (T (Q y)) + ((a-1:ℝ):ℂ) • J.adjoint (J y)⟫ = _
    rw [inner_add_right,inner_add_right,inner_smul_right,adjoint_inner_right,adjoint_inner_right]
  refine ⟨a,A,he,?_,?_⟩
  · intro x y
    have ht' (u v) : ⟪T u,v⟫ = ⟪u,T v⟫ := ht u v
    change ⟪A x,y⟫ = ⟪x,A y⟫
    rw [← inner_conj_symm,he,he]
    simp only [map_add,map_mul,Complex.conj_ofReal,inner_conj_symm,ht']
  intro x
  have hb : ‖Q x‖^2 ≤ C * ‖x‖ * ‖J x‖ := h x
  have hl : -⟪Q x,T (Q x)⟫.re ≤ ‖T‖ * C * ‖x‖ * ‖J x‖ := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans ?_))
    refine (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans ?_
    rw [mul_left_comm,← sq,mul_assoc (‖T‖ * C),mul_assoc ‖T‖,← mul_assoc C]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  rw [he,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow,← RCLike.ofReal_pow]
  change ‖x‖^2 ≤ 2 * (((‖x‖^2:ℝ):ℂ) + ⟪Q x,T (Q x)⟫ +
    ((a-1:ℝ):ℂ) * ((‖J x‖^2:ℝ):ℂ)).re
  rw [← Complex.ofReal_mul,Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]
  unfold a
  nlinarith [sq_nonneg (‖x‖ - ‖T‖ * C * ‖J x‖),sq_nonneg (‖T‖ * C * ‖J x‖)]

theorem mixed_form (hΩ : Domain Ω) (hg : IsTrace Ω G) (D : Set (V d))
    (T : Operator Ω) (ht : T.IsSymmetric) :
    ∃ (a : ℝ) (A : mixedSpace G D →L[ℂ] mixedSpace G D), MixedForm G D T a A ∧
      (∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫) ∧ ∀ x, ‖x‖^2 ≤ 2 * ⟪x,A x⟫.re := by
  have := mixed_complete hΩ G D
  obtain ⟨C,_,h⟩ := multiplicative_trace hΩ
  have hq (x : mixedSpace G D) : ‖wallMap G D x‖^2 ≤ C * ‖x‖ * ‖entry G D x‖ := h ⟨_,hg (toBulk G D x)⟩
  obtain ⟨a,A,ha,hA,hc⟩ := shifted_operator (H := mixedSpace G D) (entry G D) (wallMap G D) T ht C hq
  exact ⟨a,A,ha,hA,hc⟩

end Weyl.Boundary
