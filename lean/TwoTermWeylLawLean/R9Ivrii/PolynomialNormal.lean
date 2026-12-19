module
public import TwoTermWeylLawLean.R9Ivrii.SeriesBounce
public import TwoTermWeylLawLean.R9Ivrii.QuadricIncidence

/-! ## Tangent planes of general polynomial contacts in a full formal path -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal.NullArc

variable {n q i : ℕ} {P : Path n} {F : MvPolynomial (Axis n) ℝ}

def RegularMark (p : V n) : Prop :=
  ∃ F : MvPolynomial (Axis n) ℝ, NonCircular F ∧ aeval p F = 0 ∧ gradient F p ≠ 0

theorem vary_polynomial (w : Weights n) (p : V n) (F : MvPolynomial (Axis n) ℝ) :
    vary w (aeval p F) = gradient F p ⬝ᵥ variation w p := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C,vary_real]
    simp [gradient,dotProduct]
  | add f g hf hg =>
    rw [map_add,map_add,hf,hg,← add_dotProduct]
    congr 1
    funext j
    simp [gradient]
  | mul_X f i hf =>
    have he : gradient (f * X i) p =
        p i • gradient f p + aeval p f • Pi.single i (1 : R n) := by
      funext j
      simp only [gradient,pderiv_mul,pderiv_X,map_add,map_mul,aeval_X,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      simp [eq_comm,mul_comm]
    rw [he,add_dotProduct,smul_dotProduct,smul_dotProduct,single_dotProduct,
      one_mul,map_mul,aeval_X,Derivation.leibniz,hf,add_comm]
    rfl

theorem gradient_normal (h : Valid q P) (hi : i < q)
    (hz : aeval (P.p (i+1)) F = 0) (hg : gradient F (P.p (i+1)) ≠ 0) :
    ∃ k : R n, k ≠ 0 ∧ gradient F (P.p (i+1)) =
      k • (P.graph i).normal (P.p (i+1)) := by
  let p := P.p (i+1)
  let G := P.graph i
  let N := G.normal p
  have hk : N (G.axes none) = 1 := by simp [N,Graph.normal]
  have hf : Full p (P.u i) := by
    unfold p
    rw [h.line i hi]
    exact (h.full_at i hi.le).shift _
  have ht : ∀ X : V n, N ⬝ᵥ X = 0 → gradient F p ⬝ᵥ X = 0 := by
    intro X hx
    obtain ⟨w,hw,_⟩ := lift_motion hf (h.unit i hi.le) (h.incidence i hi)
      (h.transverse i hi) hx (Y := 0) (dotProduct_zero _)
    rw [← hw,← vary_polynomial,hz,map_zero]
  obtain ⟨k,hk',he⟩ := tangent_proportional hk hg ht
  exact ⟨k,hk',funext he⟩

theorem gradient_bounce (h : Valid q P) (hi : i < q)
    (hz : aeval (P.p (i+1)) F = 0) (hg : gradient F (P.p (i+1)) ≠ 0) :
    let w := gradient F (P.p (i+1))
    w ⬝ᵥ w ≠ 0 ∧ bounce w (P.u i) = (w ⬝ᵥ w) • P.u (i+1) := by
  intro w
  obtain ⟨k,hk,he⟩ := gradient_normal h hi hz hg
  let N := (P.graph i).normal (P.p (i+1))
  have hb : bounce N (P.u i) = (N ⬝ᵥ N) • P.u (i+1) := by
    have ht : (N ⬝ᵥ N) • (P.u i - P.u (i+1)) = (2 * (P.u i ⬝ᵥ N)) • N := h.reflection i hi
    rw [bounce,dotProduct_comm N (P.u i),← ht,smul_sub,sub_sub_cancel]
  rw [show w = k • N from he,bounce_scale,hb,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two,mul_smul]
  exact ⟨mul_ne_zero (pow_ne_zero _ hk) (normal_sq_ne h hi),rfl⟩

end Ivrii.Formal.NullArc
