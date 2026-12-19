module
public import TwoTermWeylLawLean.R9Ivrii.ResidualRelations

/-! ## Every finite residual branch compatible with the marked position is transverse -/

public section
noncomputable section
open MvPolynomial Set
namespace Ivrii.Formal.NullArc

variable {I K L : Type} [Field K] [Field L] [Algebra ℝ K] [Algebra ℝ L]
    {p : I → L} {z : I → K}

theorem Specializes.real (h : Specializes p z) (h' : Specializes z p)
    (hr : ∀ x : L, x ^ 2 ≠ -1) (x : coords z) : x ^ 2 ≠ -1 := by
  intro he
  have hx : (x : K) ^ 2 = -1 := congrArg Subtype.val he
  obtain ⟨r,hr',s,hs,heq⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (show (x : K) ∈ IntermediateField.adjoin ℝ (range z) from x.2)
  rw [Algebra.adjoin_range_eq_range_aeval] at hr' hs
  obtain ⟨P,rfl⟩ := hr'
  obtain ⟨Q,rfl⟩ := hs
  rw [heq,div_pow] at hx
  change aeval z P ^ 2 / aeval z Q ^ 2 = -1 at hx
  have hq : aeval z Q ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide),div_zero] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  have hq' : aeval p Q ≠ 0 := fun he' => hq (h _ he')
  apply hr (aeval p P / aeval p Q)
  rw [div_pow,div_eq_iff (pow_ne_zero 2 hq'),← sub_eq_zero]
  have hh := h' (P^2 - -1 * Q^2) (by
    rw [map_sub,map_mul,map_neg,map_one,map_pow,map_pow,sub_eq_zero]
    exact (div_eq_iff (pow_ne_zero 2 hq)).mp hx)
  simpa only [map_sub,map_mul,map_neg,map_one,map_pow] using hh

variable {n : ℕ} {q : Axis n → L} {x : Axis n → K} {a : Fin n → K}
    {P : MvPolynomial (Axis n) ℝ} {e : Axes n}

theorem residual_transverse (hnn : 1 ≤ n) (h : Specializes q x) (hr : ∀ y : L, y ^ 2 ≠ -1)
    (hg : Generic a (offset e x a)) (hp : aeval q P = 0) (hd : gradient P q ≠ 0) :
    gradient P x ⬝ᵥ vector e a ≠ 0 := by
  have hn : P ≠ 0 := fun he => hd (by simp [he,gradient,funext_iff])
  have hq : ¬ AlgebraicIndependent ℝ q := fun hi => hn (algebraicIndependent_iff.mp hi P hp)
  have hx : ¬ AlgebraicIndependent ℝ x := fun hi => hn (algebraicIndependent_iff.mp hi P (h _ hp))
  obtain ⟨G,h0,h1⟩ := regular_relation hx
  obtain ⟨f,hf⟩ := position_rank e h0 h1
  have hu (r) := (incident_exchange hf hg.null (hg.free r)).1
  have hi : AlgebraicIndependent ℝ (side f x) := by
    let r : Fin n := ⟨0,hnn⟩
    have hh := hg.free r
    have hj := short_hull (r := r) (a := a) (b := offset e x a)
      (short_left r (side f x) hg.null) (fun i => by
        have ht : coords x ≤ hull (short r a (side f x)) :=
          hf.trans (hull_le (short_right r a (side f x)))
        exact Subfield.sub_mem _ (ht (in_coords x _))
          (Subfield.mul_mem _ (short_left r _ hg.null i) (ht (in_coords x _))))
    exact (exchange (w := short r a (side f x)) hh rfl
      (fun i => hj (in_hull _ i))).1.comp Sum.inr Sum.inr_injective
  have h' := h.reverse (f := fun j => f (some j)) (by simp [Axis]) hq hi
  apply avoids e hg.null hu (h.real h' hr) (gradient_mem P x)
  intro he
  exact hd (funext fun i => h' (pderiv i P) (congrFun he i))

end Ivrii.Formal.NullArc
