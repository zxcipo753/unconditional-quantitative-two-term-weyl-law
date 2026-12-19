module
public import TwoTermWeylLawLean.R6Endpoint

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)



variable (j : A →+* F) (hj : Function.Injective j)

include hj

theorem algebraic_mem [CharZero A] [IsDomain A] (i : ℕ) (z : A)
    (hz : IsAlgebraic (p.endpoint j i) z) : z ∈ p.endpoint j i := by
  intro x hx
  by_contra hn
  exact transcendence j hj (rate (D:=D) j x) (rate_add j x) (rate_mul j x)
    (p.endpoint j i) (fun _ ha => ha x hx) hn hz

theorem force_form (hd : 1 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q)
    {f g h u v : A} (hf : f ∈ p.endpoint j i)
    (hg : g ∈ p.endpoint j (if i=q then 1 else i+1))
    (he : ∀ a, u * D a f + v * D a g = h * D a (p.l i)) :
    ∀ a, u * D a f = -(h * p.form i a) := by
  have hh (x) : j u * rate (D:=D) j x f = -(j h * ((j ∘ p.form i) ⬝ᵥ x)) := by
    obtain ⟨z,ha,hb⟩ := p.split_positions hd j hj hi x 0
    have h₁ := hf (z-x) (by rw [map_sub,ha,sub_self])
    have h₂ := hg z (hb.trans (map_zero _))
    have h₃ : j u * rate (D:=D) j z f + j v * rate (D:=D) j z g = j h * rate (D:=D) j z (p.l i) := by
      simp only [rate,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,← mul_assoc,← add_mul,
        ← map_mul,← map_add,he]
    have hz : (j ∘ p.form i) ⬝ᵥ z = (j ∘ p.form i) ⬝ᵥ x := by
      rw [form,← p.momentum_eval,ha,p.momentum_eval]
    rw [h₂,mul_zero,add_zero,p.rate_eq j z hi,p.momentum_fix j _ (hb.trans (map_zero _)),hz,
      zero_sub,mul_neg] at h₃
    rw [← h₃]
    congr 1
    exact (sub_eq_zero.mp (by simpa only [rate,dotProduct_sub] using h₁ :
      rate (D:=D) j z f - rate (D:=D) j x f = 0)).symm
  intro a
  apply hj
  simpa only [rate,dotProduct_single_one,Function.comp_apply,map_neg,map_mul] using
    hh (Pi.single a 1)

theorem length_not_sum (hd : 2 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q)
    {f g : A} (hf : f ∈ p.endpoint j i)
    (hg : g ∈ p.endpoint j (if i=q then 1 else i+1)) : p.l i ≠ f + g := by
  intro he
  have hh := p.force_form j hj (by omega) hi (h:=1) (u:=1) (v:=1) hf hg
    (by intro a; simp only [he,map_add,one_mul])
  simp only [one_mul] at hh
  have hz : curl D (p.form i) = 0 := by
    ext a b
    simp only [curl,Matrix.of_apply,Matrix.zero_apply]
    rw [← neg_eq_iff_eq_neg.mpr (hh b),← neg_eq_iff_eq_neg.mpr (hh a),map_neg,map_neg,
      p.commute a b,sub_self]
  have : Nonempty (Fin (2*(d-1))) := Fin.pos_iff_nonempty.mp (by omega)
  exact p.nonsingular (by omega) j hj hi (by rw [hz,Matrix.det_zero,map_zero])

end Path
end Weyl.Jet.Infinite
