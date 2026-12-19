module

public import TwoTermWeylLawLean.TaylorPolynomial

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet


variable {k n j : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def lattice (n : ℕ) (x : V k) : Prop := ∀ i, ∃ a : ℕ, a ≤ n ∧ x i = a

theorem poly.vanish {f : V k → ℝ} (hp : poly n f)
    (hz : ∀ x, lattice n x → f x = 0) : ∀ x, f x = 0 := by
  classical
  obtain ⟨P,hP,hf⟩ := hp
  let S := (Finset.range (n+1)).image (fun i : ℕ => (i : ℝ))
  have hc : S.card = n+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  have he : P = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
    · intro i
      rw [hc]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree P i).trans hP)
    · intro x hx
      let u : V k := WithLp.toLp 2 x
      have hu : lattice n u := by
        intro i
        obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (hx i)
        exact ⟨a,Nat.lt_succ_iff.mp (Finset.mem_range.mp ha),he.symm⟩
      exact (hf u).symm.trans (hz u hu)
  intro x
  rw [hf,he,map_zero]

theorem diagonal_vanish (D : V k [×j]→L[ℝ] F) (hj : j ≤ n)
    (hz : ∀ x, lattice n x → D (fun _ => x) = 0) :
    ∀ x, D (fun _ => x) = 0 := by
  intro x
  by_contra h
  obtain ⟨L,_,hL⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr h)
  have he := (diagonal_poly L D hj).vanish
    (fun y hy => by simp only [hz y hy,map_zero]) x
  exact (norm_ne_zero_iff.mpr h) (hL.symm.trans he)

/-- For a symmetric jet, vanishing on a finite grid of diagonals
already implies vanishing on every ordered tuple of vectors. -/
theorem symmetric_grid (D : V k [×j]→L[ℝ] F) (hj : j ≤ n)
    (hs : ∀ (σ : Equiv.Perm (Fin j)) v, D (v ∘ σ) = D v)
    (hz : ∀ x, lattice n x → D (fun _ => x) = 0) : D = 0 := by
  have h : (fun x => D (fun _ => x)) = fun _ => 0 := funext (diagonal_vanish D hj hz)
  apply ContinuousMultilinearMap.ext
  intro v
  have he := D.iteratedFDeriv_comp_diagonal 0 v
  have hh (σ : Equiv.Perm (Fin j)) : D (fun i => v (σ i)) = D v := hs σ v
  simp only [h,hh,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin] at he
  have h0 : iteratedFDeriv ℝ j (fun _ : V k => (0 : F)) 0 v = 0 := by
    by_cases hj0 : j = 0
    · subst j
      rw [iteratedFDeriv_zero_apply]
    · rw [iteratedFDeriv_const_of_ne hj0]
      rfl
  rw [h0,← Nat.cast_smul_eq_nsmul ℝ] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Nat.factorial_ne_zero j)

end Jet
end Weyl
