module
public import TwoTermWeylLawLean.R9Ivrii.LineRestriction

/-! ## A transverse intersection is algebraic over the line coordinates -/

public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal.NullArc

variable {I K : Type} [Field K] [Algebra ℝ K]
    {T : Subfield K} {q x v : I → K} {y : K} {P : MvPolynomial I ℝ}

theorem polynomial_mem (hr : ∀ r, algebraMap ℝ K r ∈ T) (hq : ∀ i, q i ∈ T)
    (P : MvPolynomial I ℝ) : aeval q P ∈ T := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [aeval_C]; exact hr _
  | add p t hp ht => rw [map_add]; exact T.add_mem hp ht
  | mul_X p i hp => rw [map_mul,aeval_X]; exact T.mul_mem hp (hq i)

theorem gradient_mem (P : MvPolynomial I ℝ) (q : I → K) (i : I) :
    gradient P q i ∈ coords q :=
  polynomial_mem (real_coords q) (in_coords q) _

theorem transverse_algebraic [Fintype I] (hr : ∀ r, algebraMap ℝ K r ∈ T)
    (hx : ∀ i, x i ∈ T) (hv : ∀ i, v i ∈ T) (hl : x + y • v = q)
    (hp : aeval q P = 0) (hd : gradient P q ⬝ᵥ v ≠ 0) : IsAlgebraic T y := by
  let _ : Algebra ℝ T := ((algebraMap ℝ K).codRestrict T hr).toAlgebra
  let b : I → T := fun i => ⟨x i,hx i⟩
  let a : I → T := fun i => ⟨v i,hv i⟩
  have hc (r) : algebraMap T K (algebraMap ℝ T r) = algebraMap ℝ K r := rfl
  have hq (i) : algebraMap T K (b i) + y * algebraMap T K (a i) = q i :=
    congrFun hl i
  refine ⟨restrict b a P,fun he => hd ?_,?_⟩
  · rw [← restrict_deriv hc hq (show ∀ i, algebraMap T K (a i) = v i from fun _ => rfl),
      he,map_zero,Polynomial.eval₂_zero]
  · rw [Polynomial.aeval_def,restrict_eval hc hq,hp]

theorem transverse_hull [Fintype I] {J : Type} {u : J → K}
    (hx : ∀ i, x i ∈ hull u) (hv : ∀ i, v i ∈ hull u) (hl : x + y • v = q)
    (hp : aeval q P = 0) (hd : gradient P q ⬝ᵥ v ≠ 0) : coords q ≤ hull u := by
  have hy := hull_closed (transverse_algebraic (real_hull u) hx hv hl hp hd)
  apply coords_le (real_hull u)
  intro i
  rw [← hl]
  exact Subfield.add_mem _ (hx _) (Subfield.mul_mem _ hy (hv _))

variable {n : ℕ}

theorem position_rank {q : Axis n → K} {P : MvPolynomial (Axis n) ℝ}
    (e : Axes n) (hp : aeval q P = 0) (hg : gradient P q ≠ 0) :
    ∃ f : Axes n, coords q ≤ hull (side f q) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hg
  let f := e.trans (Equiv.swap (e none) i)
  have he : f none = i := by simp [f]
  let x := foot f (side f q)
  let v : Axis n → K := Pi.single (f none) 1
  have hx (j : Axis n) : x j ∈ hull (side f q) := by
    obtain ⟨_|k,rfl⟩ := f.surjective j <;> simp only [x,foot,assemble_none,assemble_some]
    · exact Subfield.zero_mem _
    · exact in_hull _ _
  have hv (j : Axis n) : v j ∈ hull (side f q) := by
    simp only [v,Pi.single_apply]
    split <;> simp
  have hl : x + q (f none) • v = q := by
    funext j
    obtain ⟨_|k,rfl⟩ := f.surjective j <;> simp [x,v,foot,side]
  exact ⟨f,transverse_hull hx hv hl hp (by rw [dotProduct_single_one,he]; exact hi)⟩

end Ivrii.Formal.NullArc
