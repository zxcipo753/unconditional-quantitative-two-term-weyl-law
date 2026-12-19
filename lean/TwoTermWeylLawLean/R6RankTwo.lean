module
public import TwoTermWeylLawLean.R6Separate

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


theorem rank_two (M : Matrix (Fin n) (Fin n) F) (s : F) (hs : s ≠ 0)
    (u v : Coord n F) (he : ∀ a b, s * M a b = u a * v b - v a * u b)
    (hm : M.det ≠ 0) : n ≤ 2 := by
  let L : Coord n F →ₗ[F] F × F :=
    { toFun := fun x => (x ⬝ᵥ u, x ⬝ᵥ v)
      map_add' := by intro x y; simp [add_dotProduct]
      map_smul' := by intro c x; simp [smul_dotProduct] }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have hu : x ⬝ᵥ u = 0 := congrArg Prod.fst hx
    have hv : x ⬝ᵥ v = 0 := congrArg Prod.snd hx
    apply Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm))
    dsimp only
    rw [zero_vecMul]
    funext b
    apply mul_left_cancel₀ hs
    change s * (∑ a, x a * M a b) = s * 0
    rw [Finset.mul_sum]
    calc
      _ = (x ⬝ᵥ u) * v b - (x ⬝ᵥ v) * u b := by
        simp only [dotProduct,Finset.sum_mul,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [mul_left_comm,he]
        ring
      _ = _ := by rw [hu,hv,zero_mul,zero_mul,sub_zero,mul_zero]
  simpa [Coord,finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

end Weyl.Jet.Infinite
