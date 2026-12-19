module
public import TwoTermWeylLawLean.R6JetGate

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

/-- A nondegenerate alternating form which is a sum of simple bivectors
requires at least half the phase dimension many summands. -/
theorem wedge_bound (M : Matrix (Fin n) (Fin n) F) (s : F) (hs : s ≠ 0)
    (u v : Fin m → Coord n F)
    (he : ∀ a b, s * M a b = ∑ i, (u i a * v i b - v i a * u i b))
    (hm : M.det ≠ 0) : n ≤ 2*m := by
  let L : Coord n F →ₗ[F] Coord m F × Coord m F :=
    { toFun := fun x => (fun i => x ⬝ᵥ u i, fun i => x ⬝ᵥ v i)
      map_add' := by intro x y; ext <;> simp [add_dotProduct]
      map_smul' := by intro c x; ext <;> simp [smul_dotProduct] }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have hu (i) : x ⬝ᵥ u i = 0 := congrFun (congrArg Prod.fst hx) i
    have hv (i) : x ⬝ᵥ v i = 0 := congrFun (congrArg Prod.snd hx) i
    apply Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm))
    dsimp only
    rw [zero_vecMul]
    funext b
    apply mul_left_cancel₀ hs
    change s * (∑ a, x a * M a b) = s * 0
    rw [Finset.mul_sum,mul_zero]
    simp_rw [mul_left_comm s (x _) (M _ _),he,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_sub,← mul_assoc,Finset.sum_sub_distrib,← Finset.sum_mul]
    change (x ⬝ᵥ u i) * v i b - (x ⬝ᵥ v i) * u i b = 0
    rw [hu,hv,zero_mul,zero_mul,sub_zero]
  simpa [Coord,finrank_prod,two_mul] using LinearMap.finrank_le_finrank_of_injective hi

end Weyl.Jet.Infinite
