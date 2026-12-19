module
public import TwoTermWeylLawLean.R8Silent

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def stationarySpace : Submodule F (Coord d F) :=
  LinearMap.ker ((p.turnMap j).mulVecLin - LinearMap.id)

theorem stationary_iff (v : Coord d F) :
    v ∈ p.stationarySpace j ↔ p.turnMap j *ᵥ v = v := by
  simp [stationarySpace,sub_eq_zero]

theorem silent_fixed [CharZero F] (hj : Function.Injective j) (hr : Anisotropic F)
    (hq : 1 ≤ q) (B : Subring F) (hb : p.returnAlgebraic j B)
    (x) (hx : silent (D:=D) j B x) :
    p.velMap j 0 x = 0 ∧ p.posMap j 1 x ∈ p.stationarySpace j := by
  obtain ⟨hu,hp⟩ := p.silent_return j hj hq B hb x hx
  have hn : j p.action ≠ 0 := by
    intro he
    have hz := hj (he.trans (map_zero j).symm)
    exact (p.action_pos hq).ne' (by rw [hz,map_zero])
  have he := glide_unique hr (p.turnMap j) (p.isometry j hj) (p.posMap j 1 x)
    (j p.action • p.velMap j 0 x) (by rw [mulVec_smul,hu]) hp
  rw [he,sub_zero] at hp
  exact ⟨(smul_eq_zero.mp he).resolve_left hn,(p.stationary_iff j _).mpr hp⟩

def measurement (f : Fin m → A) :
    Coord (2*(d-1)) F →ₗ[F] Coord m F where
  toFun := fun x i => rate (D:=D) j x (f i)
  map_add' := by intro x y; ext; simp [rate,dotProduct_add]
  map_smul' := by intro c x; ext; simp [rate,dotProduct_smul]

end Path
end Weyl.Jet.Infinite
