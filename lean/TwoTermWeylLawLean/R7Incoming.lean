module
public import TwoTermWeylLawLean.R7OddMotion

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

variable (j : A →+* F) (hj : Function.Injective j)

include hj in
theorem incoming_rank (hd : 1 ≤ d) (hq : 1 ≤ q) (x)
    (hp : p.posMap j 1 x = 0) (hv : p.velMap j 0 x = 0) : x = 0 := by
  have hm := p.nonsingular hd j hj (i:=1) ⟨le_rfl,hq⟩
  rw [RingHom.map_det] at hm
  apply Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm))
  dsimp only
  rw [zero_vecMul]
  apply dotProduct_eq_zero_iff.mp
  intro y
  rw [← dotProduct_mulVec]
  change x ⬝ᵥ liftMatrix j (curl D (p.form 1)) y = 0
  rw [form,exterior p.commute,alternating_eval]
  change p.velMap j 0 x ⬝ᵥ p.posMap j 1 y - p.posMap j 1 x ⬝ᵥ p.velMap j 0 y = 0
  rw [hp,hv,zero_dotProduct,zero_dotProduct,sub_zero]

include hj in
theorem fewer_observables (hq : 1 ≤ q) (f : Fin m → A) (hm : m < d-1) :
    ∃ x, x ≠ 0 ∧ p.posMap j 1 x = 0 ∧ ∀ r, rate (D:=D) j x (f r) = 0 := by
  let L : Coord (2*(d-1)) F × F →ₗ[F] Coord d F × Coord m F :=
    { toFun := fun x => (p.posMap j 1 x.1 + x.2 • (j ∘ p.u 0),
        fun r => rate (D:=D) j x.1 (f r))
      map_add' := by intro x y; ext <;> simp [rate,dotProduct_add,add_smul]; ring
      map_smul' := by intro a x; ext <;> simp [rate,dotProduct_smul,smul_add,smul_smul] }
  have hn : ¬ Function.Injective L := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Coord,finrank_prod,finrank_pi,finrank_self,Fintype.card_fin] at h
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨⟨x,c⟩,he,hn⟩ := hn
  have hx : p.posMap j 1 x + c • (j ∘ p.u 0) = 0 := congrArg Prod.fst he
  have hi : 1 ∈ Icc 1 q := ⟨le_rfl,hq⟩
  have hu := (p.turns j hi (by
    intro hz
    have hv := hj (hz.trans (map_zero j).symm)
    exact (p.turn 1 hi).ne' ((congrArg e hv).trans (map_zero e)))).1
  have hz := congrArg (fun v => (j ∘ p.jump 1) ⬝ᵥ v) hx
  simp only [dotProduct_add,p.normal_map j hi,dotProduct_smul,smul_eq_mul,
    zero_add,dotProduct_zero] at hz
  have hc : c = 0 := (mul_eq_zero.mp hz).resolve_right hu
  rw [hc,zero_smul,add_zero] at hx
  exact ⟨x,fun h => hn (Prod.ext h hc),hx,fun r => congrFun (congrArg Prod.snd he) r⟩

end Path
end Weyl.Jet.Infinite
