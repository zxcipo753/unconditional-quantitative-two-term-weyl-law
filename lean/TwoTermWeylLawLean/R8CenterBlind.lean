module
public import TwoTermWeylLawLean.R8CenterChart

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem center_blind {i : ℕ} (hi : i ∈ Icc 1 q) (L₀ : Coord (2*(d-1)) K →ₗ[K] Coord m K) (hm : m < d-1) :
    ∃ x, x ≠ 0 ∧ p.posMap e i x = 0 ∧ L₀ x = 0 := by
  let L : Coord (2*(d-1)) K × K →ₗ[K] Coord d K × Coord m K :=
    { toFun := fun x => (p.posMap e i x.1 + x.2 • (e ∘ p.u i),
        L₀ x.1)
      map_add' := by intro x y; simp [add_smul,add_add_add_comm]
      map_smul' := by intro a x; simp [smul_add,smul_smul] }
  have hn : ¬ Function.Injective L := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Coord,finrank_prod,finrank_pi,finrank_self,Fintype.card_fin] at h
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨⟨x,c⟩,he,hn⟩ := hn
  have hx : p.posMap e i x + c • (e ∘ p.u i) = 0 := congrArg Prod.fst he
  have hu := (p.turns e hi (p.turn _ hi).ne').2
  have hz := congrArg (fun v => (e ∘ p.jump i) ⬝ᵥ v) hx
  simp only [dotProduct_add,p.normal_map e hi,dotProduct_smul,smul_eq_mul,
    zero_add,dotProduct_zero] at hz
  have hc : c = 0 := (mul_eq_zero.mp hz).resolve_right hu
  rw [hc,zero_smul,add_zero] at hx
  exact ⟨x,fun h => hn (Prod.ext h hc),hx,congrArg Prod.snd he⟩

end Path
end Weyl.Jet.Infinite
