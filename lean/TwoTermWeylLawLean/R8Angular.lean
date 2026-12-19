module
public import TwoTermWeylLawLean.R7JetGate

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

/-- Flight-direction observables can include arbitrary functions fixed
under all translations of the ray with its direction held constant. -/
def angular (i : ℕ) := still D j (p.velMap j i)

theorem direction_mem (i : ℕ) (b : Fin d) : p.u i b ∈ p.angular j i :=
  fun _ hx => congrFun hx b

variable (hj : Function.Injective j)
include hj

theorem turn_ne {i : ℕ} (hi : i ∈ Icc 1 q) :
    j (p.jump i ⬝ᵥ p.jump i) ≠ 0 := by
  intro hz
  have hv := hj (hz.trans (map_zero j).symm)
  exact (p.turn _ hi).ne' ((congrArg e hv).trans (map_zero e))

theorem slide (hd : 1 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q)
    (v : Coord d F) (hv : (j ∘ p.jump i) ⬝ᵥ v = 0) :
    ∃ x, p.posMap j i x = v ∧ p.velMap j i x = 0 := by
  have hn := (p.turns j hi (p.turn_ne j hj hi)).2
  have hu := p.unit_dot j _ hi.2
  exact chart hd _ _ _ _ _ _ hn (by rw [hu]; exact one_ne_zero) (p.normal_map j hi)
    (p.unit_map j hi.2) (p.phase_rank hd j hj hi) _ _ hv (dotProduct_zero _)

theorem common_tangent (hd : 1 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q)
    (hl : p.l i ∈ p.angular j i) (v : Coord d F) (hv : (j ∘ p.jump i) ⬝ᵥ v = 0) :
    (j ∘ p.jump (if i=q then 1 else i+1)) ⬝ᵥ v = 0 := by
  obtain ⟨x,hp,hu⟩ := p.slide j hj hd hi v hv
  have he := p.motion j x hi
  have hz : rate (D:=D) j x (p.l i) = 0 := hl x hu
  rw [hz,hu,hp,smul_zero,zero_smul,add_zero,sub_eq_zero] at he
  rw [← he]
  exact p.normal_map j (cyclic_mem hi) x

end Path
end Weyl.Jet.Infinite
