module
public import TwoTermWeylLawLean.R7Incoming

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

def affineStill (x : Coord (2*(d-1)) F) : Prop :=
  ∃ r : F, rate (D:=D) j x (p.weight q) = r * j (p.weight q) ∧
    (∀ i k, rate (D:=D) j x (p.spin q i k) = r * j (p.spin q i k)) ∧
    ∀ i, rate (D:=D) j x (p.offset q i) = r * j (p.offset q i)

include hj in
theorem affine_injective (hd : 1 ≤ d) (hq : 1 ≤ q)
    (x : Coord (2*(d-1)) F) (hp : p.posMap j 1 x = 0) (hx : p.affineStill j x) :
    x = 0 := by
  obtain ⟨r,hr,hs,hb⟩ := hx
  have hn : j (p.weight q) * j p.action ≠ 0 := by
    rw [← map_mul]
    intro hz
    have hv := hj (hz.trans (map_zero j).symm)
    have hh := mul_pos (p.weight_pos (le_refl q)) (p.action_pos hq)
    rw [← map_mul,hv,map_zero] at hh
    exact lt_irrefl _ hh
  have hz (i) : rate (D:=D) j x (p.P 1 i) = 0 := congrFun hp i
  have ha : rate (D:=D) j x p.action = 0 := by
    simp [rate,dotProduct,p.action_constant hq]
  apply p.incoming_rank j hj hd hq x hp
  funext i
  have h₀ : (∑ k, p.spin q i k * p.P 1 k) + p.offset q i =
      p.weight q * (p.P 1 i - p.action * p.u 0 i) := congrFun p.loop_eq.2 i
  replace h₀ := eq_sub_of_add_eq h₀
  have h₁ := congrArg (rate (D:=D) j x) h₀
  have h₂ := congrArg j h₀
  have hsub (a b : A) : rate (D:=D) j x (a-b) =
      rate (D:=D) j x a - rate (D:=D) j x b := by
    simp [rate,dotProduct,sub_mul,Finset.sum_sub_distrib]
  rw [rate_sum] at h₁
  simp only [hsub,rate_mul,hz,hr,hs,hb,ha,mul_zero,zero_add,add_zero,map_sub,map_mul] at h₁
  simp only [map_sum,map_sub,map_mul] at h₂
  have hh : ∑ k, j (p.P 1 k) * (r * j (p.spin q i k)) =
      r * (∑ k, j (p.spin q i k) * j (p.P 1 k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hh,h₂] at h₁
  apply mul_left_cancel₀ hn
  change _ * rate (D:=D) j x (p.u 0 i) = _ * 0
  linear_combination h₁

include hj in
/-- The differential of the *entire* affine return on the fixed-contact
space retains at least d−1 independent parameters, for every period. -/
theorem affine_motion (hq : 1 ≤ q) (f : Fin m → A) (hm : m < d-1) :
    ∃ x, p.posMap j 1 x = 0 ∧ (∀ r, rate (D:=D) j x (f r) = 0) ∧ ¬ p.affineStill j x := by
  obtain ⟨x,hx,hp,hf⟩ := p.fewer_observables j hj hq f hm
  exact ⟨x,hp,hf,fun ha => hx (p.affine_injective j hj (by omega) hq x hp ha)⟩

end Path
end Weyl.Jet.Infinite
