module
public import TwoTermWeylLawLean.R7Unroll

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

variable (j : A →+* F)

theorem rate_sum (x : Coord (2*(d-1)) F) (w : Fin d → A) :
    rate (D:=D) j x (∑ i, w i) = ∑ i, rate (D:=D) j x (w i) := by
  simp only [rate,dotProduct,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem phase_rates (x : Coord (2*(d-1)) F) (i : ℕ) (a : Fin d) :
    rate (D:=D) j x (p.u i a) = p.velMap j i x a ∧
    rate (D:=D) j x (p.P i a) = p.posMap j i x a := ⟨rfl,rfl⟩

/-- Stationarity of the linear part of the affine return in homogeneous
coordinates. Its common scalar denominator may vary. -/
def spinStill (x : Coord (2*(d-1)) F) : Prop :=
  ∃ r : F, rate (D:=D) j x (p.weight q) = r * j (p.weight q) ∧
    ∀ i k, rate (D:=D) j x (p.spin q i k) = r * j (p.spin q i k)

theorem fixed_velocity (x : Coord (2*(d-1)) F) (hx : p.spinStill j x) :
    ((p.spin q).map j) *ᵥ (p.velMap j 0 x) = j (p.weight q) • p.velMap j 0 x := by
  obtain ⟨r,hr,he⟩ := hx
  funext i
  have h₀ : (∑ k, p.spin q i k * p.u 0 k) = p.weight q * p.u 0 i :=
    congrFun p.loop_eq.1 i
  have h := congrArg (rate (D:=D) j x) h₀
  have hz := congrArg j h₀
  simp only [map_sum,map_mul] at hz
  rw [rate_sum] at h
  simp only [rate_mul,hr,he,Finset.sum_add_distrib] at h
  have hh : ∑ k, j (p.u 0 k) * (r * j (p.spin q i k)) =
      r * (j (p.weight q) * j (p.u 0 i)) := by
    rw [← hz,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hh] at h
  change (∑ k, j (p.spin q i k) * rate (D:=D) j x (p.u 0 k)) =
    j (p.weight q) * rate (D:=D) j x (p.u 0 i)
  linear_combination h

theorem fixed_ray :
    (p.spin q).map j *ᵥ (j ∘ p.u 0) = j (p.weight q) • (j ∘ p.u 0) := by
  funext i
  have h₀ : (∑ k, p.spin q i k * p.u 0 k) = p.weight q * p.u 0 i :=
    congrFun p.loop_eq.1 i
  simpa [mulVec,dotProduct,map_sum] using congrArg j h₀

end Path
end Weyl.Jet.Infinite

