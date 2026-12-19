module
public import TwoTermWeylLawLean.R9Cycle

@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {A : Type} [CommRing A] [Algebra ℚ A]
    {D : Fin (2*(n+1-1)) → Derivation ℚ A A} {e : A →+* K}
    (p : Infinite.Path (n+1) q D e)

def axes (n : ℕ) : Vars n ≃ Fin (2*(n+1-1)) :=
  Fintype.equivOfCardEq (by simp [Vars,two_mul])

def liftRay (p : Infinite.Path (n+1) q D e) : A →+* Power K n :=
  ChartTaylor.embed (D := D ∘ axes n) e (fun i j => p.commute (axes n i) (axes n j))

theorem center (x : A) : constantCoeff (liftRay p x) = e x :=
  ChartTaylor.value _ _ _

theorem partial_ray (a : Vars n) (x : A) :
    pderiv a (liftRay p x) = liftRay p (D (axes n a) x) :=
  ChartTaylor.equation _ _ _ _

theorem rank_ray : constantCoeff (gram (jac (liftRay p ∘ p.P 1) (liftRay p ∘ p.u 0))) ≠ 0 := by
  apply (marked_iff _ _).mpr
  intro w hw hv
  simp only [Function.comp_apply,partial_ray,center] at hw hv
  have hh : w ∘ (axes n).symm = 0 := by
    apply p.joint
    · intro b
      rw [← Equiv.sum_comp (axes n)]
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hw b
    intro b
    rw [← Equiv.sum_comp (axes n)]
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hv b
  funext i
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using
    congrFun hh (axes n i)

theorem jump_sq {B : Type} [CommRing B] {u v : Axis n → B} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) : (u-v) ⬝ᵥ (u-v) = 2 * (u ⬝ᵥ (u-v)) := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hu,hv,dotProduct_comm v u]
  ring

theorem incidence {i : ℕ} (hi : i < q) :
    e (p.u i ⬝ᵥ (p.u i - p.u (i+1))) ≠ 0 := by
  have ht := p.turn (i+1) ⟨by omega,hi⟩
  rw [Nat.add_sub_cancel] at ht
  change 0 < e ((p.u i - p.u (i+1)) ⬝ᵥ (p.u i - p.u (i+1))) at ht
  rw [jump_sq (p.unit i hi.le) (p.unit (i+1) hi),map_mul] at ht
  exact right_ne_zero_of_mul ht.ne'

end Weyl.Jet.Bridge
