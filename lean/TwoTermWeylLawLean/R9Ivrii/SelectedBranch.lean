module
public import TwoTermWeylLawLean.R9Ivrii.LineFactor

/-! ## Selecting a compatible conjugate with a finite power series intersection -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K L T : Type} [Field K] [Field L] [Field T]
    [Algebra ℝ K] [Algebra ℝ L] [Algebra (PowerSeries K) T] [IsFractionRing (PowerSeries K) T]
    {e : Axes n} {q : Axis n → L} {A B : Fin n → PowerSeries K}
    {P : MvPolynomial (Axis n) ℝ}

theorem center_restriction (e : Axes n) (A B : Fin n → PowerSeries K) (P : MvPolynomial (Axis n) ℝ) :
    (restrict (foot e B) (vector e A) P).map constantCoeff =
      restrict (foot e (constantCoeff ∘ B)) (vector e (constantCoeff ∘ A)) P := by
  rw [restrict_map (coeff_real K),show constantCoeff ∘ foot e B =
    foot e (constantCoeff ∘ B) from funext (map_foot e _ _),
    show constantCoeff ∘ vector e A = vector e (constantCoeff ∘ A) from funext (map_vector e _ _)]

theorem residual_value (e : Axes n) (A B : Fin n → PowerSeries K) (t : K)
    (P : MvPolynomial (Axis n) ℝ) :
    Polynomial.eval₂ constantCoeff t (restrict (foot e B) (vector e A) P) =
      MvPolynomial.aeval (foot e (constantCoeff ∘ B) + t • vector e (constantCoeff ∘ A)) P := by
  apply restrict_eval (coeff_real K)
  intro i
  rw [map_foot,map_vector]
  rfl

theorem selected_branch [IsAlgClosed K] (hn : 1 ≤ n) (hr : ∀ y : L, y ^ 2 ≠ -1)
    (hg : Generic (constantCoeff ∘ A) (constantCoeff ∘ B)) (hp : MvPolynomial.aeval q P = 0)
    (hd : gradient P q ≠ 0) {p : Polynomial T} (hne : p ≠ 0)
    (hrel : ∀ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval q F = 0 →
      p ∣ (restrict (foot e B) (vector e A) F).map (algebraMap (PowerSeries K) T))
    (hpos : 0 < (restrict (foot e (constantCoeff ∘ B)) (vector e (constantCoeff ∘ A)) P).natDegree)
    (hdeg : P.totalDegree <
      (restrict (foot e (constantCoeff ∘ B)) (vector e (constantCoeff ∘ A)) P).natDegree +
        p.natDegree) :
    ∃ x : PowerSeries K, p.IsRoot (algebraMap (PowerSeries K) T x) := by
  have hF : restrict (foot e B) (vector e A) P ≠ 0 := by
    intro he
    rw [← center_restriction,he,Polynomial.map_zero,Polynomial.natDegree_zero] at hpos
    exact Nat.lt_irrefl 0 hpos
  refine finite_branch hne hF (hrel P hp) ?_ ?_
  · rw [center_restriction]
    exact (restrict_top _ _ _).1.trans_lt hdeg
  · intro t ht
    let a := constantCoeff ∘ A
    let b := constantCoeff ∘ B
    let x := foot e b + t • vector e a
    have hx : Specializes q x := by
      intro F hF'
      rw [← residual_value e A B t F]
      exact ht _ (hrel F hF')
    have he : offset e x a = b := by
      funext i
      simp [x,offset,side,foot,vector,mul_comm]
    rw [derivative_value]
    exact residual_transverse hn hx hr (show Generic a (offset e x a) by rwa [he]) hp hd

end Ivrii.Formal.NullArc
