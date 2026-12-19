module
public import TwoTermWeylLawLean.R9Ivrii.GenericTop

/-! ## Integrality criterion for all roots of a noncircular line section -/

public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal.NullArc

variable {I S A : Type} [CommRing S] [CommRing A] {n : ℕ} (e : Axes n)

omit [CommRing S] [CommRing A] in
theorem map_assemble (f : S → A) (b : Fin n → S) (x : S) (i : Axis n) :
    f (assemble e b x i) = assemble e (f ∘ b) (f x) i := by
  obtain ⟨_|j,rfl⟩ := e.surjective i <;> simp

theorem map_vector (f : S →+* A) (a : Fin n → S) (i : Axis n) :
    f (vector e a i) = vector e (f ∘ a) i := by
  rw [vector,vector,map_assemble e f,map_one]

theorem map_foot (f : S →+* A) (a : Fin n → S) (i : Axis n) :
    f (foot e a i) = foot e (f ∘ a) i := by
  rw [foot,foot,map_assemble e f,map_zero]

theorem map_aeval [Algebra ℝ S] [Algebra ℝ A] {f : S →+* A}
    (hf : ∀ r, f (algebraMap ℝ S r) = algebraMap ℝ A r)
    (x : I → S) (P : MvPolynomial I ℝ) : f (aeval x P) = aeval (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [aeval_C,hf,aeval_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,map_mul,aeval_X,aeval_X,Function.comp_apply]

variable {K : Type} [Field K] [Algebra ℝ K]

theorem coeff_real (K : Type) [Field K] [Algebra ℝ K] (r : ℝ) :
    PowerSeries.constantCoeff (algebraMap ℝ (PowerSeries K) r) = algebraMap ℝ K r := by
  rw [PowerSeries.algebraMap_apply,PowerSeries.constantCoeff_C]

theorem regular_lead (hn : 1 ≤ n) {P : MvPolynomial (Axis n) ℝ}
    (hp : NonCircular P) {a b : Fin n → PowerSeries K}
    (h : Generic (PowerSeries.constantCoeff ∘ a) (PowerSeries.constantCoeff ∘ b)) :
    IsUnit (restrict (foot e b) (vector e a) P).leadingCoeff := by
  obtain ⟨hd,he⟩ := restrict_top (foot e b) (vector e a) P
  have hu : IsUnit (aeval (vector e a) (topForm P)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,map_aeval (coeff_real K),
      show PowerSeries.constantCoeff ∘ vector e a = vector e (PowerSeries.constantCoeff ∘ a)
        from funext (map_vector e _ _),isUnit_iff_ne_zero]
    exact (h.top_criterion hn e P).mpr hp
  rw [← he] at hu
  rwa [← Polynomial.coeff_natDegree,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd hu.ne_zero]

end Ivrii.Formal.NullArc
