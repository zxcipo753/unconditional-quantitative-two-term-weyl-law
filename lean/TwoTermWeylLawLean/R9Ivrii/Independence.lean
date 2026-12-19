module
public import TwoTermWeylLawLean.R9Ivrii.Lift
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! ## Independence of the line coordinates (§1)

A polynomial relation of least degree is differentiated using the
prescribed formal velocities. No analytic inverse is invoked. -/

public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal

variable {n : ℕ} {c : Vars n → R n}

theorem vary_aeval {w : Weights n} {i : Vars n}
    (h : ∀ j, vary w (c j) = (Pi.single i 1 : Weights n) j) (f : MvPolynomial (Vars n) ℝ) :
    vary w (aeval c f) = aeval c (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul_X a j ha =>
    have hv : vary w (c j) = aeval c (pderiv i (X j : MvPolynomial (Vars n) ℝ)) := by
      by_cases hij : j = i
      · rw [hij, h, Pi.single_eq_same, pderiv_X_self, map_one]
      · rw [h, Pi.single_eq_of_ne hij, pderiv_X_of_ne hij, map_zero]
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hv, ha]

theorem partial_degree_lt {σ : Type} {f : MvPolynomial σ ℝ} {i : σ} (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  have hdeg : ∀ m ∈ (pderiv i f).support, Finsupp.degree m + 1 ≤ f.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have hle : Finsupp.degree (m + Finsupp.single i 1) ≤ f.totalDegree := le_totalDegree hmem
    rwa [map_add, Finsupp.degree_single] at hle
  obtain ⟨m, hm⟩ := support_nonempty.mpr h
  have hp := hdeg m hm
  have hu : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
    apply Finset.sup_le
    intro a ha
    change Finsupp.degree a ≤ _
    have := hdeg a ha
    omega
  omega

theorem constant_of_partials_zero {σ : Type} (f : MvPolynomial σ ℝ)
    (hf : ∀ i, pderiv i f = 0) : f = C (f.coeff 0) := by
  apply MvPolynomial.coe_injective σ ℝ
  rw [coe_C]
  apply MvPowerSeries.pderiv.ext
  · intro i
    rw [MvPowerSeries.pderiv_coe, hf, coe_zero, MvPowerSeries.pderiv_C]
  · rw [MvPowerSeries.constantCoeff_C, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe]

theorem independent_of_jacobian
    (h : (Matrix.of fun i j => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (c i))).det ≠ 0) :
    AlgebraicIndependent ℝ c := by
  refine algebraicIndependent_iff.mpr ?_
  intro f
  induction f using WellFounded.induction (measure (fun p : MvPolynomial (Vars n) ℝ =>
    p.totalDegree)).wf with
  | h f ih =>
    intro hf
    have hz : ∀ i, pderiv i f = 0 := by
      intro i
      by_contra hne
      obtain ⟨w, hw⟩ := prescribe c h (Pi.single i 1)
      have he := vary_aeval hw f
      rw [hf, map_zero] at he
      exact hne (ih _ (partial_degree_lt hne) he.symm)
    have hc := constant_of_partials_zero f hz
    rw [hc, aeval_C] at hf
    have he : f.coeff 0 = 0 := (algebraMap ℝ (R n)).injective
      (hf.trans (map_zero _).symm)
    exact hc.trans (by rw [he, map_zero])

theorem Full.independent {p u : V n} (h : Full p u) :
    ∃ e : Axes n, ∃ c : Vars n → R n, MvPowerSeries.constantCoeff (u (e none)) ≠ 0 ∧
      (∀ i : Fin n, u (e (some i)) = c (.inl i) * u (e none) ∧
        p (e (some i)) = c (.inr i) + c (.inl i) * p (e none)) ∧
      AlgebraicIndependent ℝ c := by
  obtain ⟨e, c, hb, he, hd⟩ := h
  exact ⟨e, c, hb, he, independent_of_jacobian hd⟩

end Ivrii.Formal
