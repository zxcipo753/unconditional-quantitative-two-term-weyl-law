module
public import TwoTermWeylLawLean.R9Ivrii.FractionVariation
public import TwoTermWeylLawLean.R9Ivrii.LineField

/-! ## A family of derivations and the field of its common constants -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal

variable {L σ : Type} [Field L] (D : σ → Derivation ℤ L L)

def stationary : Subfield L where
  carrier := {z | ∀ i, D i z = 0}
  one_mem' i := Derivation.map_one_eq_zero _
  zero_mem' i := map_zero _
  add_mem' hx hy i := by rw [map_add,hx i,hy i,zero_add]
  neg_mem' hx i := by rw [map_neg,hx i,neg_zero]
  mul_mem' hx hy i := by rw [Derivation.leibniz,hx i,hy i,smul_zero,smul_zero,zero_add]
  inv_mem' x hx i := by rw [Derivation.leibniz_inv,hx i,smul_zero]

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem differential_degree_lt {σ : Type} {f : MvPolynomial σ K} {i : σ} (h : pderiv i f ≠ 0) :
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

theorem differential_constant {σ : Type} (f : MvPolynomial σ K)
    (hf : ∀ i, pderiv i f = 0) : f = C (f.coeff 0) := by
  apply MvPolynomial.coe_injective σ K
  rw [coe_C]
  apply MvPowerSeries.pderiv.ext
  · intro i
    rw [MvPowerSeries.pderiv_coe, hf, coe_zero, MvPowerSeries.pderiv_C]
  · rw [MvPowerSeries.constantCoeff_C, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe]


variable [DecidableEq σ] {c : σ → L}

theorem stationary_aeval (i : σ) (h : ∀ j, D i (c j) = (Pi.single i 1 : σ → L) j)
    (f : MvPolynomial σ (stationary D)) :
    D i (aeval c f) = aeval c (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [aeval_C,pderiv_C,map_zero]; exact r.2 i
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul_X a j ha =>
    have hv : D i (c j) = aeval c (pderiv i (X j : MvPolynomial σ (stationary D))) := by
      by_cases hij : j = i
      · rw [hij,h,Pi.single_eq_same,pderiv_X_self,map_one]
      · rw [h,Pi.single_eq_of_ne hij,pderiv_X_of_ne hij,map_zero]
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,map_add,hv,ha]

theorem stationary_independent [CharZero L]
    (h : ∀ i j, D i (c j) = (Pi.single i 1 : σ → L) j) :
    AlgebraicIndependent (stationary D) c := by
  refine algebraicIndependent_iff.mpr ?_
  intro f
  induction f using WellFounded.induction
    (measure (fun p : MvPolynomial σ (stationary D) => p.totalDegree)).wf with
  | h f ih =>
    intro hf
    have hz : ∀ i, pderiv i f = 0 := by
      intro i
      by_contra hne
      have he := stationary_aeval D i (h i) f
      rw [hf,map_zero] at he
      exact hne (ih _ (differential_degree_lt hne) he.symm)
    have hc := differential_constant f hz
    rw [hc,aeval_C] at hf
    have he : f.coeff 0 = 0 := (algebraMap (stationary D) L).injective (hf.trans (map_zero _).symm)
    exact hc.trans (by rw [he,map_zero])

end Ivrii.Formal
