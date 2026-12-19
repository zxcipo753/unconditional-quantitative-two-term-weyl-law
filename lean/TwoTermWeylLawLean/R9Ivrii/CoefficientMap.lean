module
public import TwoTermWeylLawLean.R9Ivrii.PolynomialOver

/-! ## Coefficientwise additive maps, including projections and derivations -/

@[expose] public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {L : Type} [Field L] (f : L →+ L)

def coeffMap (p : L[X]) : L[X] := p.sum fun i a => monomial i (f a)

theorem coeffMap_coeff (p : L[X]) (i : ℕ) : (coeffMap f p).coeff i = f (p.coeff i) := by
  rw [coeffMap,coeff_sum]
  simp only [Polynomial.sum,coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h,map_zero]

theorem coeffMap_add (p q : L[X]) : coeffMap f (p+q) = coeffMap f p + coeffMap f q := by
  ext i
  simp only [coeffMap_coeff,coeff_add,map_add]

theorem coeffMap_X (p : L[X]) : coeffMap f (X*p) = X * coeffMap f p := by
  ext i
  cases i with
  | zero => rw [coeffMap_coeff,coeff_X_mul_zero,coeff_X_mul_zero,map_zero]
  | succ i => rw [coeffMap_coeff,coeff_X_mul,coeff_X_mul,coeffMap_coeff]

theorem coeffMap_C (a : L) : coeffMap f (C a) = C (f a) := by
  ext i
  rw [coeffMap_coeff,coeff_C,coeff_C,apply_ite f,map_zero]

theorem coeffMap_degree (p : L[X]) : (coeffMap f p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeffMap_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]

variable {K M : Subfield L} (π : L →ₗ[K] L)

theorem coeffMap_left {a : L} (ha : a ∈ K) (b : L) :
    π (a*b) = a * π b := π.map_smul (⟨a,ha⟩ : K) b

theorem coeffMap_mul {p : L[X]} (hp : Over K p) (q : L[X]) :
    coeffMap π.toAddMonoidHom (p*q) = p * coeffMap π.toAddMonoidHom q := by
  ext i
  rw [coeffMap_coeff,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeffMap_coeff]
  exact coeffMap_left π (hp _) _

theorem coeffMap_image (hπ : ∀ x, π x ∈ K) (p : L[X]) :
    Over K (coeffMap π.toAddMonoidHom p) := by
  intro i
  rw [coeffMap_coeff]
  exact hπ _

theorem coeffMap_closed (h : ∀ x ∈ M, f x ∈ M) {p : L[X]} (hp : Over M p) :
    Over M (coeffMap f p) := by
  intro i
  rw [coeffMap_coeff]
  exact h _ (hp _)

end Ivrii.Formal
