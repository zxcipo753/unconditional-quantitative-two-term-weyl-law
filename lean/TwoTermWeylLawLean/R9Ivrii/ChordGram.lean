module
public import TwoTermWeylLawLean.R9Ivrii.ChordSpecialization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## Isotropic and diagonal specializations at a real graph

The complexified tangent form is nondegenerate, and every principal
two-by-two minor of the graph Gram matrix is nonzero. -/

public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {K : Type} [Field K] {v : Axis n → K}
    {w : Fin n → Axis n → K} {e : Axes n}
    {h : Fin n → K}

theorem ChordTest.coincide (hc : ChordTest v w)
    (hv : ∀ i, w i (e none) = h i)
    (hh : ∀ i j, w i (e (some j)) = (Pi.single i 1 : Fin n → K) j)
    (hne : 1 + ∑ i, h i ^ 2 ≠ 0) (hz : ∑ k, v k ^ 2 = 0) : ∀ k, v k = 0 := by
  have hf (i) : v (e (some i)) = -(v (e none) * h i) := by
    have h0 := hc.iso hz i
    rw [← Equiv.sum_comp e,Fintype.sum_option,hv] at h0
    simp only [hh,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] at h0
    exact eq_neg_of_add_eq_zero_right h0
  rw [← Equiv.sum_comp e,Fintype.sum_option] at hz
  simp only [hf,neg_sq,mul_pow,← Finset.mul_sum] at hz
  have h0 : v (e none) = 0 := by
    by_contra hn
    exact mul_ne_zero (pow_ne_zero 2 hn) hne (by rw [mul_add,mul_one,hz])
  intro k
  obtain ⟨a,rfl⟩ := e.surjective k
  cases a with
  | none => exact h0
  | some i => rw [hf,h0,zero_mul,neg_zero]

theorem ChordTest.dimension (hc : ChordTest v w)
    (hv : ∀ i, w i (e none) = h i)
    (hh : ∀ i j, w i (e (some j)) = (Pi.single i 1 : Fin n → K) j)
    (hne : ∀ i j, 1 + h i ^ 2 + h j ^ 2 ≠ 0)
    (hz : ∀ k, v k = 0) : n ≤ 1 := by
  obtain ⟨z,hz'⟩ := hc.diagonal hz
  have hg (i j) : h i * h j + (if j = i then 1 else 0) = z i * z j := by
    have ht := hz' i j
    rw [← Equiv.sum_comp e,Fintype.sum_option,hv,hv] at ht
    simpa [hh,Pi.single_apply,ite_mul] using ht
  by_contra! hn
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hij : i ≠ j := by simp [i,j]
  have hi := hg i i
  have hj := hg j j
  have hk := hg i j
  rw [ite_eq_left rfl] at hi hj
  rw [ite_eq_right (Ne.symm hij),add_zero] at hk
  apply hne i j
  calc
    _ = (h i*h i+1)*(h j*h j+1) - (h i*h j)^2 := by ring
    _ = 0 := by rw [hi,hj,hk]; ring

end Ivrii.Formal
