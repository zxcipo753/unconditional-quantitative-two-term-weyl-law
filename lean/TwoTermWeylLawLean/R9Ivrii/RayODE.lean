module
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.FieldTheory.Differential.Basic

/-! ## Formal transport along a curve of lines

The equation F' = p F∘A + q F∘B with specified initial values is
solved coefficient by coefficient. A and B act on the source only. -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.Transport

variable {K L : Type} [Field K] [CharZero K]

def jet (n : ℕ) (f g : PowerSeries K) : Prop := ∀ i ≤ n, coeff i f = coeff i g

omit [CharZero K] in
theorem jet.add {n : ℕ} {f g h k : PowerSeries K} (a : jet n f g) (b : jet n h k) :
    jet n (f+h) (g+k) := by
  intro i hi
  rw [map_add,map_add,a i hi,b i hi]

omit [CharZero K] in
theorem jet.mul {n : ℕ} {f g h k : PowerSeries K} (a : jet n f g) (b : jet n h k) :
    jet n (f*h) (g*k) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_antidiagonal.mp hj
  rw [a j.1 (by omega),b j.2 (by omega)]

omit [CharZero K] in
theorem jet.refl (n : ℕ) (f : PowerSeries K) : jet n f f := fun _ _ => rfl

theorem derivative_induction {J : Type} {f g : J → PowerSeries K}
    (h0 : ∀ x, constantCoeff (f x) = constantCoeff (g x))
    (h1 : ∀ n, (∀ x, jet n (f x) (g x)) → ∀ x, jet n (d⁄dX (f x)) (d⁄dX (g x))) :
    ∀ x, f x = g x := by
  have hi : ∀ n x, jet n (f x) (g x) := by
    intro n
    induction n with
    | zero =>
      intro x i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      simpa only [coeff_zero_eq_constantCoeff_apply] using h0 x
    | succ n ih =>
      intro x i hi
      cases i with
      | zero => exact ih x 0 n.zero_le
      | succ i =>
        have he := h1 n ih x i (by omega)
        rw [coeff_derivative,coeff_derivative] at he
        exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero i : (i : K) + 1 ≠ 0) he
  intro x
  exact PowerSeries.ext fun i => hi i x i le_rfl

variable (f : L → K) (A B : L → L) (p q : PowerSeries K)

def entry : ℕ → L → K
  | 0, x => f x
  | n + 1, x =>
    (∑ j ∈ (Finset.antidiagonal n).attach,
      let i := j.val.1
      let k := j.val.2
      have : k < n + 1 := by
        have := Finset.mem_antidiagonal.mp j.property
        unfold k
        omega
      coeff i p * entry k (A x) + coeff i q * entry k (B x)) / (n+1 : K)
termination_by n _ => n

def solve (x : L) : PowerSeries K := mk fun n => entry f A B p q n x

omit [CharZero K] in
theorem initial (x : L) : constantCoeff (solve f A B p q x) = f x := by
  rw [solve,constantCoeff_mk,entry]

theorem equation (x : L) :
    d⁄dX (solve f A B p q x) = p * solve f A B p q (A x) + q * solve f A B p q (B x) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative,map_add,coeff_mul,coeff_mul,← Finset.sum_add_distrib]
  simp only [solve,coeff_mk]
  rw [entry,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n : (n : K) + 1 ≠ 0)]
  exact Finset.sum_attach _ (fun j : ℕ × ℕ => coeff j.1 p * entry f A B p q j.2 (A x) +
    coeff j.1 q * entry f A B p q j.2 (B x))

end Ivrii.Formal.Transport
