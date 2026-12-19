module
public import TwoTermWeylLawLean.R9Ivrii.PrefixKernel

/-! ## Reverse a signed optical path

The reverse traversal keeps the signs of the unit vectors and reverses
the signs of the interior travel times. Its initial anchor is at its
first hit. This construction makes no assumption of positive travel. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n}

def Path.back (P : Path n) (q : ℕ) : Path n where
  p i := P.p (q - (i-1))
  u i := P.u (q-i)
  travel i := if i = 0 then 0 else -P.travel (q-i)
  graph i := P.graph (q-(i+1))

theorem Path.back_contact (P : Path n) {i : ℕ} (hi : i < q) :
    (P.back q).p (i+1) = P.p (q-(i+1)+1) := by
  simp only [back, Nat.add_sub_cancel]
  rw [show q-i = q-(i+1)+1 by omega]

theorem reverse_reflection {u v N : V n} (hn : N ⬝ᵥ N ≠ 0)
    (ht : constantCoeff (u ⬝ᵥ N) ≠ 0)
    (hr : (N ⬝ᵥ N) • (u-v) = (2 * (u ⬝ᵥ N)) • N) :
    constantCoeff (v ⬝ᵥ N) ≠ 0 ∧ (N ⬝ᵥ N) • (v-u) = (2 * (v ⬝ᵥ N)) • N := by
  have he : v ⬝ᵥ N = -(u ⬝ᵥ N) := eq_neg_of_add_eq_zero_right (reflection_pair hn hr)
  constructor
  · rw [he,map_neg]
    exact neg_ne_zero.mpr ht
  · rw [← neg_sub u v,smul_neg,he,mul_neg,neg_smul]
    exact congrArg Neg.neg hr

theorem Valid.back (h : Valid q P) : Valid q (P.back q) := by
  have rev (i : ℕ) (hi : i < q) :=
    reverse_reflection (normal_sq_ne h (i := q-(i+1)) (by omega))
      (h.transverse _ (by omega)) (h.reflection _ (by omega))
  refine ⟨h.full_at q le_rfl,fun i _ => h.unit (q-i) (by omega),?_,?_,?_,?_⟩
  · rintro (_|i) hi
    · simp [Path.back]
    · simp only [Path.back,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
      rw [show q-i = q-(i+1)+1 by omega,h.line _ (by omega),neg_smul,add_neg_cancel_right]
  · intro i hi
    rw [P.back_contact hi]
    exact h.incidence (q-(i+1)) (by omega)
  · intro i hi
    rw [P.back_contact hi]
    change constantCoeff (P.u (q-i) ⬝ᵥ _) ≠ 0
    rw [show q-i = q-(i+1)+1 by omega]
    exact (rev i hi).1
  · intro i hi
    rw [P.back_contact hi]
    simp only [Path.back,show q-i = q-(i+1)+1 by omega]
    exact (rev i hi).2

theorem Quadric.back_word {k : ℕ} {Q : Quadric n} {e : Axes n} (hk : k ≤ q)
    (hs : ∀ i, q-k ≤ i → i < q → Q.At e (P.p (i+1)) ((P.graph i).normal (P.p (i+1)))) :
    Q.Word e (P.back q) k := by
  intro i hi
  rw [P.back_contact (show i < q by omega)]
  exact hs _ (by omega) (by omega)

end Ivrii.Formal
