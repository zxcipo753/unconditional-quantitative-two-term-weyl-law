module
public import TwoTermWeylLawLean.R9Ivrii.Radical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! ## Repeated intersections with a single quadric

The displacement w is measured from Q.point. Both signed and zero
flights are allowed. A transverse arrival suffices for secant descent,
so that no division by a possibly zero flight length is needed. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℝ A]

def Quadric.form (Q : Quadric n) (w v : Coord n → A) : A :=
  ∑ i, ∑ j, algebraMap ℝ A (Q.coeff i j) * w i * v j

def Quadric.lin (Q : Quadric n) (v : Coord n → A) : A :=
  ∑ i, algebraMap ℝ A (Q.grad i) * v i

def Quadric.value (Q : Quadric n) (w : Coord n → A) : A :=
  Q.form w w + Q.lin w

def Quadric.gradient (Q : Quadric n) (w : Coord n → A) (i : Coord n) : A :=
  (∑ j, algebraMap ℝ A (Q.coeff j i) * w j) +
  (∑ j, algebraMap ℝ A (Q.coeff i j) * w j) + algebraMap ℝ A (Q.grad i)

theorem Quadric.gradient_dot (Q : Quadric n) (w v : Coord n → A) :
    Q.gradient w ⬝ᵥ v = Q.form w v + Q.form v w + Q.lin v := by
  simp only [gradient, dotProduct, add_mul, Finset.sum_mul, Finset.sum_add_distrib, lin, form]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
  · apply Finset.sum_congr rfl
    intros
    apply Finset.sum_congr rfl
    intros
    ring

theorem Quadric.expand (Q : Quadric n) (w v : Coord n → A) (t : A) :
    Q.value (w + t • v) = Q.form v v * t ^ 2 + (Q.gradient w ⬝ᵥ v) * t + Q.value w := by
  rw [Q.gradient_dot]
  have hl : Q.lin (w + t • v) = Q.lin w + Q.lin v * t := by
    simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  have hb : Q.form (w + t • v) (w + t • v) =
      Q.form v v * t ^ 2 + (Q.form w v + Q.form v w) * t + Q.form w w := by
    simp only [form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    apply Finset.sum_congr rfl
    intros
    ring
  rw [value, hl, hb, value]
  ring

variable {L : Type} [Field L] [Algebra ℝ L] {F : Subfield L} {Q : Quadric n}

theorem Quadric.gradient_mem (Q : Quadric n) (hc : ∀ a : ℝ, algebraMap ℝ L a ∈ F)
    {w : Coord n → L} (hw : ∀ i, w i ∈ F) (i : Coord n) : Q.gradient w i ∈ F :=
  F.add_mem (F.add_mem (F.sum_mem fun j _ => F.mul_mem (hc _) (hw j))
    (F.sum_mem fun j _ => F.mul_mem (hc _) (hw j))) (hc _)

theorem Quadric.secant {w u v : Coord n → L} {t : L}
    (hc : ∀ a : ℝ, algebraMap ℝ L a ∈ F) (hw : ∀ i, w i ∈ F) (hv : ∀ i, v i ∈ F)
    (hline : u = w + t • v) (h0 : Q.value w = 0) (h1 : Q.value u = 0)
    (ht : Q.gradient u ⬝ᵥ v ≠ 0) : ∀ i, u i ∈ F := by
  by_cases ht0 : t = 0
  · rw [hline, ht0, zero_smul, add_zero]
    exact hw
  have hb : w = u + (-t) • v := by rw [hline, neg_smul, add_neg_cancel_right]
  have ha : Q.form v v ≠ 0 := by
    intro he
    have hh := h0
    rw [hb, Q.expand, h1, he, zero_mul, zero_add, add_zero] at hh
    exact mul_ne_zero ht (neg_ne_zero.mpr ht0) hh
  have hvv : Q.form v v ∈ F := F.sum_mem fun i _ =>
    F.sum_mem fun j _ => F.mul_mem (F.mul_mem (hc _) (hv i)) (hv j)
  have hwv : Q.gradient w ⬝ᵥ v ∈ F :=
    F.sum_mem fun i _ => F.mul_mem (Q.gradient_mem hc hw i) (hv i)
  have he : t = -(Q.gradient w ⬝ᵥ v) / Q.form v v := by
    apply (eq_div_iff ha).mpr
    rw [hline, Q.expand, h0, add_zero] at h1
    apply mul_left_cancel₀ ht0
    linear_combination h1
  intro i
  rw [hline, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
  exact F.add_mem (hw i) (F.mul_mem (F.div_mem (F.neg_mem hwv) hvv) (hv i))

open MvPolynomial

theorem Quadric.disc_ne (Q : Quadric n) (hn : 1 ≤ n)
    {c : Vars n → L} (hc : AlgebraicIndependent ℝ c) : aeval c Q.disc ≠ (0 : L) := by
  intro hz
  have he : Q.disc = 0 := hc (hz.trans (map_zero _).symm)
  exact Q.not_dvd hn (he ▸ dvd_zero _)

omit [Algebra ℝ L] in
theorem root_from_disc [CharZero L] {a b d t : L}
    (ha : a ∈ F) (hb : b ∈ F) (hd : d ∈ F)
    (ht : a*t^2 + b*t + d = 0) (hne : b^2 - 4*a*d ≠ 0) :
    ∃ r : L, r^2 = b^2 - 4*a*d ∧ t ∈ insertRoot F r := by
  refine ⟨2*a*t+b,by linear_combination 4*a*ht,?_⟩
  have hle := le_insertRoot F (2*a*t+b)
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := by
      intro h
      simp [h,ha0] at hne
    have he : t = -d / b := by
      apply (eq_div_iff hb0).mpr
      rw [ha0, zero_mul, zero_add] at ht
      linear_combination ht
    exact hle (he.symm ▸ F.div_mem (F.neg_mem hd) hb)
  · have he : t = ((2*a*t+b) - b) / (2*a) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero ha0)]
      ring
    have htwo : (2 : L) ∈ F := by rw [← one_add_one_eq_two]; exact F.add_mem F.one_mem F.one_mem
    conv_rhs => rw [he]
    exact (insertRoot F _).div_mem ((insertRoot F _).sub_mem (root_mem _ _) (hle hb))
      (hle (F.mul_mem htwo ha))

end Ivrii.Formal
