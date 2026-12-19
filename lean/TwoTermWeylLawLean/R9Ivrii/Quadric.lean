module
public import TwoTermWeylLawLean.R9Ivrii.Isotropic
import Mathlib.Tactic.Ring

/-! ## Discriminants restricted to pencils through real smooth points

Write a quadratic polynomial relative to a smooth point p on its zero set.
The constant term is zero and the gradient at p is nonzero. No hypothesis
on the rank of the quadratic part or the position of p is necessary.
The parameter on a line is height relative to the height of p.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal

abbrev Coord (n : ℕ) := Option (Fin n)
abbrev LineVector (n : ℕ) := Coord n → Pol n

structure Quadric (n : ℕ) where
  point : Coord n → ℝ
  grad : Coord n → ℝ
  reg : grad ≠ 0
  coeff : Coord n → Coord n → ℝ

variable {n : ℕ}

def slopeVec (n : ℕ) : LineVector n
  | none => 1
  | some i => X (.inl i)

def Quadric.base (Q : Quadric n) : LineVector n
  | none => 0
  | some i => X (.inr i) + C (Q.point none) * X (.inl i) - C (Q.point (some i))

def Quadric.linear (Q : Quadric n) (v : LineVector n) : Pol n :=
  ∑ i, C (Q.grad i) * v i

def Quadric.bilin (Q : Quadric n) (v w : LineVector n) : Pol n :=
  ∑ i, ∑ j, C (Q.coeff i j) * v i * w j

def Quadric.lead (Q : Quadric n) := Q.bilin (slopeVec n) (slopeVec n)

def Quadric.middle (Q : Quadric n) :=
  Q.bilin Q.base (slopeVec n) + Q.bilin (slopeVec n) Q.base + Q.linear (slopeVec n)

def Quadric.const (Q : Quadric n) := Q.bilin Q.base Q.base + Q.linear Q.base

def Quadric.disc (Q : Quadric n) := Q.middle ^ 2 - 4 * Q.lead * Q.const

theorem Quadric.restrict_line (Q : Quadric n) (t : Pol n) :
    let w := Q.base + t • slopeVec n
    Q.bilin w w + Q.linear w = Q.lead * t ^ 2 + Q.middle * t + Q.const := by
  dsimp only [lead, middle, const]
  have hl : Q.linear (Q.base + t • slopeVec n) =
      Q.linear Q.base + Q.linear (slopeVec n) * t := by
    simp only [linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  have hb : Q.bilin (Q.base + t • slopeVec n) (Q.base + t • slopeVec n) =
      Q.bilin (slopeVec n) (slopeVec n) * t ^ 2 +
        (Q.bilin Q.base (slopeVec n) + Q.bilin (slopeVec n) Q.base) * t +
        Q.bilin Q.base Q.base := by
    simp only [bilin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    apply Finset.sum_congr rfl
    intros
    ring
  rw [hl, hb]
  ring

def Quadric.pencil (Q : Quadric n) : Pol n →ₐ[ℝ] Pol n :=
  aeval (Sum.elim (fun i => X (.inl i)) fun i =>
    C (Q.point (some i)) - C (Q.point none) * X (.inl i))

theorem Quadric.pencil_slope (Q : Quadric n) (i : Coord n) :
    Q.pencil (slopeVec n i) = slopeVec n i := by
  cases i <;> simp [pencil, slopeVec]

theorem Quadric.pencil_iso (Q : Quadric n) : Q.pencil (iso n) = iso n := by
  simp [pencil, iso, directionPoly]

theorem Quadric.pencil_base (Q : Quadric n) (i : Coord n) :
    Q.pencil (Q.base i) = 0 := by
  cases i <;> simp [pencil, base, algebraMap_eq]

theorem Quadric.pencil_disc (Q : Quadric n) :
    Q.pencil Q.disc = Q.linear (slopeVec n) ^ 2 := by
  have hc (r : ℝ) : Q.pencil (C r) = C r := Q.pencil.commutes r
  simp only [disc, lead, middle, const, linear, bilin, map_sub, map_add, map_mul, map_pow,
    map_sum, hc, pencil_slope, pencil_base, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, sub_zero]

theorem Quadric.linear_degree (Q : Quadric n) :
    (Q.linear (slopeVec n)).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  cases i <;> simp [slopeVec]

theorem Quadric.linear_ne (Q : Quadric n) : Q.linear (slopeVec n) ≠ 0 := by
  intro he
  rw [linear, Fintype.sum_option] at he
  have hz := congrArg (eval (0 : Vars n → ℝ)) he
  simp [slopeVec] at hz
  apply Q.reg
  funext i
  cases i with
  | none => exact hz
  | some i =>
    have hi := congrArg (pderiv (Sum.inl i : Vars n)) he
    simp only [slopeVec, mul_one, pderiv_C, map_zero, map_add, zero_add, map_sum,
      pderiv_mul, zero_mul] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using congrArg (eval (0 : Vars n → ℝ)) hi
    · intro j _ hj
      rw [pderiv_X_of_ne (by simpa), mul_zero]
    · simp

theorem Quadric.not_dvd (Q : Quadric n) (hn : 1 ≤ n) : ¬iso n ∣ Q.disc := by
  intro hd
  have hh := map_dvd Q.pencil hd
  rw [Q.pencil_iso, Q.pencil_disc] at hh
  obtain ⟨g,hg⟩ := (iso_prime hn).dvd_of_dvd_pow hh
  have hgne : g ≠ 0 := fun h => Q.linear_ne (by rw [hg, h, mul_zero])
  have hdeg := Q.linear_degree
  rw [hg, totalDegree_mul_of_isDomain (iso_ne _) hgne, iso_degree hn] at hdeg
  omega

end Ivrii.Formal
