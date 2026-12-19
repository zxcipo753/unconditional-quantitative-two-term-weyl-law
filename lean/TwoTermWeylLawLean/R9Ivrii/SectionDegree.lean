module
public import TwoTermWeylLawLean.R9Ivrii.NullPlane

/-! ## At most half the degree escapes to infinity along a generic null line -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra ℝ K] [Algebra ℝ L]
    {a b : Fin n → K} {P : MvPolynomial (Axis n) ℝ}

theorem Generic.half_degree (h : Generic a b) (hn : 1 ≤ n) (e : Axes n)
    (P : MvPolynomial (Axis n) ℝ) :
    P.totalDegree ≤ 2 * sectionDegree e P a b := by
  by_cases hp : P = 0
  · simp [hp]
  have hu : vector e a (e none) = 1 := by simp [vector]
  obtain ⟨s,t,hs,ht,h1,h2,h3⟩ := null_diagonal hp hu ((square_vector e a).trans h.null)
  obtain ⟨hd,he⟩ := restrict_top 0 (s+t) P
  have heq := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd (he.trans_ne h3)
  rw [two_mul,← heq]
  exact diagonal_degree (h.direction_bound hn P hs h1) (h.direction_bound hn P ht h2)

theorem Generic.full_degree (h : Generic a b) (hn : 1 ≤ n) (e : Axes n)
    (hp : NonCircular P) : sectionDegree e P a b = P.totalDegree := by
  obtain ⟨hd,he⟩ := restrict_top (foot e b) (vector e a) P
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd (he.trans_ne
    ((h.top_criterion hn e P).mpr hp))

theorem regular_positive {q : Axis n → L} (hd : gradient P q ≠ 0) : 0 < P.totalDegree := by
  by_contra! h
  have hp := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  apply hd
  funext i
  rw [gradient,hp,MvPolynomial.pderiv_C,map_zero,Pi.zero_apply]

def Fits (P : MvPolynomial (Axis n) ℝ) (m : ℕ) : Prop :=
  NonCircular P ∨ P.totalDegree < 2*m

theorem Generic.degree_room (h : Generic a b) (hn : 1 ≤ n) (e : Axes n)
    {q : Axis n → L} (hd : gradient P q ≠ 0) {m : ℕ} (hm : 0 < m) (hf : Fits P m) :
    0 < sectionDegree e P a b ∧ P.totalDegree < sectionDegree e P a b + m := by
  have hh := h.half_degree hn e P
  have hh' := regular_positive hd
  rcases hf with h'|h'
  · rw [h.full_degree hn e h']
    omega
  · omega

end Ivrii.Formal.NullArc
