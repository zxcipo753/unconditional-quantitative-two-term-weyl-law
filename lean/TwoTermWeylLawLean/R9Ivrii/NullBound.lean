module
public import TwoTermWeylLawLean.R9Ivrii.NullParameters

/-! ## The generic section bounds every null line in the chart -/

@[expose] public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc

variable {I K : Type} [Field K] [Algebra ℝ K] {n : ℕ}
    {a b : Fin n → K} {e : Axes n}

def sectionDegree (e : Axes n) (P : MvPolynomial (Axis n) ℝ) (a b : Fin n → K) :=
  (restrict (foot e b) (vector e a) P).natDegree

def parameterSection (e : Axes n) (P : MvPolynomial (Axis n) ℝ) :
    Polynomial (MvPolynomial (Vars n) ℝ) :=
  restrict (foot e fun i => MvPolynomial.X (.inr i))
    (vector e fun i => MvPolynomial.X (.inl i)) P

theorem parameter_eval (e : Axes n) (P : MvPolynomial (Axis n) ℝ) (a b : Fin n → K) :
    (parameterSection e P).map (MvPolynomial.aeval (Sum.elim a b)).toRingHom =
      restrict (foot e b) (vector e a) P := by
  let f := (MvPolynomial.aeval (Sum.elim a b) (R := ℝ)).toRingHom
  have hf : ∀ r, f (algebraMap ℝ (MvPolynomial (Vars n) ℝ) r) = algebraMap ℝ K r :=
    (MvPolynomial.aeval (Sum.elim a b)).commutes
  have hx : f ∘ (fun i : Fin n => MvPolynomial.X (.inr i)) = b := by
    funext i
    simp [f]
  have hv : f ∘ (fun i : Fin n => MvPolynomial.X (.inl i)) = a := by
    funext i
    simp [f]
  unfold parameterSection
  rw [restrict_map hf,show f ∘ foot e (fun i => MvPolynomial.X (.inr i)) = _ from
    funext (map_foot e f _),show f ∘ vector e (fun i => MvPolynomial.X (.inl i)) = _ from
      funext (map_vector e f _),hx,hv]

theorem Generic.bound (h : Generic a b) (hn : 1 ≤ n) (e : Axes n)
    (P : MvPolynomial (Axis n) ℝ) {c : Fin n → K} (hc : cone c = 0) (d : Fin n → K) :
    sectionDegree e P c d ≤ sectionDegree e P a b := by
  unfold sectionDegree
  rw [← parameter_eval,← parameter_eval]
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  have ht := coeff_eq_zero_of_natDegree_lt hi
  rw [coeff_map] at ht ⊢
  exact h.identity hn ht hc d

theorem line_value (P : MvPolynomial I ℝ) (x u : I → K) (t : K) :
    eval t (restrict x u P) = MvPolynomial.aeval (x + t • u) P :=
  restrict_eval (f := RingHom.id K) (fun _ => rfl) (fun _ => rfl) P

theorem shift_section (P : MvPolynomial I ℝ) (x u : I → K) (y z : K) :
    restrict (x + y • u) (z • u) P = (restrict x u P).comp (C y + X * C z) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  apply Polynomial.funext
  intro t
  rw [eval_comp,eval_add,eval_C,eval_mul,eval_X,eval_C,line_value,line_value,
    add_smul,mul_smul,add_assoc]

theorem Generic.direction_bound (h : Generic a b) (hn : 1 ≤ n)
    (P : MvPolynomial (Axis n) ℝ) {v : Axis n → K} (hv : v ⬝ᵥ v = 0)
    (hnz : v (e none) ≠ 0) (x : Axis n → K) :
    (restrict x v P).natDegree ≤ sectionDegree e P a b := by
  obtain ⟨c,hc⟩ := normalize (isUnit_iff_ne_zero.mpr hnz)
  have hnull : cone c = 0 := by
    rw [hc,smul_dotProduct,dotProduct_smul,square_vector,smul_eq_mul,smul_eq_mul] at hv
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hnz)).resolve_left hnz
  have he := shift_section P (foot e (offset e x c)) (vector e c) (x (e none)) (v (e none))
  rw [on_line,← hc] at he
  rw [he]
  have hl : (C (x (e none)) + X * C (v (e none))).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
  exact natDegree_comp_le.trans ((Nat.mul_le_mul (h.bound hn e P hnull _) hl).trans
    (Nat.mul_one _).le)

end Ivrii.Formal.NullArc
