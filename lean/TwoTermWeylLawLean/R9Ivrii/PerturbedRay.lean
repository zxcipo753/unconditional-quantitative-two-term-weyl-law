module
public import TwoTermWeylLawLean.R9Ivrii.GenericCenter

/-! ## A first-order crossing of the isotropic divisor with free line coordinates -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K : Type} [Field K] [Algebra ℝ K] {a b : Fin n → K}

def perturb (r : Fin n) (a : Fin n → K) : Fin n → PowerSeries K :=
  fill r (C ∘ others r a) (C (a r) + X)

def energy (v : Fin n → PowerSeries K) := 1 + ∑ i, v i ^ 2

omit [Algebra ℝ K] in
theorem perturb_origin (r : Fin n) (a : Fin n → K) :
    constantCoeff ∘ perturb r a = a := by
  funext i
  by_cases hi : i = r
  · subst i; simp [perturb]
  · simp [perturb,fill,hi,others]

theorem perturb_free (r : Fin n) (h : Generic a b) :
    AlgebraicIndependent ℝ (Sum.elim (perturb r a) (C ∘ b)) := by
  let p : Vars n → Unit ⊕ (Others r ⊕ Fin n) :=
    Sum.elim (fill r (fun j => .inr (.inl j)) (.inl ())) (fun j => .inr (.inr j))
  let q : Unit ⊕ (Others r ⊕ Fin n) → Vars n :=
    Sum.elim (fun _ => .inl r) (Sum.elim (fun i => .inl i.val) Sum.inr)
  have hp : Function.LeftInverse q p := by
    rintro (i|i)
    · by_cases hi : i = r <;> simp [p,q,fill,hi]
    · rfl
  have ht := (independent_variable (h.free r) (a r)).comp p hp.injective
  convert ht using 1
  funext j
  rcases j with (i|i)
  · by_cases hi : i = r <;> simp [p,perturb,short,others,fill,hi]
  · rfl

theorem energy_perturb (r : Fin n) (h : Generic a b) :
    energy (perturb r a) = (C (a r) + X) ^ 2 - C (a r) ^ 2 := by
  have hc := congrArg (C : K →+* PowerSeries K) h.null
  rw [cone,split r,map_add,map_one,map_add,map_pow,map_sum,map_zero] at hc
  simp only [map_pow] at hc
  rw [energy,← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    Finset.sum_subtype _ (p := fun i => i ≠ r) (fun i => by simp)]
  simp only [perturb,fill_rest,fill_self,Function.comp_apply,others]
  linear_combination hc

theorem energy_simple (r : Fin n) (h : Generic a b) :
    constantCoeff (energy (perturb r a)) = 0 ∧ coeff 1 (energy (perturb r a)) ≠ 0 := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  rw [energy_perturb r h]
  constructor
  · simp
  · simp only [pow_two,map_sub,coeff_one_mul,map_add,constantCoeff_C,constantCoeff_X,
      coeff_one_X,coeff_C_of_ne_zero (by decide : 1 ≠ 0)]
    simpa [← two_mul] using mul_ne_zero (two_ne_zero (α := K)) (h.nonzero r)

end Ivrii.Formal.NullArc
