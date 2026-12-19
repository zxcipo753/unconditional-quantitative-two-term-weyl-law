module
public import TwoTermWeylLawLean.R9Ivrii.ResidualDescent

/-! ## The two rationality bounds, at zero and at infinity -/

@[expose] public section
noncomputable section
open Polynomial Set
namespace Ivrii.Formal

variable {L I : Type} [Field L] {M K : Subfield L} {y z : L} {p q : L[X]}
    {A B : I → Derivation ℤ L L} {a : I → L}

theorem rational_descent (ht : Transcendental M y) (ha : DiffClosed A M)
    (hb : DiffClosed B M) (hc : CommuteFamily A B) (hle : K ≤ M)
    (hk : ∀ n, ∀ c ∈ M, JointDegree A n c → c ∈ K)
    (hy : ∀ i, lineOp A B y i y = 0) (hm : z ∈ insertRoot M y)
    (hr : ∀ i, lineOp A B y i z = 0) : z ∈ insertRoot K y := by
  obtain ⟨p,q,hp,hq,hne,hz⟩ := rational_pair hm
  clear hm
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q z with
  | ind n ih =>
    by_cases h0 : q.coeff 0 = 0
    · have he := split_poly q h0
      have h1 : q.divX ≠ 0 := by
        intro h
        exact hne (he.trans (by rw [h,mul_zero]))
      have hl : q.divX.natDegree < n := by
        have hdeg := congrArg natDegree he
        rw [natDegree_X_mul h1,hn] at hdeg
        exact hdeg.symm ▸ Nat.lt_succ_self _
      have hi : ∀ i, lineOp A B y i (z*y) = 0 := by
        intro i
        rw [Derivation.leibniz,hy,hr,smul_zero,smul_zero,zero_add]
      rw [he,eval_mul,eval_X,← mul_assoc] at hz
      have hv := ih _ hl hi q.divX hq.divX h1 hz rfl
      have ht' := (insertRoot K y).div_mem hv (root_mem K y)
      rwa [mul_div_cancel_right₀ _ ht.ne_zero] at ht'
    · have hd := Over.const (M.inv_mem (hq 0))
      apply regular_descent ht ha hb hc hle hk (hp.mul hd) (hq.mul hd) _ _ hy hr
      · rw [mul_coeff_zero,coeff_C_zero,mul_inv_cancel₀ h0]
      · rw [eval_mul,eval_mul,← mul_assoc,hz]

def coordinateField (A : I → Derivation ℤ L L) (a : I → L) : Subfield L :=
  (IntermediateField.adjoin (stationary A) (range a)).toSubfield

theorem coord_mem (A : I → Derivation ℤ L L) (a : I → L) (i : I) :
    a i ∈ coordinateField A a := IntermediateField.subset_adjoin _ _ (mem_range_self i)

theorem stationary_le_coord (A : I → Derivation ℤ L L) (a : I → L) :
    stationary A ≤ coordinateField A a := by
  intro x hx
  exact (IntermediateField.adjoin (stationary A) (range a)).algebraMap_mem ⟨_,hx⟩

theorem pencil_descent [Fintype I] [DecidableEq I] [CharZero L]
    (ht : Transcendental M y) (ha : DiffClosed A M) (hb : DiffClosed B M)
    (hc : CommuteFamily A B) (hs : CommuteFamily A A)
    (hd : ∀ i j, A i (a j) = (Pi.single i 1 : I → L) j)
    (hy : ∀ i, lineOp A B y i y = 0) (hm : z ∈ insertRoot M y)
    (hr : ∀ i, lineOp A B y i z = 0) :
    z ∈ insertRoot (M ⊓ coordinateField A a) y := by
  apply rational_descent ht ha hb hc inf_le_left _ hy hm hr
  exact fun _ _ he hj => ⟨he,hj.mem hs hd (coord_mem A a) (stationary_le_coord A a)⟩

theorem insertRoot_le {F H : Subfield L} (h : F ≤ H) (hy : y ∈ H) :
    insertRoot F y ≤ H := by
  apply IntermediateField.adjoin_le_subfield
  · rintro _ ⟨u,rfl⟩
    exact h u.2
  · exact Set.singleton_subset_iff.mpr hy

theorem inverted_line (hy : y ≠ 0) (hr : ∀ i, lineOp A B y i z = 0) :
    ∀ i, lineOp B A y⁻¹ i z = 0 := by
  intro i
  have h := hr i
  rw [lineOp_apply,sub_eq_zero] at h
  rw [lineOp_apply,h,inv_mul_cancel_left₀ hy,sub_self]

theorem inverse_root (M : Subfield L) (y : L) : insertRoot M y⁻¹ = insertRoot M y := by
  apply le_antisymm
  · exact insertRoot_le (le_insertRoot _ _) ((insertRoot M y).inv_mem (root_mem M y))
  · apply insertRoot_le (le_insertRoot _ _)
    simpa using (insertRoot M y⁻¹).inv_mem (root_mem M y⁻¹)

end Ivrii.Formal
