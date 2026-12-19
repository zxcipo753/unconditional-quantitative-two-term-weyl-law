module
public import TwoTermWeylLawLean.R9Ivrii.PencilConstants

/-! ## A basis of phase derivations adapted to the line coordinates -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ}

def TotalFrame (W : Vars n → Weights n) : Prop :=
  ∀ w : Weights n, ∃ b : Vars n → R n, ∀ f : R n, vary w f = ∑ i, b i * vary (W i) f

theorem coordinate_frame (c : Vars n → R n)
    (h : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    ∃ W : Vars n → Weights n, TotalFrame W ∧ ∀ i j,
      vary (W i) (c j) = (Pi.single i 1 : Weights n) j := by
  let A : Matrix (Vars n) (Vars n) (R n) := Matrix.of fun i j => pderiv j (c i)
  have ha : IsUnit A.det := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, RingHom.map_det]
    exact h
  let W : Vars n → Weights n := fun i => A⁻¹.mulVec (Pi.single i 1)
  refine ⟨W,?_,?_⟩
  · intro w
    let b := A.mulVec w
    have he : A⁻¹.mulVec b = w := by
      rw [show b = A.mulVec w from rfl,Matrix.mulVec_mulVec,A.nonsing_inv_mul ha,
        Matrix.one_mulVec]
    refine ⟨b,fun f => ?_⟩
    simp only [vary_apply,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [W,Matrix.mulVec_single_one,Matrix.col_apply,← mul_assoc,
      ← Finset.sum_mul]
    rw [← dotProduct, dotProduct_comm b]
    exact congrArg (· * pderiv j f) (congrFun he.symm j)
  · intro i j
    have hw : A.mulVec (W i) = Pi.single i 1 := by
      unfold W
      rw [Matrix.mulVec_mulVec,A.mul_nonsing_inv ha,Matrix.one_mulVec]
    rw [vary_apply]
    exact (dotProduct_comm (W i) (A j)).trans (congrFun hw j)

variable {L : Type} [Field L] {σ : Type} {D : σ → Derivation ℤ L L}

def DiffClosed (D : σ → Derivation ℤ L L) (F : Subfield L) : Prop :=
  ∀ i, ∀ x ∈ F, D i x ∈ F

theorem diffClosed_adjoin {K : Type} [Field K] [Algebra K L] {s : Set L}
    (hk : ∀ i, ∀ r : K, D i (algebraMap K L r) ∈ IntermediateField.adjoin K s)
    (hs : ∀ i, ∀ x ∈ s, D i x ∈ IntermediateField.adjoin K s) :
    DiffClosed D (IntermediateField.adjoin K s).toSubfield := by
  let F := (IntermediateField.adjoin K s).toSubfield
  intro i x hx
  change x ∈ IntermediateField.adjoin K s at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hs i x hx
  | algebraMap r => exact hk i r
  | add x y _ _ h1 h2 => rw [map_add]; exact F.add_mem h1 h2
  | inv x hx h1 =>
    rw [Derivation.leibniz_inv,smul_eq_mul]
    exact F.mul_mem (F.neg_mem (F.pow_mem (F.inv_mem hx) _)) h1
  | mul x y hx hy h1 h2 =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact F.add_mem (F.mul_mem hx h2) (F.mul_mem hy h1)

end Ivrii.Formal
