module
public import TwoTermWeylLawLean.R9Ivrii.PartialJetRecovery

/-! ## A finite pencil-stable base supporting the conjugate height -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {L : Type} [Field L] {n : ℕ} {S : Set L}
    {E : Subfield L} {D : Vars n → Derivation ℤ L L} {y : L} {z : AlgebraicClosure L}

theorem closure_algebraic_mono {F H : Subfield L} (hle : F ≤ H)
    (ha : IsAlgebraic F z) : IsAlgebraic H z := by
  let _ : Algebra F H := (Subfield.inclusion hle).toAlgebra
  let htw : IsScalarTower F H (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact @IsAlgebraic.tower_top F H (AlgebraicClosure L) _ _ _ _ _ _ htw z ha

theorem finite_pencil_base (hd : DiffClosed D E) (hy : y ∈ S)
    (hp : ∀ t ∈ S, ∀ i, pencilOp D y i t = 0)
    (hz : IsAlgebraic (generated E S) z) :
    ∃ U : Set L, U.Finite ∧ U ⊆ S ∧ y ∈ generated E U ∧
      IsAlgebraic (generated E U) z ∧ DiffClosed (pencilOp D y) (generated E U) := by
  obtain ⟨V,hv,hs,ha⟩ := finite_coefficient_field hz
  let U := insert y V
  let H := generated E U
  have hu : U ⊆ S := insert_subset hy hs
  have he : E ≤ H := le_generated _ _
  have hm : y ∈ H := generated_mem _ (mem_insert _ _)
  have hvh : generated E V ≤ H := generated_le he
    (fun _ ht => generated_mem _ (mem_insert_of_mem _ ht))
  have ht := closure_algebraic_mono hvh ha
  refine ⟨U,hv.insert _,hu,hm,ht,?_⟩
  apply diffClosed_adjoin
  · intro i r
    rw [pencilOp_apply]
    exact H.sub_mem (he (hd _ _ r.2)) (H.mul_mem hm (he (hd _ _ r.2)))
  · intro i t ht'
    rw [hp t (hu ht')]
    exact H.zero_mem

end Ivrii.Formal
