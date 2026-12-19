module
public import TwoTermWeylLawLean.R9Ivrii.DisplayExtension

/-! ## Algebraicity and finite lifting of the height in the incoming chart -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K L T : Type} [Field K] [Field L] [Field T] [Algebra ℝ K] [Algebra ℝ L]
    [Algebra (PowerSeries K) T] {E D : Subfield L} {f : E →+* T}
    {p u : Axis n → L} {e : Axes n} {F : MvPolynomial (Axis n) ℝ}

theorem RayImage.algebraic (h : RayImage K f e p u) (hf : OverReals K f)
    (hz : MvPolynomial.aeval p F = 0) (hd : gradient F p ⬝ᵥ u ≠ 0) :
    IsAlgebraic E (p (e none)) := by
  obtain ⟨_,a,_,_,hu,_,ha,hb,_⟩ := h
  refine transverse_algebraic hf.mem (assemble_mem e hb E.zero_mem)
    (assemble_mem e ha E.one_mem) (on_line e p a) hz ?_
  intro h0
  exact hd (by rw [hu,dotProduct_smul,vector,h0,smul_zero])

variable [IsFractionRing (PowerSeries K) T] [IsAlgClosed K]

theorem RayImage.lift (h : RayImage K f e p u) (hf : OverReals K f)
    (hn : 1 ≤ n) (hr : ∀ x : L, x ^ 2 ≠ -1)
    (hz : MvPolynomial.aeval p F = 0) (hd : gradient F p ≠ 0)
    (hy : IsAlgebraic E (p (e none)))
    (he : D = (IntermediateField.adjoin E ({p (e none)} : Set L)).toSubfield)
    (hfit : Fits F (minpoly E (p (e none))).natDegree) :
    ∃ g : D →+* T, Extends f g ∧ ∃ (hm : p (e none) ∈ D) (x : PowerSeries K),
      g ⟨_,hm⟩ = algebraMap (PowerSeries K) T x := by
  obtain ⟨_,_,_,_,_,hg,ha,hb,ha',hb'⟩ := h
  exact extend_finite hn hr hf.mem ha hb hf.eq ha' hb' hg hz hd hy he hfit

end Ivrii.Formal.NullArc
