module
public import TwoTermWeylLawLean.R9Ivrii.PhaseConstants

/-! ## Descending a constant rational function at a transcendental height -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal

variable {L : Type} [Field L] {F M : Subfield L} {x y : L}

theorem transcendental_adjoin (ht : Transcendental F y) (ha : IsAlgebraic F x) :
    Transcendental (insertRoot F x) y := by
  let E := IntermediateField.adjoin F ({x} : Set L)
  let _ : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  intro h
  change IsAlgebraic E y at h
  exact ht (h.restrictScalars F)

theorem specialize_height (hle : F ≤ M) (ht : Transcendental M y)
    (hx : x ∈ M) (hm : x ∈ insertRoot F y) : x ∈ F := by
  obtain ⟨p,q,hp,hq,hn,he⟩ := rational_pair hm
  have hv := ((Over.const hx |>.mul (hq.mono hle)).sub (hp.mono hle))
  have hi := sub_eq_zero.mp (hv.eval_trans ht (by rw [eval_sub,eval_mul,eval_C,he,sub_self]))
  have hh := congrArg (fun t : L[X] => t.coeff q.natDegree) hi
  simp only [coeff_C_mul,coeff_natDegree] at hh
  rw [(eq_div_iff (leadingCoeff_ne_zero.mpr hn)).mpr hh]
  exact F.div_mem (hp _) (hq _)

theorem height_descent {I : Type} {D : I → Derivation ℤ L L}
    (hle : F ≤ M) (ht : Transcendental M y)
    (hd : DiffClosed D (insertRoot M y))
    (hc : ∀ z ∈ insertRoot M y, (∀ i, D i z = 0) → z ∈ insertRoot F y)
    (hx : x ∈ M)
    (hg : x ∈ IntermediateField.adjoin (insertRoot F y) (stationary D : Set L)) : x ∈ F := by
  have hl : insertRoot F y ≤ insertRoot M y :=
    insertRoot_le (hle.trans (le_insertRoot M y)) (root_mem M y)
  exact specialize_height hle ht hx (constants_descent hl hd hc (le_insertRoot M y hx) hg)

end Ivrii.Formal
