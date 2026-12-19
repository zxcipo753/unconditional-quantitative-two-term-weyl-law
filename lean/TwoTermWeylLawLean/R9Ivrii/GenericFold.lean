module
public import TwoTermWeylLawLean.R9Ivrii.FoldSlope
public import TwoTermWeylLawLean.R9Ivrii.SliceDescent

/-! ## Ordinary grazing and dominance of the tangent line

Write T for the tangent slope, U for the tangent intercept. Along the
graph G(U) = -y G(T). Algebraic dependence of T and U would recover the
two independent position coordinates algebraically from T alone. -/

public section
noncomputable section
namespace Ivrii.Formal

variable {L : Type} [Field L] {K : Subfield L} {x y z : L}

theorem algebraic_of_mem {K : Subfield L} (h : x ∈ K) : IsAlgebraic K x :=
  isAlgebraic_algebraMap (A := L) (⟨_,h⟩ : K)

theorem two_independent (hy : Transcendental K y)
    (hx : Transcendental (insertRoot K y) x)
    (ha : IsAlgebraic (insertRoot K z) y) (hb : IsAlgebraic (insertRoot K z) x) : False := by
  have hz : IsAlgebraic (insertRoot K y) z := by
    by_contra hn
    exact powers_extend (le_insertRoot K y) hn hy (root_mem _ _) ha
  let F := insertRoot K y
  let H := IntermediateField.adjoin F ({z} : Set L)
  let _ : FiniteDimensional F H := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have hle : insertRoot K z ≤ H.toSubfield :=
    insertRoot_le ((le_insertRoot K y).trans (le_insertRoot F z)) (root_mem F z)
  exact hx ((algebraic_over_subfield (le_insertRoot F z)
    (fun _ h => algebraic_in_field (E := H) h) x).mp (algebraic_mono hle hb))

namespace RayPlane
variable {R : RayPlane L}

theorem curvature_ne (hy : R.D y y = 0) (hb : R.B y ≠ 0)
    (hx : Transcendental (insertRoot R.consts y) (R.x y)) :
    R.G y (R.slope y) ≠ 0 := by
  intro hz
  have ht := (common_G hb (slope_fixed hy hb)).mp hz
  have hu := (common_G hb (offset_fixed hy hb)).mp
    (by rw [offset_derivative hb,hz,mul_zero])
  apply hx
  apply algebraic_of_mem
  have h := (insertRoot R.consts y).add_mem (le_insertRoot _ _ hu)
    ((insertRoot R.consts y).mul_mem (root_mem _ _) (le_insertRoot _ _ ht))
  rwa [offset,sub_add_cancel] at h

theorem tangent_generic [CharZero L] (hy : R.D y y = 0) (hb : R.B y ≠ 0)
    (hx : Transcendental (insertRoot R.consts y) (R.x y)) :
    Transcendental R.consts (R.slope y) ∧
      Transcendental (insertRoot R.consts (R.slope y)) (R.offset y) := by
  let T := R.slope y
  let U := R.offset y
  let F := insertRoot R.consts T
  let G := R.G y
  have hG : ∀ v ∈ R.consts, G v = 0 := fun _ hv =>
    (common_G hb (R.C_fixed y hv)).mpr hv
  have hc := curvature_ne hy hb hx
  refine ⟨fun ha => hc (algebraic_is_constant ha G (fun v => hG _ v.2)),?_⟩
  intro hu
  let D := fun _ : Unit => (G T)⁻¹ • G
  have hd : DiffClosed D F := by
    apply diffClosed_adjoin
    · intro _ v
      change (G T)⁻¹ * G (v : L) ∈ F
      rw [hG _ v.2,mul_zero]
      exact F.zero_mem
    intro _ v hv
    rw [Set.mem_singleton_iff.mp hv]
    change (G T)⁻¹ * G T ∈ F
    rw [inv_mul_cancel₀ hc]
    exact F.one_mem
  let H := IntermediateField.adjoin F ({U} : Set L)
  let _ : FiniteDimensional F H := IntermediateField.adjoin.finiteDimensional hu.isIntegral
  have hm : y ∈ H := by
    have h' := hd.algebraic hu () _ (root_mem F U)
    change (G T)⁻¹ * R.G y (R.offset y) ∈ H at h'
    rw [offset_derivative hb,mul_left_comm,inv_mul_cancel₀ hc,mul_one] at h'
    simpa only [neg_neg] using H.neg_mem h'
  have he : R.x y ∈ H := by
    have h := H.add_mem (root_mem F U) (H.mul_mem hm (H.algebraMap_mem ⟨T,root_mem _ _⟩))
    change R.x y - y * T + y * T ∈ H at h
    rwa [sub_add_cancel] at h
  exact two_independent (R.height_free hb) hx (z := T)
    (algebraic_in_field (E := H) hm) (algebraic_in_field (E := H) he)

end RayPlane
end Ivrii.Formal
