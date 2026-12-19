module
public import TwoTermWeylLawLean.R9Ivrii.PlaneSecant
public import TwoTermWeylLawLean.R9Ivrii.PairChordSquare
import Mathlib.Tactic.Ring

/-! ## No orientation root at two planar contacts

Rational recovery of the second height recovers its entire jet by
differential closure. This reduces the planar case to a single mark. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {P : Path 1} {e : Axes 1} {c : Vars 1 → R 1}
    (L : Type) [Field L] [CharZero L] [Algebra (R 1) L] [IsFractionRing (R 1) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R 1) L]

theorem plane_two_marks (h : Valid 2 P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hc : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0) :
    let ι := algebraMap (R 1) L
    scale ι (P.u 0) e ∉ pathField ℝ ι c 2 P := by
  intro ι hx
  let K := (algebraMap ℝ L).fieldRange
  let F := (pathField ℝ ι c 1 P).toSubfield
  have hle : K ≤ F := by
    intro x hx'
    obtain ⟨r,rfl⟩ := RingHom.mem_fieldRange.mp hx'
    exact (pathField ℝ ι c 1 P).algebraMap_mem r
  have ht := (pair_root L le_rfl h he ha hc hx).1
  have hs := pair_chord_square L h ht he ha hx
  have hr := pair_chord L h ht
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  obtain ⟨d,b,hb,hl,hj⟩ := (h.full_at 1 (by decide)).independent
  let a := d none
  let k := d (some 0)
  let m := ι (b (.inl 0))
  have hab : a ≠ k := by simp [a,k]
  have hm : m ∉ K := by
    intro hm'
    obtain ⟨r,he'⟩ := RingHom.mem_fieldRange.mp hm'
    have h1 : b (.inl 0) = C r := inj (he'.symm.trans (phase_constants 1 L r).symm)
    apply hj.transcendental (.inl 0)
    rw [h1,c_eq_algebraMap]
    exact isAlgebraic_algebraMap (A := R 1) r
  have mk : ContainsMarks ι F 1 P := path_contains (K := ℝ)
    (fun r => ⟨r,phase_constants 1 L r⟩)
  have hp : CoordsIn ι F (P.p 1) := mk.position 0 (by decide)
  obtain ⟨_,hu,hn⟩ := path_incoming (q := 1) h inj (K := ℝ)
    (fun r => ⟨r,phase_constants 1 L r⟩) he ha
  have hm' : m ∈ F := ray_coordinates_mem inj (hp.anchor _) hu hn hb hl (.inl 0)
  have hka : P.u 1 a ≠ 0 := fun h' => hb (by rw [show P.u 1 (d none) = 0 from h',map_zero])
  have hkb : P.u 1 k = b (.inl 0) * P.u 1 a := (hl 0).1
  have hv (j) : ι (P.p 2 j) - ι (P.p 1 j) = ι (P.travel 1) * ι (P.u 1 j) := by
    rw [show P.p 2 = _ from h.line 1 (by decide),Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,map_add,map_mul,add_sub_cancel_left]
  have hxy : ι (P.p 2 k) - ι (P.p 1 k) = m * (ι (P.p 2 a) - ι (P.p 1 a)) := by
    rw [hv,hv,hkb,map_mul,mul_left_comm]
  have hz : ι (P.p 2 a) - ι (P.p 1 a) ≠ 0 := by
    rw [hv,← map_mul]
    exact fun he' => mul_ne_zero ht hka (inj (he'.trans (map_zero ι).symm))
  have hy := hr.secant hs hab hle hm hm' hp hxy hz
  have h2 : IsAlgebraic F (ι (P.p 2 a)) := isAlgebraic_algebraMap (A := L) (⟨_,hy⟩ : F)
  have heq := (algebraic_step (q := 1) L h he ha hc hka h2).1
  change (pathField ℝ ι c 2 P).toSubfield = insertRoot F (ι (P.p 2 a)) at heq
  change scale ι (P.u 0) e ∈ (pathField ℝ ι c 2 P).toSubfield at hx
  rw [heq] at hx
  exact single_mark_nonsquare L le_rfl (h.prefix (by decide)) he ha
    (insertRoot_le le_rfl hy hx)

end Ivrii.Formal
