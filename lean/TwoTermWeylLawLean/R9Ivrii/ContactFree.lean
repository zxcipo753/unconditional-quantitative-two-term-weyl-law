module
public import TwoTermWeylLawLean.R9Ivrii.ComplexFree
public import TwoTermWeylLawLean.R9Ivrii.PivotWord
public import TwoTermWeylLawLean.R9Ivrii.SecondFree

/-! # Freeness and redundancy at nonalgebraic contacts -/

public section
noncomputable section
namespace Ivrii.Formal
open NullArc MvPowerSeries

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}

local notation "ι" => algebraMap (R n) (PhaseFrac n)
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

theorem Valid.free_last (h : Valid (q+1) P) (hs : Start P e c)
    (ht : Start (P.suffix q) a b) (hf : FreeCut (PhaseFrac n) c P q) :
    FreeOver (lineField ℂ φ b).toSubfield
      (pathField ℂ φ b 1 (P.suffix q)).toSubfield
      (pathField ℂ φ c q P).toSubfield := by
  rw [lineField_complex_eq, pathField_complex_eq, pathField_complex_eq]
  apply FreeOver.complexify
  have hb : constantCoeff (P.u q (a none)) ≠ 0 := ht.first
  have hk : P.u q (a none) ≠ 0 := fun hz => hb (by rw [hz,map_zero])
  have hl := incident_shift_coordinates h (a := a) (b := b) ht.chart
  have hy := hs.free_height (PhaseFrac n) h hf hk
  obtain ⟨hle,hd,_⟩ := free_incidence (PhaseFrac n) h hs.first hs.chart hs.jac hb hl ht.jac hy
  have hi := (individual_criterion (PhaseFrac n) (h.unit q (Nat.le_succ q))
    (h.incidence q (Nat.lt_succ_self _)) (h.transverse q (Nat.lt_succ_self _))
    hb hl ht.jac).mp (fun hx => hy (algebraic_mono hle hx))
  have hr := nonalgebraic_step_closed (PhaseFrac n) (q := 0)
    (h.suffix (i := q) (k := 1) le_rfl) ht.first ht.chart ht.jac hi
  dsimp only at hr
  rw [path_zero] at hr
  have he : (pathField ℝ ι b 1 (P.suffix q)).toSubfield =
      ((P.graph q).markField ι (lineField ℝ ι b).toSubfield (P.p (q+1))).toSubfield := by
    rw [path_succ _ _ _ _ 0,path_zero]
    rfl
  have hk' : (lineField ℝ ι b).toSubfield ≤ (pathField ℝ ι b 1 (P.suffix q)).toSubfield :=
    line_le_path
  change ∀ x ∈ (pathField ℝ ι b 1 (P.suffix q)).toSubfield,
    IsAlgebraic (lineField ℝ ι b).toSubfield x → x ∈ (lineField ℝ ι b).toSubfield at hr
  rw [he] at hk' hr ⊢
  exact ⟨hk',hle,hr,hd.symm⟩

theorem Valid.free_or_redundant (h : Valid (q+1) P) (hs : Start P e c)
    (ht : Start (P.suffix q) a b) (hna : (P.graph q).nonalgebraic) :
    FreeOver (lineField ℂ φ b).toSubfield
      (pathField ℂ φ b 1 (P.suffix q)).toSubfield
      (pathField ℂ φ c q P).toSubfield ∨
    (pathField ℂ φ c (q+1) P).toSubfield = (pathField ℂ φ c q P).toSubfield := by
  by_cases hf : FreeCut (PhaseFrac n) c P q
  · exact .inl (h.free_last hs ht hf)
  right
  have hk : P.u q (a none) ≠ 0 := by
    intro hz
    have hb : constantCoeff (P.u q (a none)) ≠ 0 := ht.first
    exact hb (by rw [hz,map_zero])
  rw [pathField_complex_eq,pathField_complex_eq]
  apply congrArg (complexifySubfield n)
  apply nonalgebraic_dependent_step (PhaseFrac n) h hs.first hs.chart hs.jac
    ((h.nonalgebraic_at (Nat.lt_succ_self q)).mp hna) hk
  exact Classical.byContradiction fun ht => hf ⟨_,ht⟩

theorem Valid.free_second (h : Valid 2 P) (hs : Start P e c)
    (ht : Start (P.suffix 1) a b) (hna : (P.graph 1).nonalgebraic) (hd : P.travel 1 ≠ 0) :
    FreeOver (lineField ℂ φ b).toSubfield
      (pathField ℂ φ b 1 (P.suffix 1)).toSubfield
      (pathField ℂ φ c 1 P).toSubfield := by
  have hb : constantCoeff (P.u 1 (a none)) ≠ 0 := ht.first
  have hk : P.u 1 (a none) ≠ 0 := fun hz => hb (by rw [hz,map_zero])
  exact h.free_last hs ht ⟨_,transcendental_second (PhaseFrac n) h hs.first hs.chart hs.jac
    hd ((h.nonalgebraic_at (by decide : 1 < 2)).mp hna) hk⟩

end Ivrii.Formal
