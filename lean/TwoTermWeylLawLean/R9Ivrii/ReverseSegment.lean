module
public import TwoTermWeylLawLean.R9Ivrii.ReciprocalStep

/-! ## A reverse prefix is the field of the corresponding forward suffix -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q s j : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}

theorem reverse_segment_marks (P : Path n) (hj : j+s=q) :
    marks ((P.suffix j).back s) s = marks (P.back q) s := by
  ext z
  unfold marks
  simp only [mem_ofPred_eq]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rw [(P.suffix j).back_contact hi,P.back_contact (by omega : i < q)]
  simp only [Path.back,Path.suffix,show j+(s-(i+1)) = q-(i+1) by omega,
    show j+(s-(i+1)+1) = q-(i+1)+1 by omega]

variable (L : Type) [Field L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem reverse_segment (h : Valid q P) (hj : j+s=q)
    (he : constantCoeff (P.u j (e none)) ≠ 0)
    (ha : ∀ i, P.u j (e (some i)) = c (.inl i) * P.u j (e none) ∧
      P.p j (e (some i)) = c (.inr i) + c (.inl i) * P.p j (e none))
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none)) :
    let ι := algebraMap (R n) L
    pathField ℝ ι c s (P.suffix j) = pathField ℝ ι b s (P.back q) := by
  intro ι
  have hv := h.suffix (i := j) (k := s) hj.le
  have hf : constantCoeff ((P.suffix j).u s (a none)) ≠ 0 := by
    simpa only [Path.suffix,hj] using hb
  have heq := (reversed_field L (c := c) (d := b) hv he ha hf
    (fun i => by simpa only [Path.suffix,hj] using hl i)).1
  rw [heq,pathField,pathField,reverse_segment_marks P hj]

end Ivrii.Formal
