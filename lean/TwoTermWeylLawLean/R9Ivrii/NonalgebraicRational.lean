module
public import TwoTermWeylLawLean.R9Ivrii.PencilConjugate

/-! ## A dependent nonalgebraic contact is rational over the preceding marks (§4.2)

No bound on the transcendence degree of the individual jet field is needed.
The reversed shortest dependent segment supplies the conjugate comparison. -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem nonalgebraic_height_rational (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0)
    (ht : AlgebraicIndependent ℝ (P.p (q+1))) :
    let ι := algebraMap (R n) L
    let y := ι (P.p (q+1) (a none))
    IsAlgebraic (pathField ℝ ι c q P).toSubfield y →
      y ∈ (pathField ℝ ι c q P).toSubfield := by
  intro ι y hd
  by_contra hn
  have hk : P.u q (a none) ≠ 0 := fun hz => hb (by rw [hz,map_zero])
  obtain ⟨s,hs,hfree,_,_,_,hT,hy,σ,hne,hz,hσ⟩ :=
    dependent_conjugate L h he ha hb hl hj hk ht hd hn
  let Rv := P.back q
  let E := (pathField ℝ ι b s Rv).toSubfield
  let EA := (pathField ℝ ι b (s+1) Rv).toSubfield
  let T := (P.graph q).markField ι EA (P.p (q+1))
  let v : T := ⟨y,hy⟩
  let S := range (ι ∘ P.p (q+1)) ∪ range (ι ∘ (P.graph q).jet (P.p (q+1)))
  obtain ⟨W,D,hW,hD,hc,hs'⟩ :=
    stable_prefixes L (h.prefix (Nat.le_succ q)).back hb hl hj
  have H : LineSystem D (ι ∘ b) E := by
    refine ⟨frame_commute hW hD hc,hc,fun i => ?_,hs' s hs.le,?_⟩
    · exact line_le_path (IntermediateField.subset_adjoin _ _ (mem_range_self i))
    · intro z hz'
      obtain ⟨r,hr⟩ := frame_constants hW hD hz'
      rw [hr,phase_constants]
      exact (pathField ℝ ι b s Rv).algebraMap_mem r
  have hq := Nat.lt_succ_self q
  obtain ⟨hp,hj'⟩ := pencilOp_fixes (IsFractionRing.injective (R n) L)
    (h.incidence q hq) (h.transverse q hq) hb (incident_shift_coordinates h hl) hD hc
  have hS (x) (hx : x ∈ S) : ∀ i, pencilOp D (v : L) i x = 0 := by
    rcases hx with (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact hp _
    · exact hj' _
  exact hne (H.conjugate (σ := σ) (y := v) (hs' _ hs)
    hfree hz (hp _) hS (hσ v))

end Ivrii.Formal
