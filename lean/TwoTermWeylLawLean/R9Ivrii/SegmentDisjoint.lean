module
public import TwoTermWeylLawLean.R9Ivrii.DisjointRank

/-! ## Removing the background from a finite-rank incidence -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q s : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem free_over_segment (h : Valid (q+1) P) (hs : s ≤ q)
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0) :
    let ι := algebraMap (R n) L
    let E := (pathField ℝ ι b s (P.back q)).toSubfield
    let K := (lineField ℝ ι b).toSubfield
    let H := (P.graph q).markField ι K (P.p (q+1))
    Transcendental E (ι (P.p (q+1) (a none))) →
    ∃ hle : K ≤ E, (overBase hle).LinearDisjoint H := by
  intro ι E K H hy
  let j := q-s
  have hjs : j+s=q := Nat.sub_add_cancel hs
  obtain ⟨f,d,hf,hd,ht⟩ := h.full_at j (by omega)
  have hr := reverse_segment L (h.prefix (Nat.le_succ q)) hjs hf hd hb hl
  have hv := h.suffix (i := j) (k := s+1) (by omega)
  have hu : (P.suffix j).u s = P.u q := congrArg P.u hjs
  have hp : (P.suffix j).p (s+1) = P.p (q+1) := congrArg P.p (by omega : j+(s+1) = q+1)
  have hg : (P.suffix j).graph s = P.graph q := congrArg P.graph hjs
  have hb' : constantCoeff ((P.suffix j).u s (a none)) ≠ 0 := by rw [hu]; exact hb
  have hx := free_incidence L hv hf hd ht hb'
    (fun i => by rw [hu,hp]; exact incident_shift_coordinates h hl i) hj
  dsimp only at hx
  rw [hr,hp,hg] at hx
  obtain ⟨hle,hdis,_⟩ := hx hy
  exact ⟨hle,hdis⟩

theorem nonrational_rank (h : Valid (q+1) P)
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
    y ∉ (pathField ℝ ι c q P).toSubfield →
    let K := (lineField ℝ ι b).toSubfield
    let H := (P.graph q).markField ι K (P.p (q+1))
    ∃ U : Set L, U.Finite ∧ ∀ z ∈ H, IsAlgebraic (IntermediateField.adjoin ℝ U).toSubfield z := by
  intro ι y hd hn K H
  obtain ⟨s,hs,hfree,U,hu,_,ha'⟩ := last_height_rank L h he ha hb hl hj ht hd hn
  obtain ⟨hle,hdis⟩ := free_over_segment L h hs.le hb hl hj hfree
  let E := (pathField ℝ ι b s (P.back q)).toSubfield
  let B := (P.graph q).markField ι E (P.p (q+1))
  have hb' : H.toSubfield ≤ B.toSubfield := generated_le (hle.trans (le_generated _ _))
    (fun _ hx => generated_mem _ hx)
  obtain ⟨V,hv,hz⟩ := disjoint_rank hle hdis hu (fun z hm => ha' z (hb' hm))
  exact rank_over_reals (ι := ι) (c := b) hv hz

end Ivrii.Formal
