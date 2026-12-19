module
public import TwoTermWeylLawLean.R9Ivrii.OppositeDependence

/-! ## Shortest dependent suffix at a nonalgebraic end (§4.2) -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q s : ℕ} {P : Path n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

theorem shortest_suffix (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0)
    {k : Axis n} (hk : P.u q k ≠ 0) (ht : AlgebraicIndependent ℝ (P.p (q+1))) :
    let ι := algebraMap (R n) L
    let y := ι (P.p (q+1) k)
    IsAlgebraic (pathField ℝ ι c q P).toSubfield y →
    ∃ s < q, (∀ r ≤ s, Transcendental (pathField ℝ ι b r (P.back q)).toSubfield y) ∧
      IsAlgebraic (pathField ℝ ι b (s+1) (P.back q)).toSubfield y := by
  classical
  intro ι y hd
  have hv : Valid (0+1) (P.suffix q) := h.suffix (by omega)
  have h0 : Transcendental (pathField ℝ ι b 0 (P.back q)).toSubfield y := by
    rw [path_zero,← path_zero ℝ ι b (P.suffix q)]
    exact first_free_height L hv hb hl hj (fun i hi => by omega) ht hk
  have hrev := (reversed_field L (h.prefix (Nat.le_succ q)) he ha hb hl).1
  change pathField ℝ ι c q P = pathField ℝ ι b q (P.back q) at hrev
  rw [hrev] at hd
  let D (r : ℕ) := IsAlgebraic (pathField ℝ ι b r (P.back q)).toSubfield y
  have hex : ∃ r, D r := ⟨q,hd⟩
  have hmin := Nat.find_spec hex
  have hle := Nat.find_min' hex hd
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find hex ≠ 0 by intro hz; rw [hz] at hmin; exact h0 hmin)
  refine ⟨s,by omega,fun r hr => Nat.find_min hex (by omega : r < Nat.find hex),?_⟩
  rw [hs] at hmin
  exact hmin

theorem dependent_segment (h : Valid (q+1) P)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none))
    (hj : (Matrix.of fun i j => constantCoeff (pderiv j (b i))).det ≠ 0)
    {k : Axis n} (hk : P.u q k ≠ 0) (ht : AlgebraicIndependent ℝ (P.p (q+1))) :
    let ι := algebraMap (R n) L
    let y := ι (P.p (q+1) k)
    IsAlgebraic (pathField ℝ ι c q P).toSubfield y →
    ∃ s < q,
      let Rv := P.back q
      let E := (pathField ℝ ι b s Rv).toSubfield
      let EA := (pathField ℝ ι b (s+1) Rv).toSubfield
      let EB := ((P.graph q).markField ι E (P.p (q+1))).toSubfield
      Transcendental E y ∧ IsAlgebraic EA y ∧
      AlgebraicIndependent ℝ (Rv.p (s+1)) ∧
      (∀ j, Rv.u s j ≠ 0 → Transcendental E (ι (Rv.p (s+1) j))) ∧
      FiniteDimensional EA ((P.graph q).markField ι EA (P.p (q+1))) ∧
      FiniteDimensional EB ((Rv.graph s).markField ι EB (Rv.p (s+1))) := by
  intro ι y hd
  obtain ⟨s,hs,hfree,hdep⟩ := shortest_suffix L h he ha hb hl hj hk ht hd
  have hy := hfree s le_rfl
  have hr := (h.prefix (Nat.le_succ q)).back.prefix (show s+1 ≤ q from hs)
  obtain ⟨hp,hx⟩ := free_causing_step L hr hb hl hj hy hdep
  exact ⟨s,hs,hy,hdep,hp,hx,segment_finite_right L h hs hb hl hk hdep,
    finite_opposite_end L h hs hb hl hj k hy hdep⟩

end Ivrii.Formal
