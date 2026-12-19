module
public import TwoTermWeylLawLean.R9Ivrii.FirstFreeMark

/-! ## Fields of two rays meeting at a transverse reflection -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {c b : Vars n → R n}
    {L : Type} [Field L] {ι : R n →+* L} {F H : Subfield L} {p u : V n} {x : L}

theorem closing_line_le [Algebra ℝ L] (inj : Function.Injective ι)
    (hr : ∀ r, ι (C r) = algebraMap ℝ L r) (hi : IdentityOnLines q P g)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hb : constantCoeff (P.u q (a none)) ≠ 0)
    (hl : ∀ i, P.u q (a (some i)) = b (.inl i) * P.u q (a none) ∧
      P.p q (a (some i)) = b (.inr i) + b (.inl i) * P.p q (a none)) :
    lineField ℝ ι b ≤ lineField ℝ ι c := by
  let K := (lineField ℝ ι c).toSubfield
  have hc : ∀ r : ℝ, ι (C r) ∈ K := by
    intro r
    rw [hr]
    exact (lineField ℝ ι c).algebraMap_mem r
  have hp : Anchored ι K (P.p 0) (P.u 0) :=
    initial_anchor he ha (fun i => IntermediateField.subset_adjoin _ _ (mem_range_self i))
  let y := scale ι (P.u 0) e
  have hx : y ≠ 0 := left_ne_zero_of_mul
    ((scale_components inj he (fun i => (ha i).1)).1.trans_ne one_ne_zero)
  have hu : Scaled ι K y (P.u q) := by
    apply scaled_unrotate (g := g) hc
    rw [hi.1]
    exact scale_rational_direction inj he (fun i => (ha i).1)
  have hm := ray_coordinates_mem inj (hp.undo_motion hc hi) hu hx hb hl
  exact IntermediateField.adjoin_le_iff.mpr (range_subset_iff.mpr hm)

theorem line_in_algebraic_closure (hp : Anchored ι H p u)
    (hu : Scaled ι H x u) (hx : x ≠ 0) (hn : u ⬝ᵥ u = 1)
    (hH : ∀ z ∈ H, IsAlgebraic F z) :
    let E := (algebraicClosure F L).toSubfield
    Anchored ι E p u ∧ Scaled ι E 1 u := by
  intro E
  have hle : H ≤ E := fun z hz => mem_algebraicClosure_iff.mpr (hH z hz)
  have hxm : x ∈ E := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (n := 2) (by decide) (hH _ (hu.square hn)))
  obtain ⟨s,hs⟩ := hp
  refine ⟨⟨s,fun j => hle (hs j)⟩,fun j => ?_⟩
  rw [one_mul]
  simpa only [mul_div_cancel_left₀ _ hx] using E.div_mem (hle (hu j)) hxm

end Ivrii.Formal
