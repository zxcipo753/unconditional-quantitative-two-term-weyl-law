module
public import TwoTermWeylLawLean.R9Ivrii.AdditiveSquare

/-! # Cutting an identity into two sums at a common direction chart -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {r s : ℕ}

def impulses (P : Path n) (q : ℕ) : R n :=
  ∑ i ∈ Finset.range q, (P.u i - P.u (i+1)) ⬝ᵥ P.p (i+1)

theorem impulses_cut (P : Path n) (r s : ℕ) :
    impulses P (r+s) = -impulses (P.back r) r + impulses (P.suffix r) s := by
  unfold impulses
  rw [Finset.sum_range_add,reverse_sum,neg_neg]
  rfl

theorem impulses_mem (h : Valid q P) (hs : Start P e b) :
    scale ι (P.u 0) e * ι (impulses P q) ∈ cut (PhaseFrac n) b P q := by
  have inj := IsFractionRing.injective (R n) (PhaseFrac n)
  have m := cut_marks (PhaseFrac n) b P q
  have start : Scaled ι (cut (PhaseFrac n) b P q) (scale ι (P.u 0) e) (P.u 0) :=
    fun j => line_le_path (scale_rational_direction (K := ℝ) inj hs.first
      (fun i => (hs.chart i).1) j)
  rw [impulses,map_sum,Finset.mul_sum]
  apply Subfield.sum_mem
  intro i hi
  have hil := Finset.mem_range.mp hi
  refine scaled_dot ?_ (m.position i hil)
  intro j
  rw [Pi.sub_apply,map_sub,mul_sub]
  exact Subfield.sub_mem _ (propagate inj h m start (Nat.le_of_lt hil) j)
    (propagate inj h m start hil j)

theorem split_recovery (h : Valid (r+s) P) (hi : IdentityOnLines (r+s) P g)
    (hne : action (r+s) P g ≠ 0)
    (ha : ∀ i < s, ¬ AlgebraicIndependent ℝ ((P.suffix r).p (i+1))) :
    Recovers (P.back r) r ∨ Recovers (P.suffix r) s := by
  obtain ⟨e,b,he,hb,hj⟩ := h.full_at r (by omega)
  have hl := (h.prefix (by omega : r ≤ r+s)).back
  have hr := h.suffix (le_refl (r+s))
  have hL : Start (P.back r) e b := ⟨he,hb,hj⟩
  have hR : Start (P.suffix r) e b := ⟨he,hb,hj⟩
  let A := cut (PhaseFrac n) b (P.suffix r) s
  let B := cut (PhaseFrac n) b (P.back r) r
  let K := (lineField ℝ ι b).toSubfield
  let x := scale ι (P.u r) e
  have hA : K ≤ A := fun _ hx => line_le_path hx
  have hB : K ≤ B := fun _ hx => line_le_path hx
  have inj := IsFractionRing.injective (R n) (PhaseFrac n)
  have hx : Scaled ι K x (P.u r) :=
    scale_rational_direction inj he (fun i => (hb i).1)
  have hc : ι (action (r+s) P g) ∈ K := by
    rw [action_constant h hi]
    exact (lineField ℝ ι b).algebraMap_mem _
  have hc0 : ι (action (r+s) P g) ≠ 0 := fun hz => hne (inj (hz.trans (map_zero _).symm))
  have ht : x * ι (g.rotate (P.u (r+s)) ⬝ᵥ g.shift) ∈ B := by
    rw [hi.1]
    have h0 := propagate inj hl (cut_marks (PhaseFrac n) b (P.back r) r)
      (show Scaled ι B x ((P.back r).u 0) from fun j => hB (hx j)) (le_refl r)
    rw [show (P.back r).u r = P.u 0 by simp [Path.back]] at h0
    exact scaled_dot h0 (fun j => (cut_marks (PhaseFrac n) b (P.back r) r).constants (g.t j))
  have hu := A.div_mem (impulses_mem hr hR) (hA hc)
  have hv := B.div_mem (B.sub_mem (B.neg_mem (impulses_mem hl hL)) ht) (hB hc)
  by_contra! hn
  apply no_additive_square hA hB (hx.square (h.unit r (by omega)))
    (fun hh => hn.2 ⟨e,b,hR,hh⟩) (fun hh => hn.1 ⟨e,b,hL,hh⟩) hu hv
    (algebraic_prefix (PhaseFrac n) hr he hb hj ha _ hu)
  rw [← add_div,div_eq_iff hc0]
  change x * ι (impulses (P.suffix r) s) + (-(x * ι (impulses (P.back r) r)) -
    x * ι (g.rotate (P.u (r+s)) ⬝ᵥ g.shift)) =
      x * ι (impulses P (r+s) - g.rotate (P.u (r+s)) ⬝ᵥ g.shift)
  rw [impulses_cut,map_sub,map_add,map_neg]
  ring

end Ivrii.Formal
