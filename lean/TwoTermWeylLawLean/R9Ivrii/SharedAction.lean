module
public import TwoTermWeylLawLean.R9Ivrii.EightAlternation

/-! # Splitting an action with a shared interval -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {r s : ℕ}

theorem split_shared (h : Valid (r+s) P) (hi : IdentityOnLines (r+s) P g)
    (hne : action (r+s) P g ≠ 0)
    (hL : Start (P.back r) e b) (hR : Start (P.suffix r) e b)
    {K A : Subfield (PhaseFrac n)}
    (hk : (lineField ℝ ι b).toSubfield ≤ K)
    (hl : K ≤ cut (PhaseFrac n) b (P.back r) r)
    (ha : K ≤ A) (hr' : cut (PhaseFrac n) b (P.suffix r) s ≤ A)
    (hal : ∀ x ∈ A, IsAlgebraic K x)
    (hxA : scale ι (P.u r) e ∉ A) (hxB : scale ι (P.u r) e ∉ cut (PhaseFrac n) b (P.back r) r) :
    False := by
  have he := hR.first
  have hb := hR.chart
  have hv := (h.prefix (by omega : r ≤ r+s)).back
  have hr := h.suffix (le_refl (r+s))
  let B := cut (PhaseFrac n) b (P.back r) r
  let J := (lineField ℝ ι b).toSubfield
  let x := scale ι (P.u r) e
  have hA : J ≤ A := hk.trans ha
  have hB : J ≤ B := hk.trans hl
  have inj := IsFractionRing.injective (R n) (PhaseFrac n)
  have hx : Scaled ι J x (P.u r) :=
    scale_rational_direction inj he (fun i => (hb i).1)
  have hc : ι (action (r+s) P g) ∈ J := by
    rw [action_constant h hi]
    exact (lineField ℝ ι b).algebraMap_mem _
  have hc0 : ι (action (r+s) P g) ≠ 0 := fun hz => hne (inj (hz.trans (map_zero _).symm))
  have ht : x * ι (g.rotate (P.u (r+s)) ⬝ᵥ g.shift) ∈ B := by
    rw [hi.1]
    have h0 := propagate inj hv (cut_marks (PhaseFrac n) b (P.back r) r)
      (show Scaled ι B x ((P.back r).u 0) from fun j => hB (hx j)) (le_refl r)
    rw [show (P.back r).u r = P.u 0 by simp [Path.back]] at h0
    exact scaled_dot h0 (fun j => (cut_marks (PhaseFrac n) b (P.back r) r).constants (g.t j))
  have hu := A.div_mem (hr' (impulses_mem hr hR)) (hA hc)
  have hv' := B.div_mem (B.sub_mem (B.neg_mem (impulses_mem hv hL)) ht) (hB hc)
  apply no_additive_square ha hl (hk (hx.square (h.unit r (by omega))))
    hxA hxB hu hv' (hal _ hu)
  rw [← add_div,div_eq_iff hc0]
  change x * ι (impulses (P.suffix r) s) + (-(x * ι (impulses (P.back r) r)) -
    x * ι (g.rotate (P.u (r+s)) ⬝ᵥ g.shift)) =
      x * ι (impulses P (r+s) - g.rotate (P.u (r+s)) ⬝ᵥ g.shift)
  rw [impulses_cut,map_sub,map_add,map_neg]
  ring

theorem cut_prepend (h : Valid (q+1) P) (hs : Start P e b) (ht : Start (P.suffix 1) a c) :
    cut (PhaseFrac n) c (P.suffix 1) q ≤ cut (PhaseFrac n) b P (q+1) := by
  obtain ⟨k,t,hk,hl,hj⟩ := h.back.full
  have hr : Start (P.back (q+1)) k t := ⟨hk,hl,hj⟩
  rw [reverse_cut h ht hr]
  unfold cut
  rw [(reversed_field (PhaseFrac n) h hs.first hs.chart hk hl).1]
  exact path_mono _ _ _ (Nat.le_succ _)

theorem cut_drop_alg (h : Valid (q+1) P) (hs : Start P e b) (ht : Start (P.suffix 1) a c)
    (ha : ¬ FreePos P 0) (z : PhaseFrac n) :
    IsAlgebraic (cut (PhaseFrac n) b P (q+1)) z ↔
      IsAlgebraic (cut (PhaseFrac n) c (P.suffix 1) q) z := by
  obtain ⟨k,t,hk,hl,hj⟩ := h.back.full
  have hr : Start (P.back (q+1)) k t := ⟨hk,hl,hj⟩
  rw [reverse_cut h ht hr]
  unfold cut
  rw [(reversed_field (PhaseFrac n) h hs.first hs.chart hk hl).1]
  exact (algebraic_contact (PhaseFrac n) h.back hk hl hj (by simpa [Path.back,FreePos] using ha)).2 z

end Ivrii.Formal

