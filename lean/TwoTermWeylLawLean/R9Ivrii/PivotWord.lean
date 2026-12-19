module
public import TwoTermWeylLawLean.R9Ivrii.TwoSidedCut

/-! ## Testing a word from either side of an unrestricted interior reflection

Start at the chosen mark and test degrees first going backwards. The
forward test thereafter uses the whole preceding marked field. Either
side can include freely adjoined individual jet fields. -/

public section
noncomputable section
namespace Ivrii.Formal

open NullArc
variable {n q r s : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {c b : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

local notation "ι" => algebraMap (R n) L

omit [CharZero L] in
theorem scale_at_earlier_cut (h0 : Start P e c) (h : Valid s P) (hr : r ≤ s)
    (hx : scale ι (P.u 0) e ∈ cut L c P s) (a : Axes n) :
    scale ι (P.u r) a ∈ cut L c P s := by
  obtain ⟨hne,hs⟩ := h0.at_cut L (h.prefix hr)
  let F := cut L c P s
  have hm : scale ι (P.u 0) e * ι (P.u r (a none)) ∈ F :=
    path_mono ℝ ι c hr (hs _)
  have hu := F.mul_mem (F.inv_mem hx) hm
  rw [inv_mul_cancel_left₀ hne] at hu
  exact F.inv_mem hu

theorem formal_pivot_tail (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (h0 : Start P e c) (hb : Start (P.back r) a b)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ q)
    (hl : ∀ i, 1 ≤ i → i < r → Passable L b (P.back r) i (a none))
    (hc : ∀ i, r ≤ i → i < s → Passable L c P i (a none))
    (hf : ∀ i, s ≤ i → i < q → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    action (q+1) P g = 0 := by
  have hv := h.prefix (Nat.le_succ q)
  have hw := hv.prefix hs
  have hp := h0.pivot hn (hw.prefix hrs) hr hb hl
  by_contra hne
  apply (hp.walk hn hw h0 hrs hc).exclude
  apply scale_at_earlier_cut L h0 hw hrs
  exact strip_nonalgebraic_orientation L hv h0.first h0.chart h0.jac hs hf
    (orientation_at_cut L hn h hi hne h0)

theorem formal_pivot (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (h0 : Start P e c) (hb : Start (P.back r) a b)
    (hr : 1 ≤ r) (hrs : r ≤ q)
    (hl : ∀ i, 1 ≤ i → i < r → Passable L b (P.back r) i (a none))
    (hc : ∀ i, r ≤ i → i < q → Passable L c P i (a none)) :
    action (q+1) P g = 0 :=
  formal_pivot_tail L hn h hi h0 hb hr hrs le_rfl hl hc (fun _ _ _ => by omega)

theorem formal_free_degree_interior (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (h0 : Start P e c)
    (hc : ∀ i, 1 ≤ i → i < q → Passable L c P i (e none)) :
    action (q+1) P g = 0 := by
  by_contra hne
  have hv := h.prefix (Nat.le_succ q)
  have hm := orientation_at_cut L hn h hi hne h0
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · exact h0.exclude (L := L) hn hv (by omega) hm
  · exact (h0.chain hn hv hq hc).last.exclude hm

end Ivrii.Formal
