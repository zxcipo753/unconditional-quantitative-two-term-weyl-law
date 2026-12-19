module
public import TwoTermWeylLawLean.R9Ivrii.ThreeMixed

/-! # Three nonplanar contacts cannot recover direction -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {e a : Axes n} {b c : Vars n → R n}
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem three_free_light (hn : 1 ≤ n) (h : Valid 3 P) (hs : Start P e b)
    (hl : ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1))
    (hf : AlgebraicIndependent ℝ (P.p 2)) (hr : LightMark (P.p 3)) :
    scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P 3 := by
  have h1 := h.prefix (by decide : 1 ≤ 3)
  have h2 := h.prefix (by decide : 2 ≤ 3)
  have H := hs.arbitrary (PhaseFrac n) hn h1
  have ht : FreeCut (PhaseFrac n) b P 1 := hs.first_free h2 (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact fun h' => hl (.inl h')) hf
  exact (H.step hn h2 hs (.inl ht)).last.exclude_light hn h hs hr

theorem three_nonplanar (hn : 1 ≤ n) (h : Valid 3 P) (hs : Start P e b)
    (hm : ¬ IsHyperplaneStep P 1) :
    scale ι (P.u 0) e ∉ cut (PhaseFrac n) b P 3 := by
  by_cases hl : PlaneOrNonalgebraic (P.graph 0) (P.p 1)
  · exact adjacent_nonsquare (PhaseFrac n) hn h hs.first hs.chart hs.jac
      (by decide : 1+1 < 3) (fun i hi h1 h2 => by rwa [show i = 0 by omega])
  by_cases hr : PlaneOrNonalgebraic (P.graph 2) (P.p 3)
  · exact adjacent_nonsquare (PhaseFrac n) hn h hs.first hs.chart hs.jac
      (by decide : 0+1 < 3) (fun i hi h0 h1 => by rwa [show i = 2 by omega])
  by_cases hf : AlgebraicIndependent ℝ (P.p 2)
  · rcases (h.prefix (by decide : 1 ≤ 3)).high_or_light hl with ⟨F,hz,hir,hd⟩|ht
    · exact three_free_high hn h hs ⟨F,hz,hir,by omega⟩
        ((h.nonalgebraic_at (by decide : 1 < 3)).mpr hf) hr
    obtain ⟨a,c,ha,hc,hj⟩ := h.full_at 3 le_rfl
    have hb : Start (P.back 3) a c := ⟨ha,hc,hj⟩
    intro hx
    exact three_free_light hn h.back hb hr hf ht
      ((reversed_field (PhaseFrac n) h hs.first hs.chart ha hc).2.mp hx)
  apply three_algebraic_exclude hn h hs
  intro i hi
  interval_cases i
  · exact hl
  · exact fun h' => h'.elim hf hm
  · exact hr

theorem recovery_after_three (hn : 1 ≤ n) (h : Valid q P) (hs : Start P e b)
    (hq : 3 ≤ q) (hm : ¬ IsHyperplaneStep P 1)
    (hx : scale ι (P.u 0) e ∈ cut (PhaseFrac n) b P q) :
    ∃ i, 3 ≤ i ∧ i < q ∧ RecoveryAt P b i := by
  obtain ⟨i,hi,hiq,ha,h1,h2⟩ := first_recovery hn h hs (by omega) hx
  refine ⟨i,?_,hiq,recovery_at (h.prefix hiq) hs ha h1 h2⟩
  by_contra he
  obtain rfl : i = 2 := by omega
  exact three_nonplanar hn (h.prefix hq) hs hm h2

end Ivrii.Formal
