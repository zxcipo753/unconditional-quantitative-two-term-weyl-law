module
public import TwoTermWeylLawLean.R9Ivrii.SevenWindows

/-! # Four successive high-degree mirrors in a putative seven-step identity -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)


theorem Seven.move_first (h : Seven P g) {i : ℕ} (hi : i < 7)
    (hl : LowDegree (P.p (i+1))) : ∃ Q, Seven Q g ∧ LowDegree (Q.p 1) := by
  induction i generalizing P with
  | zero => exact ⟨P,h,hl⟩
  | succ i ih =>
    obtain ⟨s,hs⟩ := h.next
    apply ih hs (by omega)
    simpa only [Path.cycle,show i+1 ≤ 6 by omega,ite_true] using hl

theorem Seven.high (h : Seven P g) (hn : 1 ≤ n) {i : ℕ} (hi : i < 7)
    (hl : ¬ LowDegree (P.p (i+1))) : HighMirror (P.graph i) := by
  obtain ⟨F,hz,hir,_,hp,_⟩ := (h.valid.suffix (show i+1 ≤ 7 from hi)).contact_equation
    (h.algebraic hn i hi)
  have hf : F ≠ 0 := fun he => hir.ne_zero (by rw [he,map_zero])
  exact ⟨F,hz,hir,lt_of_not_ge (fun hd => hl ⟨F,hf,hp,hd⟩)⟩

theorem Seven.run (h : Seven P g) (hn : 1 ≤ n) :
    ∃ Q, Seven Q g ∧ HighMirror (Q.graph 1) ∧ HighMirror (Q.graph 2) ∧
      HighMirror (Q.graph 3) ∧ HighMirror (Q.graph 4) := by
  by_cases hl : ∃ i < 7, LowDegree (P.p (i+1))
  · obtain ⟨i,hi,hlo⟩ := hl
    obtain ⟨Q,hq,h₀⟩ := h.move_first hi hlo
    obtain ⟨_,h1⟩ := hq.next
    obtain ⟨_,h2⟩ := h1.next
    obtain ⟨_,h3⟩ := h2.next
    obtain ⟨_,h4⟩ := h3.next
    obtain ⟨_,h5⟩ := h4.next
    have h₃ : HighMirror (Q.graph 3) :=
      hq.high hn (by decide) (fun hh => hq.ends hn h₀.light hh.light)
    have h₄ : HighMirror (Q.graph 4) :=
      hq.high hn (by decide) (fun hh => h4.ends hn hh.light (h₀.inverse g).light)
    by_cases hh : LowDegree (Q.p 3)
    · have h₅ : HighMirror (Q.graph 5) :=
        hq.high hn (by decide) (fun ht => h2.ends hn hh.light ht.light)
      have h₆ : HighMirror (Q.graph 6) :=
        hq.high hn (by decide) (fun ht => h4.rear hn ht.light (h₀.inverse g).light)
      exact ⟨_,h2,h₃,h₄,h₅,h₆⟩
    have h₁ : HighMirror (Q.graph 1) :=
      hq.high hn (by decide) (fun ht => h5.rear hn (h₀.inverse g).light (ht.inverse g).light)
    exact ⟨Q,hq,h₁,hq.high hn (by decide) hh,h₃,h₄⟩
  have high (i) (hi : i < 7) := h.high hn hi (fun hh => hl ⟨i,hi,hh⟩)
  exact ⟨P,h,high 1 (by decide),high 2 (by decide),high 3 (by decide),high 4 (by decide)⟩

end Ivrii.Formal
