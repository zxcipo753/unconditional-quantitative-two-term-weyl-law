module
public import TwoTermWeylLawLean.R9Ivrii.FreePairPass
public import TwoTermWeylLawLean.R9Ivrii.AlternatingCut

/-! # Every algebraic mark on a nonzero alternating identity is high -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

theorem Striped.recovery (h : Striped P g) (hn : 1 ≤ n) : Recovers (P.suffix 3) 5 := by
  obtain ⟨F,rfl,hv,hs⟩ := h.slide
  have v : Slides F g := ⟨hv,hs⟩
  have hf : FreePos (F 2) 0 := (v.free_mod 2).mpr (h.parity hn).2.2.1
  have hh : Striped (F 2) g := ⟨hv 2,hf⟩
  have ht := hh.trim hn (r := 7) (s := 1) (j := 0) (q := 6) (by decide)
    (by decide) (by decide) (by decide) (.inl rfl) (by omega)
    (fun i hi hj => by
      obtain rfl : i = 6 := by omega
      exact (hh.parity hn).2.2.2.2.2.2.1)
  have h6 := hh.valid.prefix (by decide : 6 ≤ 8)
  have h5 := (ht.front h6).drop_free h6 hf
  exact (v.window 0 (by decide : 3+5 ≤ 8)).mp ((v.window 2 (by decide : 1+5 ≤ 8)).mpr h5)

theorem Striped.last (h : Striped P g) (hn : 1 ≤ n) : ¬ LightMark (P.p 8) := by
  have hv := h.valid.suffix (by decide : 3+5 ≤ 8)
  obtain ⟨e,b,hb,hc,hj⟩ := hv.full
  have hs : Start (P.suffix 3) e b := ⟨hb,hc,hj⟩
  obtain ⟨_,_,_,h3,h4,h5,_⟩ := h.parity hn
  have hp (i : ℕ) (hi : i < 5) : ¬ IsHyperplaneStep (P.suffix 3) i := by
    simpa only [IsHyperplaneStep,Path.suffix,Nat.add_assoc] using
      (h.nonlinear hn (3+i) (by omega))
  have hf := Striped.free h hn hs
  have hm := through_free_pair hn hv (Striped.recovery h hn) hp h3 h4 h5 hs hf
  exact hm

theorem Striped.high (h : Striped P g) (hn : 1 ≤ n) (i : ℕ) (hi : i < 8)
    (ha : ¬ FreePos P i) : HighMirror (P.graph i) := by
  have v := h.valid.suffix (by omega : i+1 ≤ 8)
  have hal : ¬ PlaneOrNonalgebraic (P.graph i) (P.p (i+1)) :=
    fun he => he.elim ha (h.nonlinear hn i hi)
  obtain ⟨m,hm⟩ := v.rank_mark hal
  by_cases h4 : 4 ≤ m
  · exact hm.high h4
  have hx : EquationBound (P.p (i+1)) 3 := (hm.degree 3).mpr (by omega)
  obtain ⟨F,rfl,hv,hs⟩ := h.slide
  have hh : Slides F g := ⟨hv,hs⟩
  have hf : FreePos (F 0) ((i+1)%8) := by
    by_contra he
    exact ha ((h.alternates hn i hi).mpr he)
  have hw : Striped (F (i+1)) g := ⟨hv _,(hh.free_mod _).mpr hf⟩
  exfalso
  apply hw.last hn
  apply LowDegree.light
  change EquationBound ((F (i+1)).p (7+1)) 3
  rw [← hh.point (i+1) (by decide : 7 < 8),show i+1+7 = i+8 by omega,hh.period,
    ← Nat.zero_add i,hh.point 0 hi]
  exact hx.apply g.inverse

end Ivrii.Formal
