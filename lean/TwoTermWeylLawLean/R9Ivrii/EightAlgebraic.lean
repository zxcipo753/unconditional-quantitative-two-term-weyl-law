module
public import TwoTermWeylLawLean.R9Ivrii.EightPatterns

/-! # Eight algebraic reflections, with unrestricted degrees and final motion -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {F : ℕ → Path n}

theorem Slides.free_period (h : Slides F g) (i : ℕ) :
    FreePos (F (i+8)) 0 ↔ FreePos (F i) 0 := by
  change AlgebraicIndependent ℝ ((F (i+8)).p 1) ↔ _
  rw [h.period]
  refine ⟨fun hh => ?_,fun hh => g.inverse.independent_apply hh⟩
  have hm := g.independent_apply (p := g.inverse.apply ((F i).p 1)) hh
  rwa [g.apply_inverse] at hm

theorem Slides.free_mod (h : Slides F g) (i : ℕ) :
    FreePos (F i) 0 ↔ FreePos (F 0) (i%8) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < 8
    · have hh := h.point 0 hi
      rw [Nat.zero_add] at hh
      unfold FreePos
      rw [Nat.mod_eq_of_lt hi,hh]
    have ht := h.free_period (i-8)
    rw [Nat.sub_add_cancel (by omega : 8 ≤ i),ih (i-8) (by omega),
      show (i-8)%8 = i%8 by omega] at ht
    exact ht

theorem Slides.no_full (h : Slides F g) (hn : 1 ≤ n) (ha : ∀ i, ¬ FreePos (F i) 0) : False := by
  obtain ⟨m,hm⟩ := h.ranks hn
  have pair (i : ℕ) : SolidFour F i ∨ SolidFour F (i+4) := by
    have hf (j : ℕ) (hj : j < 4) : ¬ FreePos (F i) (4+j) := by
      unfold FreePos
      rw [← h.point i (by omega : 4+j < 8)]
      exact ha _
    exact (h.four i hf).imp (fun hh => ⟨hh,fun _ _ => ha _⟩) (fun hh => ⟨hh,fun _ _ => ha _⟩)
  have sep (i : ℕ) (hi : SolidFour F i) (hj : SolidFour F (i+1)) : False := by
    obtain ⟨hc,_,h2,h3⟩ := h.pattern hn hm i hi hj
    have h6 := (pair (i+2)).resolve_left h2
    have h7 := (pair (i+3)).resolve_left h3
    have he : m (i+2+8) = 2 := (h.pattern hn hm (i+2+4) h6 h7).2.1
    have hx := (hm _ (ha (i+2+8)) 2).mpr he.le
    rw [h.period] at hx
    have ht := hx.apply g
    rw [g.apply_inverse] at ht
    have := (hm _ (ha (i+2)) 2).mp ht
    omega
  have skip (i : ℕ) (hi : SolidFour F i) : SolidFour F (i+2) := by
    have hh := (pair (i+1)).resolve_left (sep i hi)
    exact (pair (i+2)).resolve_right (sep (i+1+4) hh)
  have force (i : ℕ) (hi : SolidFour F i) : False := by
    have h4 := skip (i+2) (skip i hi)
    exact sep (i+4) h4 ((pair (i+1)).resolve_left (sep i hi))
  exact (pair 0).elim (force _) (force _)

theorem Eight.free (h : Eight P g) (hn : 1 ≤ n) : ∃ i < 8, FreePos P i := by
  by_contra! hh
  obtain ⟨F,rfl,hv,hs⟩ := h.slide
  have ht : Slides F g := ⟨hv,hs⟩
  exact ht.no_full hn (fun i hf => hh (i%8) (by omega) ((ht.free_mod i).mp hf))

theorem formal_eight_algebraic (hn : 1 ≤ n) (h : Valid 8 P)
    (hi : IdentityOnLines 8 P g) (ha : ∀ i < 8, ¬ FreePos P i) : action 8 P g = 0 := by
  by_contra he
  obtain ⟨i,hi',hf⟩ := Eight.free ⟨h,hi,he⟩ hn
  exact ha i hi' hf

end Ivrii.Formal
