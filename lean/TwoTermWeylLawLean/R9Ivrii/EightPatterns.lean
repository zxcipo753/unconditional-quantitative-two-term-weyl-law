module
public import TwoTermWeylLawLean.R9Ivrii.EightCycle

/-! # Degree restrictions on a sliding family of four consecutive contacts -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {F : ℕ → Path n} {m : ℕ → ℕ}

def PointRanks (F : ℕ → Path n) (m : ℕ → ℕ) : Prop :=
  ∀ i, ¬ FreePos (F i) 0 → ∀ r, EquationBound ((F i).p 1) r ↔ m i ≤ r

theorem Slides.ranks (h : Slides F g) (hn : 1 ≤ n) : ∃ m, PointRanks F m := by
  have hx (i : ℕ) : ∃ k, ¬ FreePos (F i) 0 → ∀ r, EquationBound ((F i).p 1) r ↔ k ≤ r := by
    by_cases hf : FreePos (F i) 0
    · exact ⟨0,fun he => (he hf).elim⟩
    obtain ⟨k,hk⟩ := ((h.1 i).valid.prefix (by decide : 1 ≤ 8)).rank_mark
      (fun hj => hj.elim hf ((h.1 i).nonlinear hn 0 (by decide)))
    exact ⟨k,fun _ => hk.degree⟩
  choose m hm using hx
  exact ⟨m,hm⟩

theorem Slides.rank_at (h : Slides F g) (hn : 1 ≤ n) (hr : PointRanks F m)
    (i j : ℕ) (hj : j < 8) (hf : ¬ FreePos (F (i+j)) 0) :
    RankedMark ((F i).graph j) ((F i).p (j+1)) (m (i+j)) := by
  have ht : ¬ FreePos (F i) j := by
    unfold FreePos
    rw [← h.point i hj]
    exact hf
  obtain ⟨k,hk⟩ := ((h.1 i).valid.suffix (show j+1 ≤ 8 from hj)).rank_mark
    (fun hh => hh.elim ht ((h.1 i).nonlinear hn j hj))
  have hu := hr (i+j) hf
  rw [h.point i hj] at hu
  have he : m (i+j) = k := le_antisymm ((hu k).mp ((hk.degree _).mpr le_rfl))
    ((hk.degree _).mp ((hu _).mpr le_rfl))
  rw [he]
  exact hk

def SolidFour (F : ℕ → Path n) (i : ℕ) : Prop :=
  Recovers (F i) 4 ∧ ∀ j < 4, ¬ FreePos (F (i+j)) 0

theorem Slides.restrict (h : Slides F g) (hn : 1 ≤ n) (hr : PointRanks F m)
    (i : ℕ) (j : ℕ) (hj : j ≤ 4) (hs : SolidFour F (i+j)) :
    Window ((F i).suffix j) (m (i+j)) (m (i+j+1)) (m (i+j+2)) (m (i+j+3)) := by
  have hp (k) (hk : k < 4) := h.rank_at hn hr i (j+k) (by omega) (by
    rw [← Nat.add_assoc]
    exact hs.2 k hk)
  refine ⟨(h.1 i).valid.suffix (by omega),(h.window i (by omega : j+4 ≤ 8)).mp hs.1,
    ?_,hp 0 (by decide),?_,?_,?_⟩
  · intro k hk hh
    apply hs.2 k hk
    unfold FreePos
    rw [Nat.add_assoc,h.point i (by omega : j+k < 8)]
    exact hh.resolve_right ((h.1 i).nonlinear hn (j+k) (by omega))
  · rw [Nat.add_assoc]; exact hp 1 (by decide)
  · rw [Nat.add_assoc]; exact hp 2 (by decide)
  · rw [Nat.add_assoc]; exact hp 3 (by decide)

theorem Slides.pattern (h : Slides F g) (hn : 1 ≤ n) (hr : PointRanks F m)
    (i : ℕ) (ha : SolidFour F i) (hb : SolidFour F (i+1)) :
    4 ≤ m (i+2) ∧ m (i+4) = 2 ∧ ¬ SolidFour F (i+2) ∧ ¬ SolidFour F (i+3) := by
  have h0 := h.restrict hn hr i 0 (by decide) ha
  have h1 := h.restrict hn hr i 1 (by decide) hb
  have hh : (F i).suffix 0 = F i := by simp [Path.suffix]
  rw [hh] at h0
  obtain ⟨_,hc,hd⟩ := h0.high_core hn h1
  have he := h0.quad_end hn h1
  refine ⟨hc,he,fun hs => ?_,fun hs => ?_⟩
  · have ht := ((h.restrict hn hr i 2 (by decide) hs).middle hn).mp hd
    exact (by decide : ¬ 4 ≤ 2) (he ▸ ht)
  · exact (h.restrict hn hr i 3 (by decide) hs).no_quad hn hd he

end Ivrii.Formal
