module
public import TwoTermWeylLawLean.R9Ivrii.EightTrim

/-! # The free positions in an exceptional eight-cycle must alternate -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

set_option maxHeartbeats 1500000 in
theorem Eight.step_two (h : Eight P g) (hn : 1 ≤ n) (h0 : FreePos P 0) :
    ¬ FreePos P 1 ∧ FreePos P 2 := by
  let p := FreePos P
  have ban11s (r : ℕ) (u0 : p ((r+0)%8)) (u4 : p ((r+4)%8)) (u5 : p ((r+5)%8)) (u6 : p ((r+6)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.short (r := 7) (s := 1) (j := 1) hn (by decide) (by decide) (by decide) (by decide)
    · exact .inl rfl
    · intro i hi
      interval_cases i
      · exact (he 0 (by decide)).mpr u0
    · intro i lo hi
      interval_cases i
      · exact (he 4 (by decide)).mpr u4
      · exact (he 5 (by decide)).mpr u5
      · exact (he 6 (by decide)).mpr u6
  have ban12s (r : ℕ) (u0 : p ((r+0)%8)) (u1 : p ((r+1)%8)) (u5 : p ((r+5)%8)) (u6 : p ((r+6)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.short (r := 7) (s := 1) (j := 2) hn (by decide) (by decide) (by decide) (by decide)
    · exact .inl rfl
    · intro i hi
      interval_cases i
      · exact (he 0 (by decide)).mpr u0
      · exact (he 1 (by decide)).mpr u1
    · intro i lo hi
      interval_cases i
      · exact (he 5 (by decide)).mpr u5
      · exact (he 6 (by decide)).mpr u6
  have ban11l (r : ℕ) (u0 : p ((r+0)%8)) (u1 : ¬ p ((r+1)%8)) (u2 : ¬ p ((r+2)%8)) (u3 : p ((r+3)%8)) (u4 : ¬ p ((r+4)%8)) (u5 : p ((r+5)%8)) (u6 : p ((r+6)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.mixed (r := 7) (s := 1) (j := 1) hn (by decide) (by decide) (by decide) (by decide)
    · exact .inl rfl
    · intro i hi
      interval_cases i
      · exact (he 0 (by decide)).mpr u0
    · intro i lo hi
      interval_cases i
      · exact (he 5 (by decide)).mpr u5
      · exact (he 6 (by decide)).mpr u6
    · exact fun hf => u1 ((he 1 (by decide)).mp hf)
    · exact fun hf => u4 ((he 4 (by decide)).mp hf)
    · exact .inr ⟨fun hf => u2 ((he 2 (by decide)).mp hf),(he 3 (by decide)).mpr u3⟩
  have ban11r (r : ℕ) (u0 : p ((r+0)%8)) (u1 : ¬ p ((r+1)%8)) (u2 : p ((r+2)%8)) (u3 : ¬ p ((r+3)%8)) (u4 : ¬ p ((r+4)%8)) (u5 : p ((r+5)%8)) (u6 : p ((r+6)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.mixed (r := 7) (s := 1) (j := 1) hn (by decide) (by decide) (by decide) (by decide)
    · exact .inl rfl
    · intro i hi
      interval_cases i
      · exact (he 0 (by decide)).mpr u0
    · intro i lo hi
      interval_cases i
      · exact (he 5 (by decide)).mpr u5
      · exact (he 6 (by decide)).mpr u6
    · exact fun hf => u1 ((he 1 (by decide)).mp hf)
    · exact fun hf => u4 ((he 4 (by decide)).mp hf)
    · exact .inl ⟨(he 2 (by decide)).mpr u2,fun hf => u3 ((he 3 (by decide)).mp hf)⟩
  have ban21s (r : ℕ) (u0 : p ((r+0)%8)) (u4 : p ((r+4)%8)) (u5 : p ((r+5)%8)) (u6 : ¬ p ((r+6)%8)) (u7 : ¬ p ((r+7)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.short (r := 6) (s := 2) (j := 1) hn (by decide) (by decide) (by decide) (by decide)
    · right
      intro i lo hi
      interval_cases i
      · exact fun hf => u6 ((he 6 (by decide)).mp hf)
      · exact fun hf => u7 ((he 7 (by decide)).mp hf)
    · intro i hi
      interval_cases i
      · exact (he 0 (by decide)).mpr u0
    · intro i lo hi
      interval_cases i
      · exact (he 4 (by decide)).mpr u4
      · exact (he 5 (by decide)).mpr u5
  have ban21l (r : ℕ) (u0 : p ((r+0)%8)) (u1 : ¬ p ((r+1)%8)) (u2 : ¬ p ((r+2)%8)) (u3 : p ((r+3)%8)) (u4 : ¬ p ((r+4)%8)) (u5 : p ((r+5)%8)) (u6 : ¬ p ((r+6)%8)) (u7 : ¬ p ((r+7)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.mixed (r := 6) (s := 2) (j := 1) hn (by decide) (by decide) (by decide) (by decide)
    · right
      intro i lo hi
      interval_cases i
      · exact fun hf => u6 ((he 6 (by decide)).mp hf)
      · exact fun hf => u7 ((he 7 (by decide)).mp hf)
    · intro i hi
      interval_cases i
      · exact (he 0 (by decide)).mpr u0
    · intro i lo hi
      interval_cases i
      · exact (he 5 (by decide)).mpr u5
    · exact fun hf => u1 ((he 1 (by decide)).mp hf)
    · exact fun hf => u4 ((he 4 (by decide)).mp hf)
    · exact .inr ⟨fun hf => u2 ((he 2 (by decide)).mp hf),(he 3 (by decide)).mpr u3⟩
  have ban22r (r : ℕ) (u0 : p ((r+0)%8)) (u1 : p ((r+1)%8)) (u2 : ¬ p ((r+2)%8)) (u3 : p ((r+3)%8)) (u4 : ¬ p ((r+4)%8)) (u5 : ¬ p ((r+5)%8)) (u6 : ¬ p ((r+6)%8)) (u7 : ¬ p ((r+7)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.mixed (r := 6) (s := 2) (j := 2) hn (by decide) (by decide) (by decide) (by decide)
    · right
      intro i lo hi
      interval_cases i
      · exact fun hf => u6 ((he 6 (by decide)).mp hf)
      · exact fun hf => u7 ((he 7 (by decide)).mp hf)
    · intro i hi
      interval_cases i
      · exact (he 0 (by decide)).mpr u0
      · exact (he 1 (by decide)).mpr u1
    · intro i lo hi
      interval_cases i
    · exact fun hf => u2 ((he 2 (by decide)).mp hf)
    · exact fun hf => u5 ((he 5 (by decide)).mp hf)
    · exact .inl ⟨(he 3 (by decide)).mpr u3,fun hf => u4 ((he 4 (by decide)).mp hf)⟩
  have ban30s (r : ℕ) (u3 : p ((r+3)%8)) (u4 : p ((r+4)%8)) (u5 : ¬ p ((r+5)%8)) (u6 : ¬ p ((r+6)%8)) (u7 : ¬ p ((r+7)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.short (r := 5) (s := 3) (j := 0) hn (by decide) (by decide) (by decide) (by decide)
    · right
      intro i lo hi
      interval_cases i
      · exact fun hf => u5 ((he 5 (by decide)).mp hf)
      · exact fun hf => u6 ((he 6 (by decide)).mp hf)
      · exact fun hf => u7 ((he 7 (by decide)).mp hf)
    · intro i hi
      interval_cases i
    · intro i lo hi
      interval_cases i
      · exact (he 3 (by decide)).mpr u3
      · exact (he 4 (by decide)).mpr u4
  have ban31s (r : ℕ) (u0 : p ((r+0)%8)) (u4 : p ((r+4)%8)) (u5 : ¬ p ((r+5)%8)) (u6 : ¬ p ((r+6)%8)) (u7 : ¬ p ((r+7)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.short (r := 5) (s := 3) (j := 1) hn (by decide) (by decide) (by decide) (by decide)
    · right
      intro i lo hi
      interval_cases i
      · exact fun hf => u5 ((he 5 (by decide)).mp hf)
      · exact fun hf => u6 ((he 6 (by decide)).mp hf)
      · exact fun hf => u7 ((he 7 (by decide)).mp hf)
    · intro i hi
      interval_cases i
      · exact (he 0 (by decide)).mpr u0
    · intro i lo hi
      interval_cases i
      · exact (he 4 (by decide)).mpr u4
  have ban30l (r : ℕ) (u0 : ¬ p ((r+0)%8)) (u1 : ¬ p ((r+1)%8)) (u2 : p ((r+2)%8)) (u3 : ¬ p ((r+3)%8)) (u4 : p ((r+4)%8)) (u5 : ¬ p ((r+5)%8)) (u6 : ¬ p ((r+6)%8)) (u7 : ¬ p ((r+7)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.mixed (r := 5) (s := 3) (j := 0) hn (by decide) (by decide) (by decide) (by decide)
    · right
      intro i lo hi
      interval_cases i
      · exact fun hf => u5 ((he 5 (by decide)).mp hf)
      · exact fun hf => u6 ((he 6 (by decide)).mp hf)
      · exact fun hf => u7 ((he 7 (by decide)).mp hf)
    · intro i hi
      interval_cases i
    · intro i lo hi
      interval_cases i
      · exact (he 4 (by decide)).mpr u4
    · exact fun hf => u0 ((he 0 (by decide)).mp hf)
    · exact fun hf => u3 ((he 3 (by decide)).mp hf)
    · exact .inr ⟨fun hf => u1 ((he 1 (by decide)).mp hf),(he 2 (by decide)).mpr u2⟩
  have ban30r (r : ℕ) (u0 : ¬ p ((r+0)%8)) (u1 : p ((r+1)%8)) (u2 : ¬ p ((r+2)%8)) (u3 : ¬ p ((r+3)%8)) (u4 : p ((r+4)%8)) (u5 : ¬ p ((r+5)%8)) (u6 : ¬ p ((r+6)%8)) (u7 : ¬ p ((r+7)%8)) : False := by
    obtain ⟨Q,hQ,he⟩ := h.shift r
    apply hQ.mixed (r := 5) (s := 3) (j := 0) hn (by decide) (by decide) (by decide) (by decide)
    · right
      intro i lo hi
      interval_cases i
      · exact fun hf => u5 ((he 5 (by decide)).mp hf)
      · exact fun hf => u6 ((he 6 (by decide)).mp hf)
      · exact fun hf => u7 ((he 7 (by decide)).mp hf)
    · intro i hi
      interval_cases i
    · intro i lo hi
      interval_cases i
      · exact (he 4 (by decide)).mpr u4
    · exact fun hf => u0 ((he 0 (by decide)).mp hf)
    · exact fun hf => u3 ((he 3 (by decide)).mp hf)
    · exact .inl ⟨(he 1 (by decide)).mpr u1,fun hf => u2 ((he 2 (by decide)).mp hf)⟩
  by_cases h1 : p 1
  · by_cases h3 : p 3
    · by_cases h4 : p 4
      · exact (ban12s 3 h3 h4 h0 h1).elim
      · by_cases h7 : p 7
        · exact (ban11s 3 h3 h7 h0 h1).elim
        · by_cases h5 : p 5
          · by_cases h6 : p 6
            · exact (ban12s 0 h0 h1 h5 h6).elim
            · exact (ban11r 3 h3 h4 h5 h6 h7 h0 h1).elim
          · by_cases h6 : p 6
            · exact (ban11l 3 h3 h4 h5 h6 h7 h0 h1).elim
            · by_cases h2 : p 2
              · exact (ban30s 7 h2 h3 h4 h5 h6).elim
              · exact (ban22r 0 h0 h1 h2 h3 h4 h5 h6 h7).elim
    · by_cases h2 : p 2
      · by_cases h4 : p 4
        · exact (ban11s 4 h4 h0 h1 h2).elim
        · by_cases h5 : p 5
          · exact (ban21s 5 h5 h1 h2 h3 h4).elim
          · exact (ban30s 6 h1 h2 h3 h4 h5).elim
      · by_cases h4 : p 4
        · exact (ban21s 4 h4 h0 h1 h2 h3).elim
        · exact (ban30s 5 h0 h1 h2 h3 h4).elim
  · by_cases h2 : p 2
    · exact ⟨h1,h2⟩
    · by_cases h3 : p 3
      · by_cases h7 : p 7
        · exact (ban21s 3 h3 h7 h0 h1 h2).elim
        · by_cases h4 : p 4
          · by_cases h6 : p 6
            · exact (ban11r 6 h6 h7 h0 h1 h2 h3 h4).elim
            · by_cases h5 : p 5
              · exact (ban21s 0 h0 h4 h5 h6 h7).elim
              · exact (ban30s 0 h3 h4 h5 h6 h7).elim
          · by_cases h5 : p 5
            · by_cases h6 : p 6
              · exact (ban11l 0 h0 h1 h2 h3 h4 h5 h6).elim
              · exact (ban21l 0 h0 h1 h2 h3 h4 h5 h6 h7).elim
            · by_cases h6 : p 6
              · exact (ban21l 3 h3 h4 h5 h6 h7 h0 h1 h2).elim
              · exact (ban30r 7 h7 h0 h1 h2 h3 h4 h5 h6).elim
      · by_cases h4 : p 4
        · exact (ban31s 4 h4 h0 h1 h2 h3).elim
        · by_cases h7 : p 7
          · exact (ban30s 4 h7 h0 h1 h2 h3).elim
          · by_cases h5 : p 5
            · by_cases h6 : p 6
              · exact (ban22r 5 h5 h6 h7 h0 h1 h2 h3 h4).elim
              · exact (ban30r 4 h4 h5 h6 h7 h0 h1 h2 h3).elim
            · by_cases h6 : p 6
              · exact (ban30l 4 h4 h5 h6 h7 h0 h1 h2 h3).elim
              · obtain ⟨j,hj,hj₀,hj'⟩ := nonalgebraic_partner hn h.valid h.closes (by decide : 0 < 8) h0
                interval_cases j
                · exact (hj₀ rfl).elim
                · exact (h1 hj').elim
                · exact (h2 hj').elim
                · exact (h3 hj').elim
                · exact (h4 hj').elim
                · exact (h5 hj').elim
                · exact (h6 hj').elim
                · exact (h7 hj').elim

def AlternatingEight (P : Path n) : Prop :=
  ∀ i < 8, FreePos P i ↔ ¬ FreePos P ((i+1)%8)

theorem Eight.alternates (h : Eight P g) (hn : 1 ≤ n) : AlternatingEight P := by
  have step (i) (hi : i < 8) (hf : FreePos P i) :
      ¬ FreePos P ((i+1)%8) ∧ FreePos P ((i+2)%8) := by
    obtain ⟨Q,hQ,he⟩ := h.shift i
    have hx := hQ.step_two hn ((he 0 (by decide)).mpr (by rwa [Nat.add_zero,Nat.mod_eq_of_lt hi]))
    exact ⟨fun hh => hx.1 ((he 1 (by decide)).mpr hh),(he 2 (by decide)).mp hx.2⟩
  obtain ⟨i,hi,hf⟩ := h.free hn
  have even (k : ℕ) : FreePos P ((i+2*k)%8) := by
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      convert (step _ (by omega) ih).2 using 1
      omega
  intro j hj
  refine ⟨fun h' => (step j hj h').1,fun hh => ?_⟩
  have ht : ∀ k : ℕ, (i+2*k)%8 ≠ (j+1)%8 := fun k he => hh (he ▸ even k)
  have := ht 0
  have := ht 1
  have := ht 2
  have := ht 3
  have he : ∃ k, (i+2*k)%8 = j := by
    by_contra! hne
    have := hne 0
    have := hne 1
    have := hne 2
    have := hne 3
    omega
  obtain ⟨k,rfl⟩ := he
  exact even k

end Ivrii.Formal
