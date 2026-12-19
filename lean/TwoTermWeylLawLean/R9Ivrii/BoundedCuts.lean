module
public import TwoTermWeylLawLean.R9Ivrii.LargeInterval
public import TwoTermWeylLawLean.R9Ivrii.Dynamical.SplitReduction

/-! # A bounded-degree contact inside any remaining exceptional word -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {m l : ℕ → ℕ} {r s : ℕ}

theorem large_exclude (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hd : LargeContacts (P.suffix 1) q m (q+5)) : ¬ Recovers P (q+1) := by
  rintro ⟨e,b,hs,hx⟩
  obtain ⟨a,c,ha,hc,hj⟩ := h.full_at 1 (by omega)
  have ht : Start (P.suffix 1) a c := ⟨ha,hc,hj⟩
  apply stable_after_one hn h hs ht (hd.stable (h.suffix (by omega)) ht)
  have hy := imaginaryBase_mem (fracToAlg n) (phaseI n)
    (scale_at_earlier_cut (PhaseFrac n) hs h (by omega : 1 ≤ q+1) hx a)
  rw [scale,map_inv₀] at hy
  rw [marked,pathField_complex_eq]
  exact hy

theorem formal_large (hn : 1 ≤ n) (hv : Valid (q+2) P)
    (hi : IdentityOnLines (q+2) P g) (hd : LargeContacts (P.suffix 1) q m (q+5)) :
    action (q+2) P g = 0 := by
  by_contra he
  obtain ⟨e,b,hb,ha,hj⟩ := hv.full
  have hs : Start P e b := ⟨hb,ha,hj⟩
  exact large_exclude hn (hv.prefix (Nat.le_succ _)) hd
    ⟨e,b,hs,orientation_at_cut (q := q+1) (PhaseFrac n) hn hv hi he hs⟩


def BoundedContact (P : Path n) (q : ℕ) : Prop :=
  ∃ i < q, ∃ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval (P.graph i).plot F = 0 ∧
    Irreducible (complexifyPoly (Axis n) F) ∧ 2 ≤ F.totalDegree ∧ F.totalDegree ≤ q+4

theorem large_or_bounded (h : Valid q P) :
    (∃ m, LargeContacts P q m (q+5)) ∨ BoundedContact P q := by
  by_cases hb : BoundedContact P q
  · exact .inr hb
  left
  have hc (i : ℕ) : ∃ m, i < q → ContactSize P i m ∧ (m = 0 ∨ q+5 ≤ m) := by
    by_cases hi : i < q
    swap
    · exact ⟨0,fun hh => (hi hh).elim⟩
    by_cases hp : PlaneOrNonalgebraic (P.graph i) (P.p (i+1))
    · exact ⟨0,fun _ => ⟨.inl ⟨rfl,hp⟩,.inl rfl⟩⟩
    obtain ⟨F,hz,hir,hd,_⟩ := (h.suffix (show i+1 ≤ q from hi)).contact_equation hp
    have hl : q+5 ≤ F.totalDegree := by
      by_contra he
      exact hb ⟨i,hi,F,hz,hir,hd,by omega⟩
    exact ⟨F.totalDegree,fun _ => ⟨.inr ⟨by omega,F,hz,hir,rfl⟩,.inr hl⟩⟩
  choose m hm using hc
  exact ⟨m,hm⟩

theorem Recovers.bounded (hr : Recovers P (q+1)) (hn : 1 ≤ n)
    (h : Valid (q+1) P) : BoundedContact (P.suffix 1) q := by
  rcases large_or_bounded (h.suffix (by omega : 1+q ≤ q+1)) with ⟨m,hd⟩|hb
  · exact (large_exclude hn h hd hr).elim
  exact hb

def BoundedCuts (P : Path n) (q : ℕ) : Prop :=
  ∀ r s, (r+1)+(s+1) = q → (∀ i < s+1, ¬ FreePos (P.suffix (r+1)) i) →
    BoundedContact (P.suffix 1) r ∨ BoundedContact ((P.suffix (r+1)).suffix 1) s

theorem bounded_cuts (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (he : action q P g ≠ 0) : BoundedCuts P q := by
  rintro r s rfl ha
  have hv := h.prefix (by omega : r+1 ≤ (r+1)+(s+1))
  exact (split_recovery h hi he ha).imp (fun hr => (hr.front hv).bounded hn hv)
    (fun hr => hr.bounded hn (h.suffix (le_refl _)))

theorem formal_split_large (hn : 1 ≤ n) (h : Valid ((r+1)+(s+1)) P)
    (hi : IdentityOnLines ((r+1)+(s+1)) P g)
    (ha : ∀ i < s+1, ¬ FreePos (P.suffix (r+1)) i)
    (hl : LargeContacts (P.suffix 1) r m (r+5))
    (hr : LargeContacts ((P.suffix (r+1)).suffix 1) s l (s+5)) :
    action ((r+1)+(s+1)) P g = 0 := by
  by_contra he
  have hv := h.prefix (by omega : r+1 ≤ (r+1)+(s+1))
  exact (split_recovery h hi he ha).elim (fun hh => large_exclude hn hv hl (hh.front hv))
    (large_exclude hn (h.suffix (le_refl _)) hr)

end Ivrii.Formal
