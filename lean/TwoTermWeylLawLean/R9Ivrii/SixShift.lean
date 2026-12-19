module
public import TwoTermWeylLawLean.R9Ivrii.FreeFour

/-! # Cyclic separation of free positions in a six-step identity -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord
variable {n : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

def FreePos (P : Path n) (i : ℕ) := AlgebraicIndependent ℝ (P.p (i+1))

structure Six (P : Path n) (g : Motion n) : Prop where
  valid : Valid 6 P
  closes : IdentityOnLines 6 P g
  nonzero : action 6 P g ≠ 0

theorem Six.nonlinear (h : Six P g) (hn : 1 ≤ n) (i : ℕ) (hi : i < 6) :
    ¬ IsHyperplaneStep P i := by
  intro he
  obtain ⟨A,b,hA,hb,he'⟩ := push_hyperplane (q := 5) h.valid h.closes hi he
  exact h.nonzero (he'.symm.trans (formal_five hn hA hb))

theorem Six.reverse (h : Six P g) : Six (P.back 6) g.inverse := by
  refine ⟨h.valid.back,reverse_identity (q := 5) h.valid h.closes,?_⟩
  rw [reverse_action h.closes]
  exact neg_ne_zero.mpr h.nonzero

theorem Six.shift (h : Six P g) (r : ℕ) :
    ∃ Q, Six Q g ∧ ∀ i < 6, FreePos P ((r+i)%6) → FreePos Q i := by
  induction r with
  | zero =>
    exact ⟨P,h,fun i hi => by rw [Nat.zero_add,Nat.mod_eq_of_lt hi]; exact id⟩
  | succ r ih =>
    obtain ⟨Q,hq,hf⟩ := ih
    obtain ⟨s,hs⟩ := hq.closes.2
    refine ⟨Q.cycle 5 g s,⟨hq.valid.cycle hq.closes.1 hs,cycle_identity _ _ _ _,?_⟩,?_⟩
    · rw [cycle_action (q := 5) hq.valid hq.closes.1 hs]
      exact hq.nonzero
    intro i hi hh
    by_cases he : i = 5
    · subst i
      exact g.inverse.independent_apply (hf 0 (by decide) (by
        rwa [show (r+0)%6 = (r+1+5)%6 by omega]))
    have ht := hf (i+1) (by omega) (by rwa [show r+(i+1) = r+1+i by omega])
    simpa only [FreePos,Path.cycle,ite_eq_left (by omega : i+1 ≤ 5)] using ht

theorem Six.prefix (h : Six P g) (hn : 1 ≤ n) (hf : FreePos P 4) :
    Recovers P 4 := by
  obtain ⟨e,b,he,hc,hj⟩ := h.valid.full
  have hs : Start P e b := ⟨he,hc,hj⟩
  refine ⟨e,b,hs,?_⟩
  apply strip_nonalgebraic_orientation (PhaseFrac n) (h.valid.prefix (by decide : 5 ≤ 6))
    he hc hj (by decide : 4 ≤ 5) _ (orientation_at_cut (q := 5) (PhaseFrac n)
      hn h.valid h.closes h.nonzero hs)
  intro i hi hj'
  rw [show i = 4 by omega]
  exact .inl hf

theorem Six.separate (h : Six P g) (hn : 1 ≤ n) (hf : FreePos P 4) :
    ¬ FreePos P 0 ∧ ¬ FreePos P 3 := by
  obtain ⟨e,b,hs,hx⟩ := h.prefix hn hf
  have hv := h.valid.prefix (by decide : 4 ≤ 6)
  constructor
  · obtain ⟨a,c,ha,hc,hj⟩ := hv.full_at 4 le_rfl
    have hb : Start (P.back 4) a c := ⟨ha,hc,hj⟩
    intro hh
    apply three_nonplanar hn (hv.back.prefix (by decide)) hb (h.nonlinear hn 2 (by decide))
    apply strip_nonalgebraic_orientation (PhaseFrac n) hv.back ha hc hj (by decide : 3 ≤ 4) _
      ((reversed_field (PhaseFrac n) hv hs.first hs.chart ha hc).2.mp hx)
    intro i hi hj'
    rw [show i = 3 by omega]
    exact .inl hh
  · intro hh
    apply three_nonplanar hn (hv.prefix (by decide)) hs (h.nonlinear hn 1 (by decide))
    apply strip_nonalgebraic_orientation (PhaseFrac n) hv hs.first hs.chart hs.jac
      (by decide : 3 ≤ 4) _ hx
    intro i hi hj'
    rw [show i = 3 by omega]
    exact .inl hh

theorem Six.opposite (h : Six P g) (hn : 1 ≤ n) {i j : ℕ} (hi : i < 6) (hj : j < 6)
    (ha : FreePos P i) (hb : FreePos P j) : i = j ∨ (i+3)%6 = j := by
  by_contra he
  obtain ⟨r,hr,h0⟩ : ∃ r : ℕ,
      ((r+4)%6 = i ∨ (r+4)%6 = j) ∧
      (((r+0)%6 = i ∨ (r+0)%6 = j) ∨ ((r+3)%6 = i ∨ (r+3)%6 = j)) := by
    by_cases h1 : j = (i+1)%6 ∨ j = (i+4)%6
    · exact ⟨j+2,by omega,by omega⟩
    · exact ⟨i+2,by omega,by omega⟩
  obtain ⟨Q,hq,hf⟩ := h.shift r
  have hs (k : ℕ) (hk : k < 6) (heq : (r+k)%6 = i ∨ (r+k)%6 = j) : FreePos Q k :=
    hf k hk (heq.elim (fun ht => ht.symm ▸ ha) (fun ht => ht.symm ▸ hb))
  have hx := hq.separate hn (hs 4 (by decide) hr)
  exact h0.elim (fun h' => hx.1 (hs 0 (by decide) h')) (fun h' => hx.2 (hs 3 (by decide) h'))

end Ivrii.Formal
