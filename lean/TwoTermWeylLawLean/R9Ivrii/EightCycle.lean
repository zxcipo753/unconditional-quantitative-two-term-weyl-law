module
public import TwoTermWeylLawLean.R9Ivrii.TwinWindow

/-! # Sliding a window along a signed identity of length eight -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

structure Eight (P : Path n) (g : Motion n) : Prop where
  valid : Valid 8 P
  closes : IdentityOnLines 8 P g
  nonzero : action 8 P g ≠ 0

theorem Eight.nonlinear (h : Eight P g) (hn : 1 ≤ n) (i : ℕ) (hi : i < 8) :
    ¬ IsHyperplaneStep P i := by
  intro hh
  obtain ⟨Q,b',hQ,hb,he⟩ := push_hyperplane (q := 7) h.valid h.closes hi hh
  exact h.nonzero (he.symm.trans (formal_seven hn hQ hb))

theorem Eight.reverse (h : Eight P g) : Eight (P.back 8) g.inverse := by
  refine ⟨h.valid.back,reverse_identity (q := 7) h.valid h.closes,?_⟩
  rw [reverse_action h.closes]
  exact neg_ne_zero.mpr h.nonzero

theorem Eight.next (h : Eight P g) : ∃ s, Eight (P.cycle 7 g s) g := by
  obtain ⟨s,hs⟩ := h.closes.2
  refine ⟨s,h.valid.cycle h.closes.1 hs,cycle_identity _ _ _ _,?_⟩
  rw [cycle_action (q := 7) h.valid h.closes.1 hs]
  exact h.nonzero

theorem Eight.slide (h : Eight P g) :
    ∃ F : ℕ → Path n, F 0 = P ∧ (∀ i, Eight (F i) g) ∧
      ∀ i, ∃ s, F (i+1) = (F i).cycle 7 g s := by
  let S := {Q : Path n // Eight Q g}
  let step (Q : S) : S :=
    ⟨Q.val.cycle 7 g (Classical.choose Q.property.next),Classical.choose_spec Q.property.next⟩
  let T : ℕ → S := Nat.rec ⟨P,h⟩ (fun _ Q => step Q)
  exact ⟨fun i => (T i).val,rfl,fun i => (T i).property,
    fun i => ⟨Classical.choose (T i).property.next,rfl⟩⟩

variable {F : ℕ → Path n}
def Slides (F : ℕ → Path n) (g : Motion n) : Prop :=
  (∀ i, Eight (F i) g) ∧ ∀ i, ∃ s, F (i+1) = (F i).cycle 7 g s

theorem Slides.window (h : Slides F g) (i : ℕ) {j r : ℕ} (hj : j+r ≤ 8) :
    Recovers (F (i+j)) r ↔ Recovers ((F i).suffix j) r := by
  induction j generalizing i with
  | zero =>
    simp only [Nat.add_zero]
    have he : (F i).suffix 0 = F i := by simp [Path.suffix]
    rw [he]
  | succ j ih =>
    rw [show i+(j+1) = i+1+j by omega,ih (i+1) (by omega)]
    obtain ⟨s,he⟩ := h.2 i
    rw [he]
    have hm : marks (((F i).cycle 7 g s).suffix j) r = marks ((F i).suffix (j+1)) r := by
      ext x
      unfold marks
      apply exists_congr
      intro k
      apply and_congr_right
      intro hk
      simp only [Path.suffix,Path.cycle,show j+(k+1) ≤ 7 by omega,show j+k < 7 by omega,
        ite_true,show j+(k+1)+1 = j+1+(k+1) by omega,show j+k+1 = j+1+k by omega]
    have hj' : j ≤ 7 := by omega
    have hp : (((F i).cycle 7 g s).suffix j).p 0 = ((F i).suffix (j+1)).p 0 := by
      simp [Path.suffix,Path.cycle,hj']
    have huu : (((F i).cycle 7 g s).suffix j).u 0 = ((F i).suffix (j+1)).u 0 := by
      simp [Path.suffix,Path.cycle,hj']
    have heq : ∀ e b, Start (((F i).cycle 7 g s).suffix j) e b ↔ Start ((F i).suffix (j+1)) e b := by
      intro e b
      constructor
      · rintro ⟨he,hc,hj''⟩
        rw [huu] at he
        rw [huu,hp] at hc
        exact ⟨he,hc,hj''⟩
      · rintro ⟨he,hc,hj''⟩
        rw [← huu] at he
        rw [← huu,← hp] at hc
        exact ⟨he,hc,hj''⟩
    unfold Recovers cut pathField
    simp only [heq,hm,huu]

theorem Slides.four (h : Slides F g) (i : ℕ) (ha : ∀ j < 4, ¬ FreePos (F i) (4+j)) :
    Recovers (F i) 4 ∨ Recovers (F (i+4)) 4 := by
  rw [h.window i (by decide : 4+4 ≤ 8)]
  have hh := h.1 i
  exact (split_recovery (r := 4) (s := 4) hh.valid hh.closes hh.nonzero ha).imp_left
    (fun hr => hr.front (hh.valid.prefix (by decide)))

theorem Slides.point (h : Slides F g) (i : ℕ) {j : ℕ} (hj : j < 8) :
    (F (i+j)).p 1 = (F i).p (j+1) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [show i+(j+1) = i+1+j by omega,ih (i+1) (by omega)]
    obtain ⟨s,he⟩ := h.2 i
    rw [he]
    simp [Path.cycle,show j+1 ≤ 7 by omega]

theorem Slides.period (h : Slides F g) (i : ℕ) :
    (F (i+8)).p 1 = g.inverse.apply ((F i).p 1) := by
  rw [show i+8 = i+1+7 by omega,h.point (i+1) (by decide : 7 < 8)]
  obtain ⟨s,he⟩ := h.2 i
  rw [he]
  rfl

end Ivrii.Formal
