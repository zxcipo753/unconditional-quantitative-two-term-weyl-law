module
public import TwoTermWeylLawLean.R9Ivrii.SheetQuotient

/-! # Extending a symmetric sheet from either end of a marked interval -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord
variable {M : Type} [Field M] [CharZero M] {K H E N T : Subfield M} {m r : ℕ} {δ ε : M}

def Apart (m r : ℕ) : Prop :=
  m ≠ r ∧ ¬ (m = 4 ∧ r = 3) ∧ ¬ (m = 3 ∧ r = 4)

theorem Apart.symm (h : Apart m r) : Apart r m :=
  ⟨Ne.symm h.1,fun ⟨h1,h2⟩ => h.2.2 ⟨h2,h1⟩,fun ⟨h1,h2⟩ => h.2.1 ⟨h2,h1⟩⟩

def ExactLayer (K H : Subfield M) (m : ℕ) : Prop :=
  (m = 0 ∧ RegularOver K H) ∨ (3 ≤ m ∧ ∃ N δ, SymSplit K H N m δ)

theorem ExactLayer.extend (h : ExactLayer K H m) (l : ExactLayer K E r)
    (hm : 3 ≤ m) (ha : 3 ≤ r → Apart m r) :
    ExactLayer E (H ⊔ E) m := by
  rcases h with ⟨h0,_⟩|⟨_,N,δ,s⟩
  · omega
  right
  refine ⟨hm,_,δ,s.base_change (l.elim (fun h => h.2.1) (by
    rintro ⟨_,_,_,t⟩; exact t.hEH)) ?_⟩
  rcases l with ⟨_,hr⟩|⟨hr,T,ε,t⟩
  · exact fun z hz he => hr.2 z he (isAlgebraic_of_symSplit s z hz)
  rcases t.simple.disjoint_or_le (s.hEH.trans s.hHN) with hd|hle
  · exact hd
  exact ((s.degree_of_le t hm hr hle).elim (Ne.symm (ha hr).1) (ha hr).2.1).elim

variable {n q : ℕ} {P : Path n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

def ContactSize (P : Path n) (i m : ℕ) : Prop :=
  (m = 0 ∧ PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) ∨
  (3 ≤ m ∧ ∃ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval (P.graph i).plot F = 0 ∧
    Irreducible (complexifyPoly (Axis n) F) ∧ F.totalDegree = m)

def Spaced (P : Path n) (q : ℕ) (d : ℕ → ℕ) : Prop :=
  (∀ i < q, ContactSize P i (d i)) ∧
  ∀ i j, i < j → j < q → 3 ≤ d i → 3 ≤ d j → Apart (d i) (d j)

theorem Valid.free_layer (h : Valid (q+1) P) (hs : Start P e b)
    (hp : PlaneOrNonalgebraic (P.graph q) (P.p (q+1))) :
    ExactLayer (marked P b q) (marked P b (q+1)) 0 := by
  refine .inl ⟨rfl,path_mono _ _ _ (Nat.le_succ _),?_⟩
  rcases hp with ha|ha
  · exact nonalg_step_closed_C n h hs.first hs.chart hs.jac ha
  unfold marked
  rw [pathField_complex_eq,pathField_complex_eq,
    plane_step_eq (PhaseFrac n) h hs.first hs.chart hs.jac ha]
  exact fun _ hy _ => hy

theorem Valid.first_layer (h : Valid 1 P) (hs : Start P e b) (hd : ContactSize P 0 m) :
    ExactLayer (marked P b 0) (marked P b 1) m := by
  rcases hd with ⟨rfl,hp⟩|⟨hm,F,hz,hf,rfl⟩
  · exact h.free_layer hs hp
  unfold marked
  rw [path_zero]
  obtain ⟨δ,s⟩ := h.symmetric_contact hs hz hf (by omega)
  exact .inr ⟨hm,_,δ,s⟩

theorem Valid.left_free_layer (h : Valid (q+1) P) (hs : Start P e b)
    (ht : Start (P.suffix 1) a c)
    (hp : PlaneOrNonalgebraic (P.graph 0) (P.p 1)) :
    ExactLayer (marked (P.suffix 1) c q) (marked P b (q+1)) 0 := by
  obtain ⟨f,d,hf,hl,hj⟩ := h.full_at (q+1) le_rfl
  have hr : Start (P.back (q+1)) f d := ⟨hf,hl,hj⟩
  have he : marked (P.suffix 1) c q = marked (P.back (q+1)) d q := by
    unfold marked
    rw [pathField_complex_eq,pathField_complex_eq]
    exact congrArg (complexifySubfield n) (congrArg IntermediateField.toSubfield
      (reverse_segment (PhaseFrac n) h (Nat.add_comm 1 q) ht.first ht.chart hf hl))
  rw [he]
  unfold marked
  rw [pathField_reverse_C n h hs.first hs.chart hf hl]
  apply h.back.free_layer hr
  rw [P.back_contact (by omega : q < q+1)]
  simpa only [Path.back,Nat.sub_self] using hp

end Ivrii.Formal
