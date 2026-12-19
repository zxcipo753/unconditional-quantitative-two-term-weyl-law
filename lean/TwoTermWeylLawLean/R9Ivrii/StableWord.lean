module
public import TwoTermWeylLawLean.R9Ivrii.StableTower

/-! # Arbitrarily long signed words with symmetric and regular layers -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc RegularWord

variable {M : Type} [Field M] {K : Subfield M}

theorem FiniteNormal.refl (K : Subfield M) : FiniteNormal K K := by
  let _ : Algebra K M := RingHom.toAlgebra K.subtype
  have he : subfieldToIF (le_refl K) = ⊥ := by
    rw [eq_bot_iff]
    exact fun x hx => IntermediateField.mem_bot.mpr ⟨⟨x,hx⟩,rfl⟩
  refine ⟨le_refl K,?_⟩
  rw [he]
  exact ⟨inferInstance,inferInstance⟩

theorem StableSquares.exclude {H E : Subfield M} {z : M} (ht : StableSquares K E)
    (hs : SheetOver K H z) (hz : z^2 ∈ K) (hk : z ∉ K) : z ∉ H ⊔ E := by
  intro hx
  rw [sup_comm] at hx
  rcases hs with rfl|⟨N,m,δ,_,s,ho⟩
  · exact hk (ht.2 _ (.refl _) z hz hx)
  · exact ho (ht.2 _ s.normal z hz (sup_le_sup_left s.hHN E hx))

variable {n q r : ℕ} {P : Path n} {g : Motion n} {e a : Axes n} {b c : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)

def marked (P : Path n) (b : Vars n → R n) (j : ℕ) :=
  (pathField ℂ φ b j P).toSubfield

def TowerLayer (P : Path n) (b : Vars n → R n) (i : ℕ) : Prop :=
  (P.graph i).nonalgebraic ∨ marked P b (i+1) = marked P b i ∨
    ∃ N m δ, 3 ≤ m ∧ SymSplit (marked P b i) (marked P b (i+1)) N m δ

theorem tower_layers (h : Valid q P) (hs : Start P e b) (hr : r ≤ q)
    (hl : ∀ i, r ≤ i → i < q → TowerLayer P b i) :
    StableSquares (marked P b r) (marked P b q) := by
  induction q,hr using Nat.le_induction with
  | base => exact .refl _
  | succ q hq ih =>
    apply (ih (h.prefix (Nat.le_succ q)) (fun i h1 h2 => hl i h1 (by omega))).trans
    rcases hl q hq (Nat.lt_succ_self _) with hf|he|⟨_,_,_,hm,ht⟩
    · apply StableSquares.regular
      refine ⟨path_mono _ _ _ (Nat.le_succ q),?_⟩
      exact nonalg_step_closed_C n h hs.first hs.chart hs.jac
        ((h.nonalgebraic_at (Nat.lt_succ_self q)).mp hf)
    · rw [he]
      exact .refl _
    · exact .sheet ht hm

theorem formal_stable_tail (hn : 1 ≤ n) (h : Valid (q+2) P)
    (hi : IdentityOnLines (q+2) P g) (ht : Start (P.suffix 1) a c)
    (ha : ¬ PlaneOrNonalgebraic (P.graph 0) (P.p 1))
    (hl : ∀ i < q, TowerLayer (P.suffix 1) c i) : action (q+2) P g = 0 := by
  have h₀ := h.prefix (by omega : 1 ≤ q+2)
  have hr : Start (P.back 1) a c := ⟨ht.first,ht.chart,ht.jac⟩
  obtain ⟨F,hz,hir,hd,_⟩ := h₀.back.contact_equation ha
  obtain ⟨δ,s⟩ := h₀.back.symmetric_contact hr hz hir hd
  obtain ⟨_,⟨w⟩⟩ := h₀.back.section_tangent hr hz hir hd
  have hc : AlgebraicIndependent ℂ (phaseEmb n ∘ c) :=
    ((independent_of_jacobian hr.jac).map' (phaseEmb_injective n)).extendScalars ℂ
  have hy := (h₀.back.incidence 0 Nat.one_pos).section_root
    (fun i => (incident_shift_coordinates h₀.back hr.chart i).2) hz
  have hs := scale_rational_direction (K := ℂ) («ι» := φ) (phaseEmb_injective n)
    hr.first (fun i => (hr.chart i).1)
  have ho := w.no_direction hc hir hd hy (scale_square («ι» := φ) (phaseEmb_injective n)
    hr.first (fun i => (hr.chart i).1) (h₀.back.unit 0 (Nat.zero_le _)))
  have hw := tower_layers (h.suffix (by omega : 1+q ≤ q+2)) ht (Nat.zero_le q) (fun i _ => hl i)
  unfold marked at hw
  rw [path_zero] at hw
  obtain ⟨e,b,he,hb,hj⟩ := h.full
  by_contra hne
  have hx := orientation_at_cut_C (q := q+1) hn h hi hne (show Start P e b from ⟨he,hb,hj⟩)
    (by omega : 1 ≤ q+1) a
  rw [pathField_split_C n (h.prefix (Nat.le_succ _)) (by omega : 1 ≤ q+1) he hb ht.first ht.chart,
    pathField_reverse_C n h₀ he hb ht.first ht.chart,show q+1-1 = q by omega,sup_comm] at hx
  exact ho (hw.2 _ s.normal _ (hs.square (h₀.back.unit 0 (Nat.zero_le _)))
    (sup_le_sup_left s.hHN _ hx))

end Ivrii.Formal
