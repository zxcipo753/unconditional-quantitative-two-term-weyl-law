module
public import TwoTermWeylLawLean.R9Ivrii.MiddleParity

/-! # The base change supplied by a quadratic middle contact -/
@[expose] public section
noncomputable section
namespace Ivrii.Formal
open NullArc
variable {n q : ℕ} {P : Path n} {g : Motion n} {e a f k : Axes n} {b c d t : Vars n → R n}
local notation "φ" => AlgHom.toRingHom (phaseEmb n)
local notation "ι" => algebraMap (R n) (PhaseFrac n)

variable {M : Type} [Field M] [CharZero M] {L H N K E : Subfield M} {m : ℕ} {x : M}

theorem Wing.change (h : Wing K H x m) (hl : K = K ⊔ L ∨ SimpleExtension K (K ⊔ L)) :
    (∃ N δ, SymSplit (K ⊔ L) (H ⊔ (K ⊔ L)) N m δ) ∨
    SafeNormal (K ⊔ L) (H ⊔ (K ⊔ L)) x := by
  obtain ⟨N,δ,s,ho⟩ := h
  rcases hl with he|t'
  · rw [← he]
    exact .inl ⟨_,_,s⟩
  rcases t'.disjoint_or_le (s.hEH.trans s.hHN) with hd|hle
  · have hs := s.base_change t'.1.le hd
    rw [sup_assoc,sup_left_idem] at hs
    exact .inl ⟨_,_,hs⟩
  exact .inr ⟨_,s.normal.raise t'.1.le hle,sup_le (le_sup_left.trans s.hHN) hle,ho⟩

theorem Wing.quadratic (h : Wing K H x m) (hm : 3 ≤ m)
    (hl : K = K ⊔ L ∨ ∃ T ε, SymSplit K (K ⊔ L) T 2 ε) :
    StableSquares (K ⊔ L) (H ⊔ (K ⊔ L)) := by
  obtain ⟨N,δ,s,_⟩ := h
  rcases hl with he|⟨T,ε,t'⟩
  · rw [← he]; exact .sheet s hm
  rw [show H ⊔ (K ⊔ L) = (H ⊔ K) ⊔ (K ⊔ L) by rw [sup_assoc,sup_left_idem]]
  rcases t'.simple.disjoint_or_le (s.hEH.trans s.hHN) with hd|hle
  · exact .sheet (s.base_change t'.hEH hd) hm
  apply s.stable_restriction hm t'.hEH hle
  intro S hs hr
  obtain ⟨j,hj,_,hj2,heq⟩ := t'.quadratic_eq_and_sq_cases.2.1
  have hjs := hr j (hle hj) (hj2.symm ▸ hs t'.hΔE)
  exact inf_le_right.trans (heq.le.trans (insertRoot_le hs hjs))

theorem ExactSheet.quad {c : Vars n → M} [Algebra ℂ M] [Algebra ℝ M] [IsScalarTower ℝ ℂ M]
    [IsAlgClosed M] (h : ExactSheet 2 a c L) (l : ExactSheet m a c H)
    (hm : 2 ≤ m) (hc : AlgebraicIndependent ℂ c) :
    H = H ⊔ L ∨ ∃ T ε, SymSplit H (H ⊔ L) T 2 ε := by
  obtain ⟨F,j,i,⟨w⟩,hf,hd,hy,rfl⟩ := h
  obtain ⟨G,o,k,⟨v⟩,hg,rfl,ht,rfl⟩ := l
  obtain ⟨δ,s⟩ := w.split a hc hf hy hd.ge
  obtain ⟨ε,r⟩ := v.split a hc hg ht hm
  rw [hd] at s
  rcases r.simple.disjoint_or_le (s.hEH.trans s.hHN) with hj|hle
  · rw [sup_comm]; exact .inr ⟨_,δ,s.base_change r.hEH hj⟩
  rw [← s.quadratic_eq_and_sq_cases.1] at hle
  rw [s.simple.eq_of_le r.simple.1 hle,sup_idem]
  exact .inl rfl

end Ivrii.Formal
