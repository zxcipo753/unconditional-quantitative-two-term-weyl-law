module
public import TwoTermWeylLawLean.R6Freedom
public import TwoTermWeylLawLean.R6Transcendence

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)


variable (j : A →+* F)

def endpoint (i : ℕ) := still D j (p.posMap j i)

theorem coordinate_mem (i : ℕ) (b : Fin d) : p.P i b ∈ p.endpoint j i := by
  intro x hx
  exact congrFun hx b

theorem constant_mem (i : ℕ) {a : A} (ha : ∀ k, D k a = 0) : a ∈ p.endpoint j i := by
  intro x _
  simp [rate,dotProduct,ha]

theorem action_mem (hq : 1 ≤ q) (i : ℕ) : p.action ∈ p.endpoint j i :=
  p.constant_mem j i (p.action_constant hq)

/-- The length of each flight is transcendental over the ring of all
functions invariant under variations fixing either one of its ends. -/
theorem length_transcendental [IsDomain A] [CharZero A] (hd : 2 ≤ d) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) (k : ℕ) (hk : k = i ∨ k = (if i=q then 1 else i+1)) :
    Transcendental (p.endpoint j k) (p.l i) := by
  obtain ⟨x,hx,hz⟩ := p.length_free hd j hj hi k hk
  exact transcendence j hj (rate (D:=D) j x) (rate_add j x) (rate_mul j x)
    (p.endpoint j k) (fun _ ha => ha x hx) hz

include j in
theorem length_changes (hd : 2 ≤ d) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) : ∃ a, D a (p.l i) ≠ 0 := by
  obtain ⟨x,_,hx⟩ := p.length_free hd j hj hi i (Or.inl rfl)
  by_contra! hn
  exact hx (by simp [rate,dotProduct,hn])

end Path
end Weyl.Jet.Infinite
