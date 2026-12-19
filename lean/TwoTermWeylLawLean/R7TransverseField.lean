module
public import TwoTermWeylLawLean.R7BlindDirection

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

variable [IsDomain A] [CharZero A] [Algebra A F] [IsFractionRing A F]

/-- Adjoining any list of less than d−1 algebraic observables at the
opposite end to the entire endpoint ring still leaves a transcendental
flight length. This holds at either end of every edge. -/
theorem sparse_transcendence
    (hd : 1 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q) (f : Fin m → A) (hm : m < d-1)
    {s t : ℕ} (hst : let k := if i=q then 1 else i+1
      (s=i ∧ t=k) ∨ (s=k ∧ t=i))
    (hf : ∀ r, IsAlgebraic (p.endpoint (algebraMap A F) s) (f r)) :
    Transcendental ↥(p.endpoint (algebraMap A F) t ⊔ Subring.closure (range f)) (p.l i) := by
  let j := algebraMap A F
  have hj := IsFractionRing.injective A F
  obtain ⟨z,hz,ha,hb⟩ := p.constrained_flight (F:=F) hd hi f hm hst
    (fun r => p.algebraic_mem j hj _ _ (hf r))
  let R : Subring A :=
    { carrier := {y | rate (D:=D) j z y = 0}
      zero_mem' := by simp [rate,dotProduct]
      one_mem' := by simp [rate,dotProduct]
      add_mem' := by
        intro x y hx hy
        exact (rate_add j z x y).trans ((congrArg₂ (· + ·) hx hy).trans (zero_add _))
      neg_mem' := by
        intro x hx
        change rate (D:=D) j z x = 0 at hx
        change rate (D:=D) j z (-x) = 0
        simp only [rate,dotProduct,map_neg,neg_mul,Finset.sum_neg_distrib] at hx ⊢
        rw [hx,neg_zero]
      mul_mem' := by
        intro x y hx hy
        change rate (D:=D) j z x = 0 at hx
        change rate (D:=D) j z y = 0 at hy
        change rate (D:=D) j z (x*y) = 0
        rw [rate_mul,hx,hy,mul_zero,mul_zero,add_zero] }
  have ht : p.endpoint j t ⊔ Subring.closure (range f) ≤ R := by
    apply sup_le (fun _ h => h z hz)
    apply Subring.closure_le.mpr
    rintro _ ⟨r,rfl⟩
    exact ha r
  exact transcendence j hj (rate (D:=D) j z) (rate_add j z) (rate_mul j z) _
    (fun _ hx => ht hx) hb

end Path
end Weyl.Jet.Infinite
