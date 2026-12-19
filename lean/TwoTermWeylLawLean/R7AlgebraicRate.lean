module
public import TwoTermWeylLawLean.R7FractionRate

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

variable [IsDomain A] [Algebra A F] [IsFractionRing A F]

def observed (j : A →+* F) (f : Fin m → A) :=
  (p.endpoint j 1 ⊔ Subring.closure (range f) : Subring A).map j

theorem ratio_rate [CharZero F] (f : Fin m → A)
    {z} (hz : p.posMap (algebraMap A F) 1 z = 0)
    (ha : ∀ i, rate (D:=D) (algebraMap A F) z (f i) = 0)
    {s : A} (hs : algebraMap A F s ≠ 0) {a : A}
    (he : IsAlgebraic (p.observed (algebraMap A F) f) (algebraMap A F a / algebraMap A F s)) :
    rate (D:=D) (algebraMap A F) z a =
      rate (D:=D) (algebraMap A F) z s / algebraMap A F s * algebraMap A F a := by
  let j := algebraMap A F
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
  have ht : p.endpoint j 1 ⊔ Subring.closure (range f) ≤ R := by
    apply sup_le (fun _ h => h z hz)
    apply Subring.closure_le.mpr
    rintro _ ⟨r,rfl⟩
    exact ha r
  obtain ⟨r,hr,had,hm⟩ := fraction_rate (rate (D:=D) j z) (rate_add j z) (rate_mul j z)
  have hh : r (j a / j s) = 0 := by
    by_contra hn
    apply transcendence (RingHom.id F) Function.injective_id r had hm (p.observed j f) _ hn he
    rintro _ ⟨b,hb,rfl⟩
    rw [hr]
    exact ht hb
  have h := hm (j a / j s) (j s)
  rw [div_mul_cancel₀ _ hs,hr,hr,hh,mul_zero,add_zero] at h
  exact h.trans (by ring)

end Path
end Weyl.Jet.Infinite
