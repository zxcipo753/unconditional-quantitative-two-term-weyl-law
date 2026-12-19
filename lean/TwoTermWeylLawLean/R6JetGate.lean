module
public import TwoTermWeylLawLean.R6Nonlinear

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)



/-- Three ways for a flight to degenerate. The first two tests also
apply in dimension two. In the third test the coefficients may depend
on the full phase point. -/
def Degenerate (j : A →+* F) : Prop :=
  ∃ i ∈ Icc 1 q,
    let k := if i=q then 1 else i+1
    (∃ a, (a = i ∨ a = k) ∧ IsAlgebraic (p.endpoint j a) (p.l i)) ∨
    ∃ f g : A, IsAlgebraic (p.endpoint j i) f ∧ IsAlgebraic (p.endpoint j k) g ∧
      (p.l i = f+g ∨ (3 ≤ d ∧ ∃ u v h : A, h ≠ 0 ∧
        ∀ a, u * D a f + v * D a g = h * D a (p.l i)))

theorem rigid [CharZero A] [IsDomain A] (hd : 2 ≤ d) (j : A →+* F)
    (hj : Function.Injective j) : ¬ p.Degenerate j := by
  rintro ⟨i,hi,he⟩
  rcases he with ⟨a,ha,he⟩|⟨f,g,hf,hg,he⟩
  · exact p.length_transcendental j hd hj hi a ha he
  have h₁ := p.algebraic_mem j hj _ _ hf
  have h₂ := p.algebraic_mem j hj _ _ hg
  rcases he with he|⟨hd',u,v,h,hn,he⟩
  · exact p.length_not_sum j hj hd hi h₁ h₂ he
  exact hn (p.no_relation hd' j hj hi h₁ h₂ he)

end Path

def degeneracy (d q : ℕ) : Prop :=
  ∀ {A K : Type} [CommRing A] [Algebra ℚ A] [IsDomain A] [_root_.Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K} (p : Path d q D e),
    p.Degenerate (algebraMap A (FractionRing A))

theorem failure_of_degeneracy (hd : 2 ≤ d) (hq : 1 ≤ q) (hg : degeneracy d q) :
    (failures d q).Nonempty := by
  apply failure_of_obstructed hq
  intro R L _ _ _ _ _ _ D e
  have hc : CharZero R := by
    constructor
    intro m n he
    have ht := congrArg e he
    rw [map_natCast,map_natCast] at ht
    exact_mod_cast ht
  exact ⟨fun p => p.rigid hd _ (IsFractionRing.injective R (FractionRing R)) (hg p)⟩

end Weyl.Jet.Infinite
