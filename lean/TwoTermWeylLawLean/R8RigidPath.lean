module
public import TwoTermWeylLawLean.R8FourFlights
public import TwoTermWeylLawLean.R8BendRank

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q : ℕ}

namespace Path
variable {A K : Type} [CommRing A] [Algebra ℚ A] [IsDomain A] [_root_.Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

def Survives (p : Path d q D e) :=
  let j := algebraMap A (FractionRing A)
  ¬p.LowRank ∧ p.fourActive j ∧
    (∀ i ∈ Icc 1 q, ∀ k ∈ Icc 1 q, ¬p.twoCenters j i k) ∧
    (∀ i ∈ Icc 1 q, ∀ k ∈ Icc i q, p.exceptional j i k → 2*p.runLength i k = p.action)

theorem survives [CharZero A] (p : Path d q D e) (hr : Anisotropic A)
    (hd : 2 ≤ d) (hq : 4 ≤ q) : p.Survives := by
  have hj := IsFractionRing.injective A (FractionRing A)
  have hf := fraction_real hr (FractionRing A)
  refine ⟨p.not_low_rank hr hd (by omega),p.four_flights _ hj hf hd hq,
    fun _ hi _ hk => p.no_two_centers _ hj hf hd hi hk,?_⟩
  intro i hi k hk
  exact p.exception_length _ hj hf (by omega) hi ⟨hi.1.trans hk.1,hk.2⟩ hk.1

end Path

def exclusion (d q : ℕ) : Prop :=
  ∀ {A K : Type} [CommRing A] [Algebra ℚ A] [IsDomain A] [CharZero A] [_root_.Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {D : Fin (2*(d-1)) → Derivation ℚ A A}
    {e : A →+* K} (p : Path d q D e), Anisotropic A → ¬p.Survives

theorem failure_of_exclusion (hd : 2 ≤ d) (hq : 4 ≤ q) (h : exclusion d q) :
    (failures d q).Nonempty := by
  by_contra hn
  let n := 2*(d-1)
  have : IsDomain (Series n) := core_domain delta (center n)
  have : CharZero (Series n) := by
    constructor
    intro a b he
    have ht := congrArg (coeff n) he
    rw [map_natCast,map_natCast] at ht
    exact_mod_cast ht
  obtain ⟨p⟩ := path_of_unbounded (by omega) hn
  have hr : Anisotropic (Series n) := core_real delta (center n)
  exact h p hr (p.survives hr hd hq)

end Weyl.Jet.Infinite
