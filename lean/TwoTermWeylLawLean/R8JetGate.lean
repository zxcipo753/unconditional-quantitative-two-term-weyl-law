module
public import TwoTermWeylLawLean.R8AngularGap
public import TwoTermWeylLawLean.R8ReturnRank

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

variable [IsDomain A]

def LowRank : Prop :=
  let g := algebraMap A (FractionRing A)
  p.Compressed ∨
    (∃ k ∈ Icc 1 q, ∀ i ∈ Icc 1 q, i ≠ k → IsAlgebraic (p.angular g i) (p.l i)) ∨
    ∃ m, ∃ f : Fin m → A, p.returnAlgebraic g (captured (D:=D) g f) ∧
      (m + finrank (FractionRing A) (p.stationarySpace g) < 2*(d-1)+1 ∨
        (m ≤ d-1 ∧ Odd q))

theorem not_low_rank [CharZero A] (hr : Anisotropic A) (hd : 2 ≤ d) (hq : 1 ≤ q) :
    ¬p.LowRank := by
  rintro (hc|⟨k,hk,h⟩|⟨m,f,hb,h⟩)
  · exact p.not_compressed hd hq hc
  · obtain ⟨i,hi,he,ht⟩ := p.angular_escape _ (IsFractionRing.injective A (FractionRing A)) hd hk
    exact ht (h i hi he)
  have he := p.encoding_rank (fraction_real hr (FractionRing A)) (by omega) hq f hb
  rcases h with hl|⟨hm,ho⟩
  · exact hl.not_ge he
  exact (Nat.not_even_iff_odd.mpr ho)
    (p.stationary_even _ (IsFractionRing.injective A (FractionRing A)) (by omega))

end Path

def lowRank (d q : ℕ) : Prop :=
  ∀ {A K : Type} [CommRing A] [Algebra ℚ A] [IsDomain A] [_root_.Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {D : Fin (2*(d-1)) → Derivation ℚ A A}
    {e : A →+* K} (p : Path d q D e), Anisotropic A → p.LowRank

theorem failure_of_lowRank (hd : 2 ≤ d) (hq : 1 ≤ q) (h : lowRank d q) :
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
  obtain ⟨p⟩ := path_of_unbounded hq hn
  have hr : Anisotropic (Series n) := core_real delta (center n)
  exact p.not_low_rank hr hd hq (h p hr)

end Weyl.Jet.Infinite
