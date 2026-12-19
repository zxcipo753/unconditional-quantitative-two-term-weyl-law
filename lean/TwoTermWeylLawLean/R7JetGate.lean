module
public import TwoTermWeylLawLean.R7ReturnField

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

variable [IsDomain A]

/-- Each alternative can be tested on one path. In the affine test
the observations may mix different vertices and directions. -/
def Compressed : Prop :=
  let j := algebraMap A (FractionRing A)
  p.Degenerate j ∨
    (∃ i ∈ Icc 1 q, ∃ m < d-1, ∃ f : Fin m → A, ∃ s t : ℕ,
      (let k := if i=q then 1 else i+1
       (s=i ∧ t=k) ∨ (s=k ∧ t=i)) ∧
      (∀ r, IsAlgebraic (p.endpoint j s) (f r)) ∧
      IsAlgebraic ↥(p.endpoint j t ⊔ Subring.closure (range f)) (p.l i)) ∨
    (∃ m < d-1, ∃ f : Fin m → A, p.linearData j f ∧ p.shiftData j f) ∨
    (Odd q ∧ p.linearData j (fun _ : Fin 0 => 0))

theorem not_compressed [CharZero A] (hd : 2 ≤ d) (hq : 1 ≤ q) : ¬p.Compressed := by
  rintro (hg|⟨i,hi,m,hm,f,s,t,he,hf,ha⟩|⟨m,hm,f,h⟩|⟨ho,h⟩)
  · exact p.rigid hd _ (IsFractionRing.injective A (FractionRing A)) hg
  · exact p.sparse_transcendence (F:=FractionRing A) (by omega) hi f hm he hf ha
  · exact p.affine_transcendence (F:=FractionRing A) hq f hm h
  exact p.odd_transcendence (F:=FractionRing A) (by omega) ho h

end Path

def compression (d q : ℕ) : Prop :=
  ∀ {A K : Type} [CommRing A] [Algebra ℚ A] [IsDomain A] [_root_.Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K} (p : Path d q D e),
    p.Compressed

theorem failure_of_compression (hd : 2 ≤ d) (hq : 1 ≤ q) (hc : compression d q) :
    (failures d q).Nonempty := by
  apply failure_of_obstructed hq
  intro R L _ _ _ _ _ _ D e
  have hz : CharZero R := by
    constructor
    intro m n he
    have ht := congrArg e he
    rw [map_natCast,map_natCast] at ht
    exact_mod_cast ht
  exact ⟨fun p => p.not_compressed hd hq (hc p)⟩

end Weyl.Jet.Infinite
