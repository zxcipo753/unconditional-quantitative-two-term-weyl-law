module
public import TwoTermWeylLawLean.R8Reconstruction

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def silent (B : Subring F) (x : Coord (2*(d-1)) F) : Prop :=
  ∃ r : F → F, (∀ a, r (j a) = rate (D:=D) j x a) ∧
    (∀ a b, r (a+b) = r a + r b) ∧ (∀ a b, r (a*b) = a * r b + b * r a) ∧
    ∀ a ∈ B, r a = 0

def returnAlgebraic (B : Subring F) : Prop :=
  (∀ i k, IsAlgebraic B (p.turnMap j i k)) ∧ ∀ i, IsAlgebraic B (p.shiftVec j i)

variable [CharZero F]

theorem silent_return (hi : Function.Injective j) (hq : 1 ≤ q) (B : Subring F) (hb : p.returnAlgebraic j B)
    (x) (hx : silent (D:=D) j B x) :
    p.turnMap j *ᵥ p.velMap j 0 x = p.velMap j 0 x ∧
    p.turnMap j *ᵥ p.posMap j 1 x = p.posMap j 1 x - j p.action • p.velMap j 0 x := by
  obtain ⟨r,hr,ha,hm,hz⟩ := hx
  have h0 : r 0 = 0 := hz 0 B.zero_mem
  let g : F →+ F := ⟨⟨r,h0⟩,ha⟩
  have hf (a : F) (h : IsAlgebraic B a) : r a = 0 := by
    by_contra hn
    exact transcendence (RingHom.id F) Function.injective_id r ha hm B hz hn h
  have hM (v : Coord d F) (i) :
      r ((p.turnMap j *ᵥ v) i) = (p.turnMap j *ᵥ (r ∘ v)) i := by
    change g (∑ k, p.turnMap j i k * v k) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change r (_ * _) = _
    rw [hm,hf _ (hb.1 i k),mul_zero,add_zero]
    rfl
  have hs (a b : F) : r (a-b) = r a - r b := map_sub g a b
  obtain ⟨hu,hp⟩ := p.glide_eq j hi
  constructor
  · funext i
    have h := congrArg r (congrFun hu i)
    rw [hM] at h
    simpa only [Function.comp_def,hr,(p.phase_rates j x _ _).1] using h
  funext i
  have h := congrArg r (congrFun hp i)
  rw [Pi.add_apply,ha,hf _ (hb.2 i),add_zero,hM,Pi.sub_apply,hs,Pi.smul_apply,
    smul_eq_mul,hm] at h
  have hh : rate (D:=D) j x p.action = 0 := by
    simp [rate,dotProduct,p.action_constant hq]
  simp only [Function.comp_def,hr,hh,mul_zero,add_zero,(p.phase_rates j x _ _).1,
    (p.phase_rates j x _ _).2] at h
  exact h

end Path
end Weyl.Jet.Infinite
