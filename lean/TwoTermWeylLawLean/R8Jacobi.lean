module
public import TwoTermWeylLawLean.R8CenterChart

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def kinetic (x : Coord (2*(d-1)) K) (i : ℕ) :=
  e (p.l i) * (p.velMap e i x ⬝ᵥ p.velMap e i x)

theorem balance (hq : 1 ≤ q) (x : Coord (2*(d-1)) K) :
    ∑ a ∈ Finset.range q, p.kinetic x (a+1) =
      - ∑ a ∈ Finset.range q, p.bend e (a+1) x x := by
  let g (a : ℕ) := p.velMap e a x ⬝ᵥ p.posMap e (if a=q then 1 else a+1) x
  have he (a : ℕ) (ha : a ∈ Finset.range q) :
      p.kinetic x (a+1) + p.bend e (a+1) x x = g (a+1) - g a := by
    have ht := Finset.mem_range.mp ha
    have hi : a+1 ∈ Icc 1 q := ⟨Nat.succ_pos a,ht⟩
    have hh := congrArg (fun v => v ⬝ᵥ p.velMap e (a+1) x) (p.motion e x hi)
    simp only [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,p.unit_map e ht,
      mul_zero,add_zero] at hh
    rw [dotProduct_comm _ (p.velMap e (a+1) x),dotProduct_comm (p.posMap e (a+1) x)] at hh
    simp only [kinetic,bend,g,sub_dotProduct,Nat.add_sub_cancel,ite_eq_right ht.ne]
    linear_combination -hh
  rw [eq_neg_iff_add_eq_zero,← Finset.sum_add_distrib,Finset.sum_congr rfl he,
    Finset.sum_range_sub]
  simp [g,velMap,p.close,show 0 ≠ q by omega]

theorem kin_nonneg (x : Coord (2*(d-1)) K) {i : ℕ} (hi : i ∈ Icc 1 q) :
    0 ≤ p.kinetic x i :=
  mul_nonneg (p.length_pos i hi).le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem kin_strict (hd : 1 ≤ d) {i : ℕ} (hi : i ∈ Icc 1 q)
    {x : Coord (2*(d-1)) K} (hx : x ≠ 0) (hz : p.posMap e i x = 0) :
    0 < p.kinetic x i := by
  have hn : p.velMap e i x ≠ 0 := fun he => hx (p.center_rank hd hi x hz he)
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
  exact mul_pos (p.length_pos i hi) (Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨b,Finset.mem_univ _,mul_self_pos.mpr hb⟩)

end Path
end Weyl.Jet.Infinite
