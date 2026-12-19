module
public import TwoTermWeylLawLean.R8Angular

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem translated_projection (v : Coord d F)
    (hv : ∀ i ∈ Icc 1 q, (j ∘ p.jump i) ⬝ᵥ v = 0) (i : ℕ) (hi : i ≤ q) :
    (j ∘ p.u i) ⬝ᵥ v = (j ∘ p.u 0) ⬝ᵥ v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := hv (i+1) ⟨Nat.succ_pos _,hi⟩
    rw [show j ∘ p.jump (i+1) = j ∘ p.u i - j ∘ p.u (i+1) by ext; simp [jump],
      sub_dotProduct,sub_eq_zero] at he
    exact he.symm.trans (ih (by omega))

theorem no_drift (hj : Function.Injective j) (hq : 1 ≤ q) (v : Coord d F)
    (hv : ∀ i ∈ Icc 1 q, (j ∘ p.jump i) ⬝ᵥ v = 0) :
    (j ∘ p.u 0) ⬝ᵥ v = 0 := by
  let f := fun i => (j ∘ p.P (if i=q then 1 else i+1)) ⬝ᵥ v
  have he (i : ℕ) (hi : i ∈ Finset.range q) :
      j (p.l (i+1)) * ((j ∘ p.u 0) ⬝ᵥ v) = f (i+1) - f i := by
    have hh := Finset.mem_range.mp hi
    have hp : j ∘ p.P (if i+1=q then 1 else i+1+1) - j ∘ p.P (i+1) =
        j (p.l (i+1)) • (j ∘ p.u (i+1)) := by
      ext b
      simp only [Pi.sub_apply,Function.comp_apply,← map_sub,
        p.edge _ ⟨Nat.succ_pos _,hh⟩,map_mul,Pi.smul_apply,smul_eq_mul]
    unfold f
    rw [ite_eq_right hh.ne,← sub_dotProduct,hp,smul_dotProduct,
      p.translated_projection j v hv _ hh,smul_eq_mul]
  have hn : j p.action ≠ 0 := by
    intro hs
    have hz := hj (hs.trans (map_zero j).symm)
    exact (p.action_pos hq).ne' (by rw [hz,map_zero])
  apply mul_left_cancel₀ hn
  rw [action,map_sum,Finset.sum_mul,Finset.sum_congr rfl he,Finset.sum_range_sub,mul_zero]
  simp [f,show 0 ≠ q by omega]

end Path
end Weyl.Jet.Infinite
