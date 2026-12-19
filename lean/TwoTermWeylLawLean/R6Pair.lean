module
public import TwoTermWeylLawLean.R6Nondegenerate

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)


def rate (j : A →+* F) (x : Coord (2*(d-1)) F) (z : A) :=
  (fun a => j (D a z)) ⬝ᵥ x

theorem motion (j : A →+* F) (x : Coord (2*(d-1)) F)
    {i : ℕ} (hi : i ∈ Icc 1 q) :
    p.posMap j (if i=q then 1 else i+1) x - p.posMap j i x =
      j (p.l i) • p.velMap j i x + rate (D:=D) j x (p.l i) • (j ∘ p.u i) := by
  funext b
  simp only [posMap,velMap,liftMatrix,mulVecLin_apply,mulVec,dotProduct,Matrix.map_apply,
    jac,Matrix.of_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    rate,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← sub_mul,← map_sub,← map_sub,p.edge _ hi,Derivation.leibniz,smul_eq_mul,
    smul_eq_mul,map_add,map_mul,map_mul]
  ring

theorem rate_eq (j : A →+* F) (x : Coord (2*(d-1)) F) {i : ℕ} (hi : i ∈ Icc 1 q) :
    rate (D:=D) j x (p.l i) =
      (j ∘ p.form (if i=q then 1 else i+1)) ⬝ᵥ x - (j ∘ p.form i) ⬝ᵥ x := by
  rw [rate,← sub_dotProduct]
  congr 1
  ext a
  rw [← p.one_step hi a,map_sub]
  rfl

theorem pair_rank (hd : 1 ≤ d) (j : A →+* F) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) (x)
    (ha : p.posMap j i x = 0) (hb : p.posMap j (if i=q then 1 else i+1) x = 0) :
    x = 0 := by
  have zero (k) (hk : p.posMap j k x = 0) : (j ∘ p.form k) ⬝ᵥ x = 0 := by
    rw [form,← p.momentum_eval,hk,dotProduct_zero]
  have hl : j (p.l i) ≠ 0 := by
    intro he
    have h := hj (he.trans (map_zero j).symm)
    exact (p.length_pos i hi).ne' (by rw [h,map_zero])
  have hv := p.motion j x hi
  rw [p.rate_eq j x hi,zero _ ha,zero _ hb,ha,hb,sub_zero,sub_zero,zero_smul,add_zero] at hv
  exact p.phase_rank hd j hj hi x ha ((smul_eq_zero.mp hv.symm).resolve_left hl)

theorem split_positions (hd : 1 ≤ d) (j : A →+* F) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) :
    let k := if i=q then 1 else i+1
    ∀ x y, ∃ z, p.posMap j i z = p.posMap j i x ∧ p.posMap j k z = p.posMap j k y := by
  intro k x y
  have hk : k ∈ Icc 1 q := cyclic_mem hi
  have ht (a) (ha : a ∈ Icc 1 q) := (p.turns j ha (by
    intro he
    have h := hj (he.trans (map_zero j).symm)
    exact (p.turn a ha).ne' ((congrArg e h).trans (map_zero e)))).2
  exact chart hd _ _ _ _ _ _ (ht i hi) (ht k hk) (p.normal_map j hi) (p.normal_map j hk)
    (p.pair_rank hd j hj hi) _ _ (p.normal_map j hi x) (p.normal_map j hk y)

end Path
end Weyl.Jet.Infinite
