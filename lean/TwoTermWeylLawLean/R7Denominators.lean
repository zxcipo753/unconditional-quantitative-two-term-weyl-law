module
public import TwoTermWeylLawLean.R7Pfaff

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

def covector (j : A →+* F) (v : Coord n A) : Coord n F →ₗ[F] F where
  toFun x := (j ∘ v) ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem cleared [IsDomain A] [Algebra A F] [IsFractionRing A F]
    (v : Coord n A) (w : Fin m → Coord n A)
    (he : ∀ x, (∀ r, covector (algebraMap A F) (w r) x = 0) →
      covector (algebraMap A F) v x = 0) :
    ∃ h : A, h ≠ 0 ∧ ∃ u : Fin m → A, ∀ a, h * v a = ∑ r, u r * w r a := by
  let j := algebraMap A F
  have hk : ⨅ r, LinearMap.ker (covector j (w r)) ≤ LinearMap.ker (covector j v) :=
    fun x hx => he x ((Submodule.mem_iInf _).mp hx)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (mem_span_of_iInf_ker_le_ker hk)
  obtain ⟨⟨b,hb⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A) c
  choose u hu using h
  refine ⟨b,nonZeroDivisors.ne_zero hb,u,fun a => ?_⟩
  have ha := DFunLike.congr_fun hc (Pi.single a 1)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,covector,
    LinearMap.coe_mk,AddHom.coe_mk,dotProduct_single_one,Function.comp_apply] at ha
  apply IsFractionRing.injective A F
  change j _ = j _
  rw [map_mul,← ha,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul,← mul_assoc]
  exact congrArg (· * j (w r a)) ((Algebra.smul_def b (c r)).symm.trans (hu r).symm)

end Weyl.Jet.Infinite
