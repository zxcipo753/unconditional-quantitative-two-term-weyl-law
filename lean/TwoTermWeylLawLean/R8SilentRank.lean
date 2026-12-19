module
public import TwoTermWeylLawLean.R8FixedSpace

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem silent_rank [CharZero F] (hj : Function.Injective j) (hr : Anisotropic F)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (B : Subring F) (hb : p.returnAlgebraic j B)
    (X : Submodule F (Coord (2*(d-1)) F)) (hx : ∀ x ∈ X, silent (D:=D) j B x) :
    finrank F X + 1 ≤ finrank F (p.stationarySpace j) := by
  have he (x : X) := p.silent_fixed j hj hr hq B hb x.val (hx _ x.property)
  have hu := (p.stationary_iff j _).mpr (p.glide_eq j hj).1
  let L : (X × F) →ₗ[F] Coord d F :=
    { toFun := fun x => p.posMap j 1 x.1.val + x.2 • (j ∘ p.u 0)
      map_add' := by intro a b; simp [add_smul,add_add_add_comm]
      map_smul' := by intro c a; simp [smul_add,smul_smul] }
  have hl : ∀ x, L x ∈ p.stationarySpace j := fun x =>
    Submodule.add_mem _ (he x.1).2 (Submodule.smul_mem _ _ hu)
  have hi : 1 ∈ Icc 1 q := ⟨le_rfl,hq⟩
  have ht := (p.turns j hi (by
    intro hz
    have hv := hj (hz.trans (map_zero j).symm)
    exact (p.turn 1 hi).ne' ((congrArg e hv).trans (map_zero e)))).1
  have hin : Function.Injective (L.codRestrict _ hl) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨x,c⟩ hz
    have h : p.posMap j 1 x.val + c • (j ∘ p.u 0) = 0 := congrArg Subtype.val hz
    have hv := congrArg (fun v => (j ∘ p.jump 1) ⬝ᵥ v) h
    simp only [dotProduct_add,p.normal_map j hi,dotProduct_smul,smul_eq_mul,
      zero_add,dotProduct_zero] at hv
    have hc := (mul_eq_zero.mp hv).resolve_right ht
    rw [hc,zero_smul,add_zero] at h
    exact Prod.ext (Subtype.ext (p.incoming_rank j hj hd hq _ h (he x).1)) hc
  simpa only [finrank_prod,finrank_self] using LinearMap.finrank_le_finrank_of_injective hin

end Path
end Weyl.Jet.Infinite
