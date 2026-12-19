module
public import TwoTermWeylLawLean.R8Encoded

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

theorem stationary_full (hf : d ≤ finrank F (p.stationarySpace j)) :
    p.turnMap j = 1 := by
  have ht : p.stationarySpace j = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by simpa [Coord] using hf))
  have he (v) := (p.stationary_iff j v).mp (by rw [ht]; trivial)
  ext i k
  have hh := congrFun (he (Pi.single k 1)) i
  simpa only [mulVec_single_one,Matrix.one_apply,Pi.single_apply,Matrix.col_apply,eq_comm] using hh

theorem stationary_even (hj : Function.Injective j)
    (hf : d ≤ finrank F (p.stationarySpace j)) : Even q := by
  have hs : (p.spin q).map j = j (p.weight q) • (1 : Matrix (Fin d) (Fin d) F) :=
    (inv_smul_eq_iff₀ (p.scale_ne j hj)).mp (p.stationary_full j hf)
  have hv : p.spin q = p.weight q • (1 : Matrix (Fin d) (Fin d) A) := by
    ext i k
    apply hj
    have ht := congrArg (fun M : Matrix (Fin d) (Fin d) F => M i k) hs
    simpa [Matrix.one_apply,apply_ite j] using ht
  by_contra h
  have ho := Nat.not_even_iff_odd.mp h
  have hh := p.spin_det (le_refl q)
  rw [hv,det_smul,Fintype.card_fin,det_one,mul_one,map_pow,ho.neg_one_pow,neg_one_mul] at hh
  exact (pow_pos (p.weight_pos (le_refl q)) d).ne' (by linarith)

variable [IsDomain A] [Algebra A F] [IsFractionRing A F] [CharZero F]

/-- Every moved dimension of the linear holonomy costs an extra scalar
observation beyond the d−1 required to specify a direction. -/
theorem encoding_rank (hr : Anisotropic F) (hd : 1 ≤ d) (hq : 1 ≤ q) (f : Fin m → A)
    (hb : p.returnAlgebraic (algebraMap A F) (captured (D:=D) (algebraMap A F) f)) :
    2*(d-1)+1 ≤ m + finrank F (p.stationarySpace (algebraMap A F)) := by
  let L := measurement (D:=D) (algebraMap A F) f
  have hh := p.silent_rank _ (IsFractionRing.injective A F) hr hd hq _ hb L.ker
    (captured_silent (F:=F) f)
  have he := L.finrank_range_add_finrank_ker
  have hu := L.range.finrank_le
  simp only [Coord,finrank_pi,Fintype.card_fin] at he hu hh ⊢
  omega

end Path
end Weyl.Jet.Infinite
