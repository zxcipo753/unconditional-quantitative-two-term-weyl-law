module
public import TwoTermWeylLawLean.R7TransverseField

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]

/-- A Householder reflection with its denominator cleared. -/
def mirror (v : Coord d A) : Matrix (Fin d) (Fin d) A :=
  (v ⬝ᵥ v) • (1 : Matrix (Fin d) (Fin d) A) - 2 • vecMulVec v v

theorem mirror_apply (v w : Coord d A) :
    mirror v *ᵥ w = (v ⬝ᵥ v) • w - (2 * (v ⬝ᵥ w)) • v := by
  rw [mirror,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  simp [two_smul,two_mul,add_smul]

theorem mirror_turn {v w : Coord d A} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) :
    mirror (v-w) *ᵥ v = ((v-w) ⬝ᵥ (v-w)) • w := by
  have he : 2*((v-w) ⬝ᵥ v) = (v-w) ⬝ᵥ (v-w) := by
    rw [sub_dotProduct,sub_dotProduct,dotProduct_sub,dotProduct_sub,hv,hw,dotProduct_comm w v]
    ring
  rw [mirror_apply,he,smul_sub,sub_sub_cancel]

theorem mirror_det (v : Coord d A) (j : A →+* F) (hn : j (v ⬝ᵥ v) ≠ 0) :
    j (mirror v).det = -(j (v ⬝ᵥ v))^d := by
  let s := j (v ⬝ᵥ v)
  let u := j ∘ v
  have hs : s ≠ 0 := hn
  have hu : u ⬝ᵥ u = s := map_dot j v v
  have he : (mirror v).map j = s • ((1 : Matrix (Fin d) (Fin d) F) +
      replicateCol Unit ((-2/s) • u) * replicateRow Unit u) := by
    ext i k
    simp only [mirror,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      vecMulVec_apply,Matrix.add_apply,Matrix.mul_apply,Fintype.sum_unique,replicateCol_apply,replicateRow_apply,smul_eq_mul,
      Pi.smul_apply,two_smul,map_sub,map_add,map_mul,apply_ite j,map_one,map_zero]
    change s * _ - (u i * u k + u i * u k) = _
    field_simp
    ring
  rw [RingHom.map_det]
  change ((mirror v).map j).det = _
  rw [he,det_smul,Fintype.card_fin,det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul,hu,smul_eq_mul,div_mul_cancel₀ _ hs]
  change s^d * _ = -(s^d)
  ring

end Weyl.Jet.Infinite
