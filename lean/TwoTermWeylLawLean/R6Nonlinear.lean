module
public import TwoTermWeylLawLean.R6RankTwo

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)



theorem no_factor (hd : 3 ≤ d) (j : A →+* F) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) {f u h : A} (hh : h ≠ 0)
    (he : ∀ a, u * D a f = -(h * p.form i a)) : False := by
  have nz (z : A) (hz : z ≠ 0) : j z ≠ 0 :=
    fun ha => hz (hj (ha.trans (map_zero j).symm))
  have hu : u ≠ 0 := by
    intro hz
    apply p.nowhere_zero (by omega) hi
    funext a
    have ha := he a
    rw [hz,zero_mul,eq_neg_iff_add_eq_zero,zero_add] at ha
    exact hj (((mul_eq_zero.mp (by rw [← map_mul,ha,map_zero] :
      j h * j (p.form i a) = 0)).resolve_left (nz _ hh)).trans (map_zero j).symm)
  let v := fun a => h * D a u - u * D a h
  have rel (a b) : (u*h) * (curl D (p.form i)) a b =
      v a * p.form i b - p.form i a * v b := by
    have ha := congrArg (D a) (he b)
    have hb := congrArg (D b) (he a)
    simp only [map_neg,Derivation.leibniz,smul_eq_mul] at ha hb
    rw [p.commute a b] at ha
    simp only [v,curl,Matrix.of_apply]
    linear_combination u * ha - u * hb - D a u * he b + D b u * he a
  have hm := p.nonsingular (by omega) j hj hi
  rw [RingHom.map_det] at hm
  have hn := rank_two _ (j (u*h)) (by rw [map_mul]; exact mul_ne_zero (nz _ hu) (nz _ hh))
    (j ∘ v) (j ∘ p.form i) (fun a b => by
      simpa only [Function.comp_apply,map_mul,map_sub] using! congrArg j (rel a b)) hm
  omega

/-- No differential relation involving one scalar function per contact
can solve for the length differential in dimension at least three. -/
theorem no_relation (hd : 3 ≤ d) (j : A →+* F) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) {f g u v h : A}
    (hf : f ∈ p.endpoint j i) (hg : g ∈ p.endpoint j (if i=q then 1 else i+1))
    (he : ∀ a, u * D a f + v * D a g = h * D a (p.l i)) : h = 0 := by
  by_contra hn
  exact p.no_factor hd j hj hi hn (p.force_form j hj (by omega) hi hf hg he)

end Path
end Weyl.Jet.Infinite
