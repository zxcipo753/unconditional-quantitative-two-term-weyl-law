module
public import TwoTermWeylLawLean.R7Wedges

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

/-- Even a variable integrating factor does not reduce the number of
exact differentials needed to generate the momentum. -/
theorem pfaff_bound [IsDomain A] (hd : 1 ≤ d) (j : A →+* F) (hj : Function.Injective j)
    {i : ℕ} (hi : i ∈ Icc 1 q) {h : A} (hh : h ≠ 0)
    (f u : Fin m → A)
    (he : ∀ a, h * p.form i a = ∑ r, u r * D a (f r)) : d-1 ≤ m := by
  let v := fun r a => h * D a (u r) - u r * D a h
  have rel (a b) : (h*h) * (curl D (p.form i)) a b =
      ∑ r, (v r a * D b (f r) - D a (f r) * v r b) := by
    have ha := congrArg (D a) (he b)
    have hb := congrArg (D b) (he a)
    simp only [map_sum,Derivation.leibniz,smul_eq_mul] at ha hb
    simp only [curl,Matrix.of_apply]
    calc
      _ = h * ((∑ r, (u r * D a (D b (f r)) + D b (f r) * D a (u r))) -
          ∑ r, (u r * D b (D a (f r)) + D a (f r) * D b (u r))) -
          D a h * (∑ r, u r * D b (f r)) + D b h * (∑ r, u r * D a (f r)) := by
        rw [← ha,← hb,← he,← he]
        ring
      _ = _ := by
        simp only [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [p.commute a b]
        unfold v
        ring
  have hm := p.nonsingular hd j hj hi
  rw [RingHom.map_det] at hm
  have hn := wedge_bound _ (j (h*h))
    (fun hz => mul_self_ne_zero.mpr hh (hj (hz.trans (map_zero j).symm)))
    (fun r a => j (v r a)) (fun r a => j (D a (f r))) (fun a b => by
      simpa only [map_sum,map_mul,map_sub] using! congrArg j (rel a b)) hm
  omega

end Path
end Weyl.Jet.Infinite
