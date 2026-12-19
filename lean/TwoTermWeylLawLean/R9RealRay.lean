module
public import TwoTermWeylLawLean.R9Restrict
public import TwoTermWeylLawLean.R9Ivrii.FullItinerary

@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p u N : Ivrii.Formal.V n}

theorem full_chart (hu : u ⬝ᵥ u = 1) (ht : constantCoeff (u ⬝ᵥ N) ≠ 0)
    (hz : ∀ i, N ⬝ᵥ (fun b => pderiv i (p b)) = 0)
    (hr : constantCoeff (gram (jac p u)) ≠ 0) : Full p u := by
  obtain ⟨e,he⟩ := choose_formal_axes hu
  let a := fun i : Fin n => u (e (some i)) * (u (e none))⁻¹
  let b := fun i : Fin n => p (e (some i)) - a i * p (e none)
  let c : Vars n → R n := Sum.elim a b
  have hc (i : Fin n) : u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none) := by
    refine ⟨?_,(sub_add_cancel _ _).symm⟩
    change _ = u (e (some i)) * (u (e none))⁻¹ * u (e none)
    rw [mul_assoc,MvPowerSeries.inv_mul_cancel _ he,mul_one]
  refine ⟨e,c,he,hc,(centralMatrix_nonsingular (c := c)).mpr ?_⟩
  intro w hw
  have ht' : centerVec N ⬝ᵥ centerVec u ≠ 0 := by rwa [dotProduct_comm,← center_dot]
  have hp : N ⬝ᵥ variation w p = 0 := by
    simp only [dotProduct,variation,vary_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [mul_left_comm (N _) (w i) _,← Finset.mul_sum]
    exact (congrArg (w i * ·) (hz i)).trans (mul_zero _)
  have h1 : centerVec N ⬝ᵥ centerVec (variation w p) = 0 := by
    rw [← center_dot,hp,map_zero]
  have h2 : centerVec u ⬝ᵥ centerVec u ≠ 0 := by
    rw [← center_dot,hu,map_one]; exact one_ne_zero
  have h3 : centerVec u ⬝ᵥ centerVec (variation w u) = 0 := by
    rw [← center_dot,variation_unit hu,map_zero]
  have hp' : centerVec (variation w p) = 0 := by
    apply center_zero_of_parallel (e := e) he ht' h1
    intro i
    simp only [centerVec,variation,(hc i).1,(hc i).2,Derivation.leibniz,smul_eq_mul,map_add,
      map_mul,hw,mul_zero,add_zero,zero_add]
    ring
  have hu' : centerVec (variation w u) = 0 := by
    apply center_zero_of_parallel (e := e) he h2 h3
    intro i
    simp only [centerVec,variation,(hc i).1,Derivation.leibniz,smul_eq_mul,map_mul,map_add,
      hw,mul_zero,add_zero]
    ring
  apply (marked_iff p u).mp hr
  · intro i
    simpa only [centerVec,variation,vary_apply,map_sum,map_mul,Pi.zero_apply] using congrFun hp' i
  intro i
  simpa only [centerVec,variation,vary_apply,map_sum,map_mul,Pi.zero_apply] using congrFun hu' i

theorem start_full (P : Cycle ℝ n q) (hq : 0 < q) : Full (P.p 0) (P.u 0) := by
  have hf := full_chart (P.unit 0 (Nat.zero_le _)) (P.turn 0 hq) (P.tangent 0 hq) P.rank
  have hh := hf.shift (-P.t 0)
  rw [P.line 0 hq,neg_smul,add_neg_cancel_right] at hh
  exact hh

end Weyl.Jet.Bridge
