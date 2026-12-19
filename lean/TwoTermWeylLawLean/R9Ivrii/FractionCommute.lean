module
public import TwoTermWeylLawLean.R9Ivrii.FirstIntegralDescent
public import TwoTermWeylLawLean.R9Ivrii.LieVariation
import Mathlib.Tactic.Ring

/-! ## Coordinate derivations commute, also on the phase fraction field -/

public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {L : Type} [Field L] {W : Vars n → Weights n}
    {D : Vars n → Derivation ℤ L L} {c : Vars n → R n}

theorem commutator_product (A B : Derivation ℤ L L) (z g : L) :
    A (B (z*g)) - B (A (z*g)) =
      z * (A (B g) - B (A g)) + g * (A (B z) - B (A z)) := by
  simp only [Derivation.leibniz,smul_eq_mul,map_add]
  ring

variable [Algebra (R n) L] [IsFractionRing (R n) L]

theorem fraction_commute (A B : Derivation ℤ L L)
    (h : ∀ f : R n, A (B (algebraMap (R n) L f)) = B (A (algebraMap (R n) L f)))
    (z : L) : A (B z) = B (A z) := by
  let ι := algebraMap (R n) L
  obtain ⟨f,g,hg,he⟩ := IsFractionRing.div_surjective (R n) z
  have hn : ι g ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hg
  have hf := commutator_product A B z (ι g)
  rw [(eq_div_iff hn).mp he.symm,h f,h g,sub_self,sub_self,mul_zero,zero_add] at hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left hn)

theorem frame_commute (hw : TotalFrame W)
    (hd : ∀ i f, D i (algebraMap (R n) L f) = algebraMap (R n) L (vary (W i) f))
    (hc : ∀ i j, D i (algebraMap (R n) L (c j)) = (Pi.single i 1 : Vars n → L) j) :
    CommuteFamily D D := by
  let ι := algebraMap (R n) L
  intro i j
  apply fraction_commute (n := n)
  obtain ⟨b,hb⟩ := hw (commWeights (W i) (W j))
  have he (f : R n) : D i (D j (ι f)) = D j (D i (ι f)) + ∑ k, ι (b k) * D k (ι f) := by
    simp only [ι,hd,vary_comm (W i) (W j),hb,map_add,map_sum,map_mul]
  have h0 (k) : ι (b k) = 0 := by
    have h := he (c k)
    simp only [ι,hc,Pi.single_apply,apply_ite (D i),apply_ite (D j),map_zero,
      Derivation.map_one_eq_zero,ite_self,zero_add] at h
    simpa [ι,Pi.single_apply] using h.symm
  intro f
  simpa only [h0,zero_mul,Finset.sum_const_zero,add_zero] using he f

end Ivrii.Formal
