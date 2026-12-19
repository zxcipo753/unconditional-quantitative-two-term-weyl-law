module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.FieldCycle
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.TangentGraph

/-! # Full incoming rays turn tangent equations into graph contacts -/
@[expose] public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.AppendixA.Diff
open Formal
open Transfer
variable {n q : ℕ}

variable {p N u : V n}

def Touch (p N : V n) : Prop :=
  ∃ a : Axes n, N (a none) = 1 ∧
    Tangent (fun i => p (a (some i))) (fun i => -N (a (some i))) (p (a none))

theorem Tangent.vary_eq {x l : Fin n → R n} {y : R n}
    (h : Tangent x l y) (w : Weights n) : vary w y = ∑ i, l i * vary w (x i) := by
  simp only [vary_apply,h _,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm]

theorem Touch.contact (h : Touch p N) (hf : Full p u) : Contact p N := by
  obtain ⟨e,c,_,hc,hd⟩ := hf
  obtain ⟨a,h1,ht⟩ := h
  let b := fun i => constantCoeff (p (a (some i)))
  let x := fun i => p (a (some i)) - C (b i)
  let r := fun i => c (.inl i) - C (constantCoeff (c (.inl i)))
  have hz (i) : constantCoeff (Sum.elim x r i) = 0 := by cases i <;> simp [x,r,b]
  have hj : (centralMatrix (Sum.elim x r)).det ≠ 0 := by
    apply centralMatrix_nonsingular.mpr
    intro w hw
    have hp (i) : constantCoeff (vary w (p (a (some i)))) = 0 := by
      simpa only [Sum.elim_inl,x,map_sub,vary_const,sub_zero] using hw (.inl i)
    have hu (i) : constantCoeff (vary w (c (.inl i))) = 0 := by
      simpa only [Sum.elim_inr,r,map_sub,vary_const,sub_zero] using hw (.inr i)
    have hv (j) : constantCoeff (vary w (p j)) = 0 := by
      obtain ⟨i,rfl⟩ := a.surjective j
      cases i with
      | some i => exact hp i
      | none => simp only [ht.vary_eq w,map_sum,map_mul,hp,mul_zero,Finset.sum_const_zero]
    apply (centralMatrix_nonsingular (c := c)).mp hd w
    rintro (i|i)
    · exact hu i
    have he := hv (e (some i))
    rw [(hc i).2] at he
    simpa only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,hv,hu,mul_zero,add_zero] using he
  have ht' : Tangent x (fun i => -N (a (some i))) (p (a none)) := by
    intro i
    simpa only [x,map_sub,pderiv_C,sub_zero] using ht i
  obtain ⟨H,hh,hl⟩ := ht'.graph r hz hj
  exact ⟨a,b,H,fun i => hz (.inl i),hh,h1,fun i => neg_eq_iff_eq_neg.mp (hl i)⟩

end Ivrii.AppendixA.Diff
