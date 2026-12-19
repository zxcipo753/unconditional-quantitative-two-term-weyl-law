module
public import TwoTermWeylLawLean.R7Face

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate

namespace Weyl.HalfSpace

variable {d p : ℕ}

/-- At a tangent covector take the last direction normal. An alternating
basis vector changes sign under the pullback exactly when it uses that
direction. The relative condition reverses the overall sign. -/
def trace (w : Wall) (n p : ℕ) :=
  let s := Finset.univ.image (some : Fin n → Option (Fin n))
  ∑ I ∈ (insert none s).powersetCard p, if none ∈ I then -w.sign else w.sign

theorem trace_eq (w : Wall) (n p : ℕ) : trace w n p = w.sign * diffChoose n p := by
  let s := Finset.univ.image (some : Fin n → Option (Fin n))
  have hs : none ∉ s := by simp [s]
  have hc : s.card = n := by
    unfold s
    rw [Finset.card_image_of_injective _ (by
      intro i j hij
      exact Option.some.inj hij),Finset.card_univ,Fintype.card_fin]
  have hmem (k) (I) (hi : I ∈ s.powersetCard k) : none ∉ I :=
    fun h => hs ((Finset.mem_powersetCard.mp hi).1 h)
  cases p with
  | zero => simp [trace,diffChoose]
  | succ p =>
    change (∑ I ∈ (insert none s).powersetCard (p+1),
      if none ∈ I then -w.sign else w.sign) = _
    have hj : Set.InjOn (insert (none : Option (Fin n))) (↑(s.powersetCard p) : Set (Finset (Option (Fin n)))) := by
      intro I hi J hj he
      have hh := congrArg (fun z : Finset (Option (Fin n)) => z.erase none) he
      simpa only [Finset.erase_insert (hmem p I hi),Finset.erase_insert (hmem p J hj)] using hh
    have hd : Disjoint (s.powersetCard (p+1)) ((s.powersetCard p).image (insert none)) := by
      refine Finset.disjoint_left.mpr ?_
      intro I hi hh
      obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp hh
      exact hmem _ _ hi (Finset.mem_insert_self _ _)
    rw [Finset.powersetCard_succ_insert hs,Finset.sum_union hd,Finset.sum_image hj,
      Finset.sum_congr (s₂:=s.powersetCard (p+1)) rfl
        (fun I hi => ite_eq_right (hmem (p+1) I hi))]
    simp only [Finset.mem_insert_self,ite_true,Finset.sum_const,Finset.card_powersetCard,hc,
      nsmul_eq_mul,diffChoose,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    ring

end Weyl.HalfSpace
