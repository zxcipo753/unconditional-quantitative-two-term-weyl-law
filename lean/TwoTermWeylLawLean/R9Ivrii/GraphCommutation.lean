module
public import TwoTermWeylLawLean.R9Ivrii.ConsecutiveFields

/-! ## Total derivatives commute on the individual field -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p : V n} {G : Graph n} {L : Type} [Field L] {ι : R n →+* L}
    {K : Subfield L} {D : Fin n → Derivation ℤ L L}

theorem Graph.jet_swap (G : Graph n) (p : V n) (i j : Fin n) (is : List (Fin n)) :
    G.jet p (i::j::is) = G.jet p (j::i::is) := by
  unfold jet
  simp only [List.foldr_cons]
  apply congrArg (subst (G.arg p))
  by_cases h : i = j
  · rw [h]
  ext d
  simp only [coeff_pderiv,_root_.add_apply,Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne (Ne.symm h),add_zero]
  rw [add_right_comm d,mul_right_comm]

def commDerivation (A B : Derivation ℤ L L) : Derivation ℤ L L :=
  Derivation.mk' (A.toLinearMap.comp B.toLinearMap - B.toLinearMap.comp A.toLinearMap)
    (fun x y => commutator_product A B x y)

theorem Graph.Derivatives.commute (h : G.Derivatives ι K p D) (hg : G.Incident p)
    (i j : Fin n) {x : L} (hx : x ∈ G.markField ι K p) :
    D i (D j x) = D j (D i x) := by
  let d := fun _ : Unit => commDerivation (D i) (D j)
  have hj (is) : D i (D j (ι (G.jet p is))) = D j (D i (ι (G.jet p is))) := by
    rw [h.jets,h.jets,h.jets,h.jets,Graph.jet_swap]
  have hl : (G.markField ι K p).toSubfield ≤ stationary d := by
    apply generated_le
    · intro z hz _
      change D i (D j z) - D j (D i z) = 0
      rw [h.constants hz i,h.constants hz j,map_zero,map_zero,sub_zero]
    rintro _ (⟨k,rfl⟩|⟨is,rfl⟩) _
    · obtain ⟨k,rfl⟩ := G.axes.surjective k
      change D i (D j (ι (p (G.axes k)))) - D j (D i (ι (p (G.axes k)))) = 0
      apply sub_eq_zero.mpr
      cases k with
      | none => rw [Graph.height_eq hg,hj]
      | some k =>
        rw [h.horizontal,h.horizontal,Pi.single_apply,Pi.single_apply]
        split_ifs <;> simp
    · exact sub_eq_zero.mpr (hj is)
  exact sub_eq_zero.mp (show D i (D j x) - D j (D i x) = 0 from hl hx ())

end Ivrii.Formal
