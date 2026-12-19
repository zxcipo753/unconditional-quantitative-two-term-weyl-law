module
public import TwoTermWeylLawLean.R9Ivrii.FiniteCoefficientField

/-! ## Recovering jets from derivatives on the stationary generators alone -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {G : Graph n} {W : Vars n → Weights n}
    {L : Type} [Field L] {ι : R n →+* L} {D : Vars n → Derivation ℤ L L}
    {F : Subfield L} {y : L}

theorem stationary_jet_recovery (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hW : TotalFrame W) (hD : ∀ i f, D i (ι f) = ι (vary (W i) f))
    (hF : ∀ x ∈ F, (∀ j, pencilOp D y j x = 0) → ∀ i, D i x ∈ F)
    (hf1 : ∀ k j, pencilOp D y j (ι (p k)) = 0)
    (hf2 : ∀ is j, pencilOp D y j (ι (G.jet p is)) = 0)
    (hp : CoordsIn ι F p) (is : List (Fin n)) : ι (G.jet p is) ∈ F := by
  induction is with
  | nil =>
    change ι (subst (G.arg p) G.height) ∈ F
    rw [← hg.2]
    exact hp _
  | cons j is ih =>
    let A := fun i (k : Fin n) => ι (vary (W i) (p (G.axes (some k))))
    let x := fun k => ι (G.jet p (k :: is))
    apply linear_descent (A := A) (u := x) _ _ _ j
    · intro i k
      unfold A
      rw [← hD]
      exact hF _ (hp _) (hf1 _) i
    · intro i
      have hh := hF _ ih (hf2 _) i
      rw [hD,Graph.vary_jet hg,map_sum] at hh
      simp only [map_mul] at hh
      exact hh
    · intro k
      obtain ⟨b,hb⟩ := contact_velocity hf hu hg ht hW k
      refine ⟨ι ∘ b,fun r => ?_⟩
      simpa only [A,Function.comp_apply,map_sum,map_mul,apply_ite ι,map_one,map_zero]
        using congrArg ι (hb r)

end Ivrii.Formal
