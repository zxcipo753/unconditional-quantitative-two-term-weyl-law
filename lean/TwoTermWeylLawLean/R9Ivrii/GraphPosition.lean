module
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicInterior
public import TwoTermWeylLawLean.R9Ivrii.GraphPullback

/-! ## Detecting individual nonalgebraicity directly on the Taylor graph -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {G : Graph n}

/-- The position vector on the graph, in the centered horizontal variables. -/
def Graph.plot (G : Graph n) (j : Axis n) : MvPowerSeries (Fin n) ℝ :=
  match G.axes.symm j with
  | none => G.height
  | some i => X i + C (G.base i)

def Graph.nonalgebraic (G : Graph n) : Prop := AlgebraicIndependent ℝ G.plot

theorem Graph.Incident.plot (hg : G.Incident p) :
    (substAlgHom (Graph.admissible hg) : MvPowerSeries (Fin n) ℝ →ₐ[ℝ] R n) ∘ G.plot = p := by
  funext j
  obtain ⟨(_|i),rfl⟩ := G.axes.surjective j
  · rw [Function.comp_apply,Graph.plot,G.axes.symm_apply_apply,substAlgHom_apply]
    exact hg.2.symm
  · rw [Function.comp_apply,Graph.plot,G.axes.symm_apply_apply]
    simp only [map_add,substAlgHom_apply,subst_X (Graph.admissible hg),
      subst_C,Graph.arg,sub_add_cancel]

theorem Graph.nonalgebraic_iff (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0) :
    G.nonalgebraic ↔ AlgebraicIndependent ℝ p := by
  let f : MvPowerSeries (Fin n) ℝ →ₐ[ℝ] R n := substAlgHom (Graph.admissible hg)
  have he : f ∘ G.plot = p := hg.plot
  constructor
  · intro h
    rw [← he]
    exact AlgebraicIndependent.map' h (f := f) (graph_subst_injective hf hu hg ht)
  · intro h
    exact AlgebraicIndependent.of_comp f (he.symm ▸ h : AlgebraicIndependent ℝ (f ∘ G.plot))

theorem Valid.nonalgebraic_at {q i : ℕ} {P : Path n} (h : Valid q P) (hi : i < q) :
    (P.graph i).nonalgebraic ↔ AlgebraicIndependent ℝ (P.p (i+1)) := by
  have hf : Full (P.p (i+1)) (P.u i) := by
    rw [h.line i hi]
    exact (h.full_at i hi.le).shift _
  exact Graph.nonalgebraic_iff hf (h.unit i hi.le) (h.incidence i hi) (h.transverse i hi)

end Ivrii.Formal
