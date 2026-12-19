module
public import TwoTermWeylLawLean.R9Ivrii.GraphPullback

/-! ## Reading infinite rank directly from a graph Taylor series -/

@[expose] public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {G : Graph n}

def Graph.infiniteRank (G : Graph n) : Prop :=
  ∀ m : ℕ, ∃ v : Fin m → List (Fin n),
    AlgebraicIndependent ℝ (fun i => (v i).foldr (fun j f => pderiv j f) G.height)

theorem Graph.infiniteRank.at_contact (h : G.infiniteRank) (hf : Full p u)
    (hu : u ⬝ᵥ u = 1) (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0) :
    InfiniteJets G p := by
  intro m
  obtain ⟨v,hv⟩ := h m
  refine ⟨fun i => G.jet p (v i),?_,fun i => Or.inr ⟨v i,rfl⟩⟩
  have hi := hv.map' (f := substAlgHom (Graph.admissible hg))
    (graph_subst_injective hf hu hg ht)
  simpa only [Function.comp_def,substAlgHom_apply,Graph.jet] using hi

theorem Valid.infinite_at {q : ℕ} {P : Path n}
    (h : Valid q P) {i : ℕ} (hi : i < q) (hg : (P.graph i).infiniteRank) :
    InfiniteJets (P.graph i) (P.p (i+1)) := by
  have hf : Full (P.p (i+1)) (P.u i) := by
    rw [h.line i hi]
    exact (h.full_at i hi.le).shift _
  exact hg.at_contact hf (h.unit i hi.le) (h.incidence i hi) (h.transverse i hi)

end Ivrii.Formal
