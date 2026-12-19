module
public import TwoTermWeylLawLean.R9Normal
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.TangentContact

@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Ivrii.AppendixA.Diff

def mark (P : Cycle ℝ n q) (i : ℕ) (G : Ivrii.Formal.Graph n) :=
  G.Incident (P.p (i+1)) ∧
  let N := G.normal (P.p (i+1))
  constantCoeff (P.u i ⬝ᵥ N) ≠ 0 ∧
    (N ⬝ᵥ N) • (P.u i - P.u (i+1)) = (2 * (P.u i ⬝ᵥ N)) • N

theorem graph_at (P : Cycle ℝ n q) {i : ℕ} (hi : i < q)
    (hf : Full (P.p i) (P.u i)) : ∃ G, mark P i G := by
  obtain ⟨a,N,h1,hz,hn,hr⟩ := normal_chart (P.unit i hi.le) (P.unit _ hi)
    (P.turn i hi) (P.tangent i hi)
  have ht : Touch (P.p (i+1)) N := ⟨a,h1,hz⟩
  obtain ⟨e,b,H,hx,hinc,h0,hn'⟩ := ht.contact (u := P.u i) (by
    rw [P.line i hi]
    exact hf.shift _)
  let G : Ivrii.Formal.Graph n := ⟨e,b,H⟩
  have he : G.normal (P.p (i+1)) = N := by
    funext j
    obtain ⟨k,rfl⟩ := e.surjective j
    cases k with
    | none => simpa only [Ivrii.Formal.Graph.normal,G,Equiv.symm_apply_apply] using h0.symm
    | some k =>
      simp only [Ivrii.Formal.Graph.normal,G,Equiv.symm_apply_apply]
      exact (hn' k).symm
  refine ⟨G,⟨hx,hinc⟩,?_⟩
  rw [he]
  exact ⟨hn,hr⟩

theorem full_each (P : Cycle ℝ n q) (hq : 0 < q) (i : ℕ) (hi : i ≤ q) :
    Full (P.p i) (P.u i) := by
  induction i with
  | zero => exact start_full P hq
  | succ i ih =>
    have hh := ih (by omega)
    obtain ⟨G,hG,ht,hr⟩ := graph_at P hi hh
    have hf : Full (P.p (i+1)) (P.u i) := by rw [P.line i hi]; exact hh.shift _
    exact hf.reflect hG (P.unit _ hi) ht hr

def PositiveOrbit (n q : ℕ) :=
  ∃ P : Ivrii.Formal.Path n, Ivrii.Formal.Valid q P ∧ P.u q = P.u 0 ∧ P.p q = P.p 0 ∧
    ∀ i < q, 0 < constantCoeff (P.travel i)

theorem assemble (P : Cycle ℝ n q) (hq : 0 < q) : PositiveOrbit n q := by
  have h (i : ℕ) : ∃ G, i < q → mark P i G := by
    by_cases hi : i < q
    · obtain ⟨G,hG⟩ := graph_at P hi (full_each P hq i hi.le)
      exact ⟨G,fun _ => hG⟩
    obtain ⟨G,_⟩ := graph_at P hq (start_full P hq)
    exact ⟨G,fun hh => (hi hh).elim⟩
  choose G hG using h
  exact ⟨⟨P.p,P.u,P.t,G⟩,⟨start_full P hq,P.unit,P.line,
    fun i hi => (hG i hi).1,fun i hi => (hG i hi).2.1,fun i hi => (hG i hi).2.2⟩,
    P.closeU,P.closeP,P.positive⟩

end Weyl.Jet.Bridge
