module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.UnboundedOrder
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.CompactOrder

/-! # The coefficient-field question in the uniform-order argument -/
@[expose] public section
noncomputable section
open MvPowerSeries
open scoped ContDiff
namespace Ivrii.AppendixA.Transfer
open Formal
variable {n q : ℕ}

theorem real_cycle_iff :
    FieldCycle ℝ n q ↔ ∃ P : Formal.Path n, Valid q P ∧ P.u q = P.u 0 ∧ P.p q = P.p 0 ∧
      ∀ i < q, 0 < constantCoeff (P.travel i) := by
  constructor
  · rintro ⟨p,u,t,hf,hu,h,hq,hp⟩
    obtain ⟨e,c,he,hc,hj⟩ := hf
    have choice (i : ℕ) : ∃ G : Formal.Graph n, i < q →
        G.Incident (p (i+1)) ∧
        let N := G.normal (p (i+1))
        constantCoeff (u i ⬝ᵥ N) ≠ 0 ∧
        (N ⬝ᵥ N) • (u i - u (i+1)) = (2 * (u i ⬝ᵥ N)) • N := by
      by_cases hi : i < q
      · obtain ⟨N,⟨a,b,H,hx,hinc,h1,h2⟩,ht,hr⟩ := (h i hi).2.2
        let G : Formal.Graph n := ⟨a,b,H⟩
        have hN : G.normal (p (i+1)) = N := by
          funext j
          obtain ⟨v,rfl⟩ := a.surjective j
          cases v with
          | none => simpa only [Graph.normal,G,Equiv.symm_apply_apply] using h1.symm
          | some v => simp only [Graph.normal,G,Equiv.symm_apply_apply]; exact (h2 v).symm
        refine ⟨G,fun _ => ⟨⟨hx,hinc⟩,?_⟩⟩
        rw [hN]
        exact ⟨ht,hr⟩
      exact ⟨⟨e,0,0⟩,fun hi' => False.elim (hi hi')⟩
    choose G hG using choice
    exact ⟨⟨p,u,t,G⟩,⟨⟨e,c,he,hc,hj⟩,hu,fun i hi => (h i hi).2.1,
      fun i hi => (hG i hi).1,fun i hi => (hG i hi).2.1,fun i hi => (hG i hi).2.2⟩,
      hq,hp,fun i hi => (h i hi).1⟩
  · rintro ⟨P,h,hu,hp,ht⟩
    refine ⟨P.p,P.u,P.travel,h.full,h.unit,?_,hu,hp⟩
    intro i hi
    refine ⟨ht i hi,h.line i hi,_,?_,h.transverse i hi,h.reflection i hi⟩
    refine ⟨(P.graph i).axes,(P.graph i).base,(P.graph i).height,
      (h.incidence i hi).1,(h.incidence i hi).2,?_,?_⟩
    · simp only [Graph.normal,Equiv.symm_apply_apply]
    · intro j
      simp only [Graph.normal,Equiv.symm_apply_apply]
      rfl

theorem no_real_cycle (hB : TheoremB) (hn : 1 ≤ n) (hq : 0 < q) : ¬ FieldCycle ℝ n q := by
  intro h
  obtain ⟨P,hv,hu,hp,ht⟩ := real_cycle_iff.mp h
  exact no_positive_formal_cycle hB hn hv hq hu hp ht

theorem smooth_order_of_descent (hB : TheoremB) (hn : 1 ≤ n) (hq : 0 < q)
    (desc : FieldCycle ℝ* n q → FieldCycle ℝ n q) :
    ∃ k, 0 < k ∧ Bounds (n+1) q k ∞ := by
  by_contra h
  exact no_real_cycle hB hn hq (desc (cycle_of_unbounded_order hq h))

theorem uniform_of_descent (hB : TheoremB)
    (desc : ∀ n, 1 ≤ n → ∀ q, 0 < q → FieldCycle ℝ* n q → FieldCycle ℝ n q)
    (f : ℕ × ℕ → ℕ → Bool) (hc : Computable₂ f)
    (hs : ∀ d, 2 ≤ d → ∀ q, 0 < q → ∀ k,
      f (d,q) k = true ↔ 0 < k ∧ Bounds d q k ∞)
    (hr : ∀ d, 2 ≤ d → ∀ q, 0 < q → ∀ k, 0 < k → Bounds d q k ∞ →
      Bounds d q k (↑(k+1))) : UniformFiniteOrder := by
  refine uniform_of_test f hc hs ?_ hr
  rintro (_|n) hd
  · omega
  intro q hq
  exact smooth_order_of_descent hB (by omega) hq (desc n (by omega) q hq)

end Ivrii.AppendixA.Transfer
