module
public import TwoTermWeylLawLean.R9Ivrii.TaylorOrbit
public import TwoTermWeylLawLean.R9Ivrii.ExceptionalNull

/-! ## From a flat collision return to a positive formal cycle, §18.4

The construction is unconditional. The exclusion of general formal
cycles is the remaining optical obstruction. The last results explicitly
take Theorem B as an input. -/

public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff
namespace Ivrii

variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

theorem flat_return_cycle (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q)
    (hn : ¬∃ k, Detected Ω q z k) :
    ∃ A : Ivrii.Formal.Path n, Valid q A ∧ A.u q = A.u 0 ∧ A.p q = A.p 0 ∧
      ∀ i < q, 0 < constantCoeff (A.travel i) := by
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT⟩ := orbit_valid h hd hs hz.1 v hv hq
  have hd' := (orbitChart_smooth h hd hs hz.1 q le_rfl).1
  have he : ∀ k, iteratedFDeriv ℝ k (fun y => orbitChart Ω p q y - p y) x = 0 :=
    undetected_flat h hp hx hz hn
  refine ⟨A,hA,?_,?_,hT⟩
  · rw [hD]
    exact vectorTaylor_flat v (Ball.direction _) hd' hd he
  · rw [hP]
    exact vectorTaylor_flat v (Ball.location _) hd' hd he

theorem flat_return_action (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q)
    (hn : ¬∃ k, Detected Ω q z k) :
    ∃ A : Ivrii.Formal.Path n, Valid q A ∧ IdentityOnLines q A (identityMotion n) ∧
      0 < constantCoeff (action q A (identityMotion n)) := by
  obtain ⟨A,hA,hu,hp,ht⟩ := flat_return_cycle h hq hz hn
  exact ⟨A,hA,⟨by simpa only [identity_rotate] using hu,0,by simp [hp]⟩,
    cyclic_positive hA hq hu hp ht⟩

theorem detected_of_theoremB (hB : TheoremB) (hd : 1 ≤ n) (h : Domain ∞ Ω)
    (hq : 0 < q) (hz : z ∈ fixed Ω q) : ∃ k, Detected Ω q z k := by
  by_contra hn
  obtain ⟨A,hA,hu,hp,ht⟩ := flat_return_cycle h hq hz hn
  exact no_positive_formal_cycle hB hd hA hq hu hp ht

theorem theoremA_of_theoremB (hB : TheoremB) : TheoremA := by
  apply theoremA_iff_detection.mpr
  rintro (_|n) hd
  · omega
  intro Ω h q hq z hz
  exact detected_of_theoremB hB (by omega) h (by omega) hz

theorem ivrii_of_theoremB (hB : TheoremB) {d : ℕ} (hd : 2 ≤ d) : IvriiIn d :=
  fun Ω h => ((theoremA_of_theoremB hB d hd).2 Ω h).2.1

end Ivrii
