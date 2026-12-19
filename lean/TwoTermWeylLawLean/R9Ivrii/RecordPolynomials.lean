module
public import TwoTermWeylLawLean.R9Ivrii.NonCircularPatch
public import TwoTermWeylLawLean.R9Ivrii.RecordedCycle
public import TwoTermWeylLawLean.R9Ivrii.AdjacentCycle

/-! ## Recording polynomial, quadratic and nonalgebraic patches on the same cycle -/

public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal Ivrii.Formal.NullArc
open scoped Topology ContDiff
namespace Ivrii

variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

theorem record_polynomials (h : Domain ∞ Ω) (hq : 0 < q) (hz : z ∈ fixed Ω q)
    (hflat : ¬∃ t, Detected Ω q z t) : ∃ A, RecordedCycle Ω z q A ∧
      ∀ i < q, NonCircularPatch Ω (pos ((B Ω)^[i+1] z)) → RegularMark (A.p (i+1)) := by
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT⟩ := orbit_valid h hd hs hz.1 v hv hq
  have hd' := (orbitChart_smooth h hd hs hz.1 q le_rfl).1
  have he : ∀ k, iteratedFDeriv ℝ k (fun y => orbitChart Ω p q y - p y) x = 0 :=
    undetected_flat h hp hx hz hflat
  refine ⟨A,⟨hA,?_,?_,hT,?_,?_⟩,?_⟩
  · rw [hP]
    exact vectorTaylor_flat v (Ball.location _) hd' hd he
  · rw [hD]
    exact vectorTaylor_flat v (Ball.direction _) hd' hd he
  · intro i hle Q e hpatch
    obtain ⟨hc',hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hle
    have hf := pos_smooth.contDiffAt.comp x hc'
    obtain ⟨hv',hg⟩ := hpatch.lift (P := pos ∘ orbitChart Ω p (i+1)) (x := x) v hf
      (hm.mono fun _ hy => hy.1)
    apply quadric_incidence hA hle
    · rw [hP]
      exact hv'
    · rw [hP]
      exact hg
  · intro i hi h0
    have hf : Full (A.p (i+1)) (A.u i) := by
      rw [hA.line i hi]
      exact (hA.full_at i hi.le).shift _
    have hu := hA.unit i hi.le
    rw [hP,hD] at hf
    rw [hD] at hu
    rw [hP]
    exact h0.orbit h hd hs hz.1 v i hi hf hu

  · intro i hi h0
    obtain ⟨hc,hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hi
    rw [hP]
    exact NonCircularPatch.lift (P := pos ∘ orbitChart Ω p (i+1)) (x := x) h0 v
      (pos_smooth.contDiffAt.comp x hc) (hm.mono fun _ hy => hy.1)

end Ivrii
