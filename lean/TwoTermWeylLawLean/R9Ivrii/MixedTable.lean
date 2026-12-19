module
public import TwoTermWeylLawLean.R9Ivrii.MixedCycle

/-! ## Two unrestricted impacts at arbitrary indices of a real orbit -/

public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Ivrii

variable {n q : ℕ} {Ω : Set (E (n+1))} {z : State (n+1)}

theorem detected_two_mixed {j k : ℕ} (hn : 1 ≤ n) (h : Domain ∞ Ω)
    (hz : z ∈ fixed Ω q) (hj : j < k) (hk : k < q)
    (hf : ∀ i < q, i ≠ j → i ≠ k → InfinitePatch Ω (pos ((B Ω)^[i+1] z)) ∨
      PlanePatch Ω (pos ((B Ω)^[i+1] z))) : ∃ t, Detected Ω q z t := by
  have hq : 0 < q := by omega
  by_contra hflat
  obtain ⟨U,p,x,hp,hx,rfl⟩ := h.section_chart hz.1.1
  obtain ⟨v,hv⟩ := hp.formal_full h hx
  have hd := hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)
  have hs := hp.section_near hx
  obtain ⟨A,hA,hP,hD,hT,hg'⟩ := ranked_orbit_valid h hd hs hz.1 v hv hq
  have hd' := (orbitChart_smooth h hd hs hz.1 q le_rfl).1
  have he : ∀ k, iteratedFDeriv ℝ k (fun y => orbitChart Ω p q y - p y) x = 0 :=
    undetected_flat h hp hx hz hflat
  have hU : A.u q = A.u 0 := by
    rw [hD]
    exact vectorTaylor_flat v (Ball.direction _) hd' hd he
  have hX : A.p q = A.p 0 := by
    rw [hP]
    exact vectorTaylor_flat v (Ball.location _) hd' hd he
  have hrec : RecordsQuadrics Ω (p x) q A := by
    intro i hle Q e hpatch
    obtain ⟨hc',hm⟩ := orbitChart_smooth h hd hs hz.1 (i+1) hle
    have hf := pos_smooth.contDiffAt.comp x hc'
    obtain ⟨hv',hg⟩ := hpatch.lift (P := pos ∘ orbitChart Ω p (i+1)) (x := x) v hf
      (hm.mono fun _ hy => hy.1)
    apply quadric_incidence hA hle
    · rw [hP]
      exact hv'
    · rw [hP]
      exact hg
  rcases q with _|q
  · omega
  apply no_mixed_cycle hn hA hX hU hT hj hk
  intro i hi hi' hi''
  rcases hf i hi hi' hi'' with hinf|hplane
  · exact Or.inl (hA.infinite_at hi (hg' i hi hinf))
  · exact Or.inr (hrec.plane hi hplane)

end Ivrii
