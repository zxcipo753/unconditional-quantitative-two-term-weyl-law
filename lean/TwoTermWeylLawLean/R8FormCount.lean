module
public import TwoTermWeylLawLean.R7Gate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Phase
open Windows Packets HalfSpace Upgrade58.NonlocalRobinTraceNorm
variable {d p m : ℕ} {Ω : Set (V d)} {N M : ℝ → ℝ} {A B C : ℝ}

/-- A positive leading coefficient already forces every truncated
mode-dimension set to be bounded. -/
theorem positive_count {F : Type} {mode : ℝ → F → Prop} {ip : F → F → ℂ}
    (hΩ : Domain Ω) (ha : 0 < A) :
    PositiveLaw Ω mode ip 1 A B ↔
      Law Ω (fun t => (sSup (modeDims mode ip .closed (t^2)) : ℕ)) A B := by
  rw [positive_iff_closed zero_lt_one]
  simp only [div_one]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hd : 1 ≤ d := le_trans (by decide) hΩ.1
  let Z := modeDims mode ip .closed
  have ht := leading hd (N:=fun t => ((sSup (Z (t^2)) : ℕ):ℝ))
    (A:=A*vol Ω) (B:=B*surf Ω) h 0
  simp only [add_zero] at ht
  intro E
  obtain ⟨t,hp,he,hh⟩ := ((ht.eventually (lt_mem_nhds (mul_pos ha (volume_pos hΩ)))).and
    ((eventually_ge_atTop E).and (eventually_ge_atTop 1))).exists
  have hb : BddAbove (Z (t^2)) := by
    by_contra hn
    rw [Nat.sSup_of_not_bddAbove hn,Nat.cast_zero,zero_div] at hp
    exact lt_irrefl _ hp
  apply hb.mono
  rintro n ⟨u,s,hu,ho⟩
  exact ⟨u,s,fun i => ⟨(hu i).1,le_trans (hu i).2.1
    (he.trans (le_self_pow₀ hh (by decide))),(hu i).2.2⟩,ho⟩

def reference (Ω : Set (V d)) (R : Wall → ℝ → ℝ) :=
  ∀ w, Law Ω (R w) (a d) (w.sign * b d)

theorem scalar_reference (hΩ : Domain Ω) (hm : MixedTests Ω) :
    ∃ S : Wall → Spectrum d, (∀ w, BasisFor Ω (w.D Ω) 0 (S w)) ∧
      reference Ω (fun w => count (S w).μ .closed 1) := by
  have he := (local_iff_closed hΩ.2.2.1).mpr ((mixed_iff hΩ).mp hm)
  have hs (w) := smooth_scalar_of_local he w (σ:=0) contDiff_const
  choose S hS using fun w => (hs w).1
  exact ⟨S,hS,fun w => (hs w).2 _ (hS w) .closed 1 le_rfl⟩
end Weyl.Phase
