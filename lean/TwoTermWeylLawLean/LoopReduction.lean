module

public import TwoTermWeylLawLean.LoopNull
public import TwoTermWeylLawLean.VelocityCone
public import TwoTermWeylLawLean.BallDomain

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Variation

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d} {q : ℕ}

/-- Allow arbitrary positive speed. The first segment starts at the
interior point, not at the preceding boundary point. -/
def recordPath (z : State d) (o : Orbit d) (r : ℝ) : Logbook d :=
  ((z.1,r • z.2.val),
    (fun i => (if i = 0 then z.1 else o.y i, r • o.u i)),
    (fun i => (o.t (i+1) - if i = 0 then 0 else o.t i) / r))

theorem record_crossing (h : Regular Ω z o) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    crossing Ω (recordPath z o r) i := by
  have ha := h.incidence (i+1)
  rw [add_sub_cancel_right] at ha
  simp only [crossing,site,elapsed,speedVec,recordPath,Nat.succ_ne_zero,ite_false,Nat.cast_succ]
  refine ⟨?_,h.hit _,?_,?_⟩
  · rw [smul_smul,div_mul_cancel₀ _ hr.ne']
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl,ite_eq_left rfl,sub_zero,Nat.cast_zero,h.2.2.2.2.1,← h.initialLine,h.endpt]
    · rw [ite_eq_right hi,ite_eq_right hi]
      exact (h.endpt _).symm
  · rw [real_inner_smul_left]
    exact (mul_pos hr ha).ne'
  · rw [h.step]
    simp only [reflect,smul_sub,smul_smul,real_inner_smul_left]
    rw [mul_left_comm]

theorem record_history (h : Regular Ω z o) {r : ℝ} (hr : 0 < r) (q : ℕ) :
    history Ω q (recordPath z o r) := by
  have hu : ‖z.2.val‖ = 1 := by rw [← h.2.2.2.2.1,h.speed]
  refine ⟨smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)),
    by simp [site,recordPath],?_,?_,fun i _ => record_crossing h hr i⟩
  · simp only [speedVec,recordPath,Nat.cast_zero,h.2.2.2.2.1]
  · intro i _
    simp only [speedVec,recordPath,norm_smul,h.speed,hu]

theorem record_loop (h : Regular Ω z o) {r : ℝ} (hr : 0 < r) (hq : 1 ≤ q)
    {s : ℝ} (he : o.atFlight q s = z.1) (hv : o.u q ≠ z.2.val) :
    recordPath z o r ∈ changed Ω q := by
  refine ⟨⟨record_history h hr q,(s - o.t q) / r,?_⟩,?_⟩
  · simp only [site,speedVec,recordPath,ite_eq_right (by omega : q ≠ 0),smul_smul,
      div_mul_cancel₀ _ hr.ne']
    exact he
  · exact fun hc => hv (smul_right_injective _ hr.ne' hc)

end Variation

open Variation

variable {d : ℕ} {Ω : Set (V d)}

/-- No nonperiodicity or almost-everywhere completeness input. -/
theorem nonperiodic_loops_null (hΩ : Domain Ω) (q : ℕ) (hq : 1 ≤ q) :
    liouville Ω (spatial Ω q \ {z | RegularReturn Ω z}) = 0 := by
  refine cone_null ((spatial_measurable hΩ.2.2.1 q).diff (measurable_regularReturn hΩ.2.2.1))
    (changed_null hΩ q) ?_
  rintro z ⟨⟨o,h,s,hs,he⟩,hn⟩ r hr _
  exact ⟨recordPath z o r,record_loop h hr hq he (fun hv => hn ⟨o,h,q,hq,s,hs,he,hv⟩),rfl⟩

theorem loops_of_ordinary (hΩ : Domain Ω) (hs : liouville Ω (singular Ω) = 0)
    (hp : liouville Ω {z | RegularReturn Ω z} = 0) : Loops Ω := by
  apply (loops_iff_spatial hΩ hs).mpr
  intro q hq
  apply measure_mono_null _ (measure_union_null (nonperiodic_loops_null hΩ q hq) hp)
  intro z hz
  by_cases h : RegularReturn Ω z
  · exact Or.inr h
  · exact Or.inl ⟨hz,h⟩

theorem loops_of_A (hA : TheoremA) (hΩ : Domain Ω) : Loops Ω :=
  (theoremA_iff.mp hA d Ω hΩ).elim (loops_of_ordinary hΩ)

/-- Once A is known, both geometric clauses of E and the counterexample
at the ball center leave just the universal local spectral assertion. -/
theorem theoremE_iff_local_of_A (hA : TheoremA) :
    TheoremE ↔ ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → LocalE Ω := by
  rw [theoremE_iff]
  exact ⟨fun h d Ω hΩ => (h d Ω hΩ).2,
    fun h d Ω hΩ => ⟨loops_of_A hA hΩ,h d Ω hΩ⟩⟩

end Weyl
