module

public import TwoTermWeylLawLean.Join

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Impact

variable {d : ℕ} {Ω : Set (V d)} {ν : Measure (State d)} {z : State d} {b : Stamp d}

/-- No positive first transverse contact from a prescribed state.
Initial position can be either interior or on the collision section. -/
def missed (Ω : Set (V d)) : Set (State d) :=
  {z | ¬ ∃ b, Leg Ω (z,0) b}

theorem Leg.translate (h : Leg Ω (z,0) b) (t : ℝ) : Leg Ω (z,t) (b.1,b.2+t) := by
  have hp : 0 < b.2 := h.1
  refine ⟨by dsimp; linarith, h.2.1, ?_, h.2.2.2.1,h.2.2.2.2.1, ?_⟩
  · simpa only [line,add_sub_cancel_right,sub_zero] using h.2.2.1
  · intro s hs
    have he : s - t ∈ Ioo (0 : ℝ) b.2 := ⟨sub_pos.mpr hs.1,sub_lt_iff_lt_add.mpr hs.2⟩
    simpa only [line,sub_zero] using h.2.2.2.2.2 (s-t) he

theorem no_next_null (ho : IsOpen Ω) (hf : FluxIdentities Ω ν)
    (hn : ν (missed Ω) = 0) (n : ℕ) :
    liouville Ω (liftTo Ω n (pull Ω univ)ᶜ) = 0 := by
  rw [transport ho hf _ (pull_measurable ho MeasurableSet.univ).compl]
  apply measure_mono_null (t := missed Ω ×ˢ (univ : Set ℝ))
  · rintro ⟨z,t⟩ ha
    refine ⟨?_,mem_univ _⟩
    rintro ⟨b,hb⟩
    exact ha.2 ⟨_,mem_univ _,hb.translate t⟩
  · rw [Measure.prod_prod,hn,zero_mul]

/-- All finite tangency exceptions are removed using only a first-contact
nullity on each of the two spaces. -/
theorem all_stages_ae (ho : IsOpen Ω) (hf : FluxIdentities Ω ν)
    (hi : liouville Ω ((Ω ×ˢ univ) ∩ missed Ω) = 0) (hn : ν (missed Ω) = 0) :
    ∀ᵐ z ∂liouville Ω, z.1 ∈ Ω → AllStages Ω z := by
  have h₀ : ∀ᵐ z ∂liouville Ω, z ∉ ((Ω ×ˢ univ) ∩ missed Ω) :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hi)
  have h₁ : ∀ᵐ z ∂liouville Ω, ∀ n, z ∉ liftTo Ω n (pull Ω univ)ᶜ := by
    rw [ae_all_iff]
    intro n
    exact ae_iff.mpr (by simpa using no_next_null ho hf hn n)
  filter_upwards [h₀,h₁] with z h0 h1
  intro hz n
  induction n with
  | zero =>
    have he : ∃ b, Leg Ω (z,0) b := by
      by_contra hh
      exact h0 ⟨⟨hz,mem_univ _⟩,hh⟩
    obtain ⟨b,hb⟩ := he
    exact ⟨b,(z,0),⟨hz,rfl⟩,hb⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    have he : a ∈ pull Ω univ := by
      by_contra hh
      exact h1 n ⟨a,hh,ha⟩
    obtain ⟨b,_,hb⟩ := he
    exact ⟨b,a,ha,hb⟩

theorem singular_null (ho : IsOpen Ω) (hf : FluxIdentities Ω ν) (hν : ν univ ≠ ⊤)
    (hi : liouville Ω ((Ω ×ˢ univ) ∩ missed Ω) = 0) (hn : ν (missed Ω) = 0) :
    liouville Ω (singular Ω) = 0 := by
  have hr : ∀ᵐ z ∂liouville Ω, z.1 ∈ Ω → ∃ p, Ray Ω z p := by
    filter_upwards [all_stages_ae ho hf hi hn,escape ho hf hν] with z hs he
    exact fun hz => ray_of_stages ho (hs hz) he
  have he : ∀ᵐ z ∂liouville Ω, z ∉ singular Ω := by
    filter_upwards [hr,(reverse_preserving Ω).quasiMeasurePreserving.ae hr] with z hp hq
    rintro ⟨hz,hn⟩
    obtain ⟨p,hp⟩ := hp hz
    obtain ⟨q,hq⟩ := hq hz
    exact hn ⟨join z p q,complete hz hp hq⟩
  simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp he

/-- Separate the return theorem from the hypotheses needed solely for
completeness. Agreement for the broad class is supplied by
theoremA_iff_clauses. -/
theorem theoremA_of_flux
    (h : ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      FluxIdentities Ω (outgoing Ω) ∧ outgoing Ω univ ≠ ⊤ ∧
      liouville Ω ((Ω ×ˢ univ) ∩ missed Ω) = 0 ∧ outgoing Ω (missed Ω) = 0 ∧
      liouville Ω {z | RegularReturn Ω z} = 0) :
    TheoremA := by
  apply theoremA_iff.mpr
  intro d Ω hΩ
  obtain ⟨hf,hν,hi,hn,hp⟩ := h d Ω hΩ
  exact ⟨singular_null hΩ.2.2.1 hf hν hi hn,hp⟩

end Impact

end Weyl

