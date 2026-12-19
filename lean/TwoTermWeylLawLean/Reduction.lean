module

public import TwoTermWeylLawLean.Agreement
public import TwoTermWeylLawLean.Powers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl

variable {d : ℕ} {Ω : Set (V d)} {z : State d} {o : Orbit d}

/-- Initial data for which there is no complete ordinary trajectory. -/
def singular (Ω : Set (V d)) : Set (State d) :=
  {z | z.1 ∈ Ω ∧ ¬ ∃ o, Regular Ω z o}

theorem Regular.return_index_pos (h : Regular Ω z o) {s : ℝ} (hs : 0 < s)
    {i : ℤ} (hi : s ∈ Ico (o.t i) (o.t (i+1))) (hx : o.atFlight i s = z.1) :
    0 < i := by
  have hge : 0 < i+1 := h.mono.lt_iff_lt.mp ((h.2.1.trans hs).trans hi.2)
  have hne : i ≠ 0 := by
    rintro rfl
    rw [h.initialLine, add_eq_left] at hx
    have hv := (smul_eq_zero.mp hx).resolve_left hs.ne'
    have hv' := h.speed 0
    rw [h.2.2.2.2.1,hv,norm_zero] at hv'
    exact zero_ne_one hv'
  omega

theorem Regular.oriented_return (h : Regular Ω z o) (hΩ : Domain Ω)
    (hr : Returns Ω z true) : RegularReturn Ω z := by
  obtain ⟨I,γ,hγ,s,hI,hs,hx,hv⟩ := hr
  obtain ⟨i,hi⟩ := h.cover s
  have he := h.agrees hΩ I γ hγ s hI i hi.1 hi.2
  have hy : o.atFlight i s = z.1 := (congrArg Prod.fst he).symm.trans hx
  have hpos := h.return_index_pos hs hi hy
  have hu : o.u i = z.2.val := by
    have hh := (congrArg Prod.snd he).symm.trans (hv rfl)
    simpa only [compress,hy,h.1,ite_true] using hh
  refine ⟨o,h,i.toNat,by omega,s,?_⟩
  rw [Int.toNat_of_nonneg hpos.le]
  exact ⟨hi,hy,hu⟩

theorem oriented_inclusion (hΩ : Domain Ω) :
    {z | Returns Ω z true} ⊆ singular Ω ∪ {z | RegularReturn Ω z} := by
  intro z hz
  by_cases ho : ∃ o, Regular Ω z o
  · obtain ⟨o,h⟩ := ho
    exact Or.inr (h.oriented_return hΩ hz)
  · obtain ⟨I,γ,hγ,_⟩ := hz
    exact Or.inl ⟨hγ.2.2.1,ho⟩

/-- No countable restriction on the possible return times or the
continuations was imposed in reducing A to ordinary billiards. -/
theorem theoremA_iff : TheoremA ↔
    ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω →
      liouville Ω (singular Ω) = 0 ∧ liouville Ω {z | RegularReturn Ω z} = 0 := by
  constructor
  · intro h d Ω hΩ
    obtain ⟨⟨E,_,hE,ha⟩,hp⟩ := h d Ω hΩ
    constructor
    · apply measure_mono_null _ hE
      rintro z ⟨hz,hn⟩
      by_contra he
      obtain ⟨o,ho,_⟩ := ha z hz he
      exact hn ⟨o,ho⟩
    · exact measure_mono_null (fun _ hz => regular_return_generalized hΩ hz) hp
  · intro h d Ω hΩ
    obtain ⟨hs,hp⟩ := h d Ω hΩ
    constructor
    · refine ⟨singular Ω,fun _ hz => ⟨hz.1,mem_univ _⟩,hs,?_⟩
      intro z hz he
      have ho : ∃ o, Regular Ω z o := by
        by_contra hn
        exact he ⟨hz,hn⟩
      obtain ⟨o,h⟩ := ho
      exact ⟨o,h,h.agrees hΩ⟩
    · exact measure_mono_null (oriented_inclusion hΩ) (measure_union_null hs hp)

def DirichletNeumannB : Prop :=
  ∀ (d : ℕ) (Ω : Set (V d)), Domain Ω → ∀ w : Wall, Spectral Ω (w.D Ω) 0 fun S =>
    ∀ (c : Cut) (m : ℕ), 1 ≤ m → Law Ω (count S.μ c m) (a d) (w.sign * b d)

/-- Deduction at the spectrum of the original weak problems. -/
theorem dirichlet_neumann_of_A_C (hA : TheoremA) (hC : TheoremC) : DirichletNeumannB := by
  intro d Ω hΩ w
  apply all_powers
  obtain ⟨hm,h⟩ := hC d Ω hΩ
  obtain ⟨hb,hr⟩ := h w (1/4) (by norm_num) (by norm_num)
  refine ⟨hb,fun S hS c => ?_⟩
  exact dynamic_to_littleO hΩ ((theoremA_iff.mp hA d Ω hΩ).2) hm
    (by norm_num : (0 : ℝ) < 1/4) (hr S hS c)

end Weyl

