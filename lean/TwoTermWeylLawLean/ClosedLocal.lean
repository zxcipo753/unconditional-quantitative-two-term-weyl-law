module

public import TwoTermWeylLawLean.SpectralInvariance

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

theorem weighted_strict (hS : BasisFor Ω D σ S) {ψ : Func d}
    (h : WeightedLaw Ω D S .closed ψ) : WeightedLaw Ω D S .strict ψ := by
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (isLittleO_iff.mp h hε)
  filter_upwards [eventually_gt_atTop N,eventually_gt_atTop 0] with t hn ht
  let F := fun s : ℝ => (∫ x, ψ x * (diagonal S .strict t x : ℂ) ∂dx Ω) -
    (a d : ℂ) * (s : ℂ)^d * (∫ x, ψ x ∂dx Ω) -
    (b d : ℂ) * (s : ℂ)^(d-1) *
      ((∫ y in frontier Ω \ D, ψ y ∂area Ω) - ∫ y in D, ψ y ∂area Ω)
  have hf : Continuous F := by unfold F; fun_prop
  have hg : Continuous (fun s : ℝ => ε * ‖s^(d-1)‖) := by fun_prop
  refine le_of_tendsto_of_tendsto
    (hf.norm.continuousAt (x := t) |>.continuousWithinAt (s := Iio t))
    (hg.continuousAt (x := t) |>.continuousWithinAt (s := Iio t)) ?_
  filter_upwards [diagonal_left hS ht,(lt_mem_nhds hn).filter_mono nhdsWithin_le_nhds]
    with s hs hns
  have hh := hN s hns.le
  rw [hs] at hh
  exact hh

theorem weighted_change (ho : IsOpen Ω) (hS : BasisFor Ω D σ S) (hR : BasisFor Ω D σ R)
    {ψ : Func d} {c : Cut} (h : WeightedLaw Ω D S c ψ) : WeightedLaw Ω D R c ψ := by
  refine IsLittleO.congr' h (Eventually.of_forall fun t => ?_) (EventuallyEq.refl ..)
  have hh : (∫ x, ψ x * (diagonal S c t x : ℂ) ∂dx Ω) =
      ∫ x, ψ x * (diagonal R c t x : ℂ) ∂dx Ω := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [diagonal_change ho hS hR c t hx]
  dsimp only
  rw [hh]

def ClosedLocal {d : ℕ} (Ω : Set (V d)) : Prop :=
  ∀ D, Partition Ω D → ∀ σ : V d → ℝ, ContDiff ℝ ∞ σ →
    ∃ S, BasisFor Ω D σ S ∧ (∀ᵐ x ∂dx Ω, LocalLaw S .closed x) ∧
      (∀ ψ, ContDiff ℝ ∞ ψ → WeightedLaw Ω D S .closed ψ)

theorem local_iff_closed (ho : IsOpen Ω) : LocalE Ω ↔ ClosedLocal Ω := by
  constructor
  · intro h D hd σ hσ
    obtain ⟨⟨S,hS⟩,he⟩ := h D hd σ hσ
    exact ⟨S,hS,he S hS .closed⟩
  intro h D hd σ hσ
  obtain ⟨S,hS,hl,hw⟩ := h D hd σ hσ
  refine ⟨⟨S,hS⟩,fun R hR c => ⟨?_,fun ψ hψ => ?_⟩⟩
  · filter_upwards [hl,ae_restrict_mem ho.measurableSet] with x hx hx'
    have h' : LocalLaw R .closed x := by
      unfold LocalLaw
      simp_rw [diagonal_change ho hR hS .closed _ hx']
      exact hx
    exact (ordered_diagonal hR x).transfer (P := fun t => a d * t^d)
      (Q := fun t => t^(d-1)) (c := .closed) (by fun_prop) (by fun_prop) h' c
  · have h' := weighted_change ho hS hR (hw ψ hψ)
    cases c
    · exact h'
    · exact weighted_strict hR h'

end Weyl
