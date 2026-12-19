module
public import TwoTermWeylLawLean.R8PlateSpace

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

variable {α δ p η : ℝ}

theorem plate_ceiling (hΩ : Domain Ω) (hS : BasisFor Ω (frontier Ω) 0 S)
    (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1)
    (hd : 0 < δ) (hp : 1 < p) (he : 0 < η) :
    ∀ᶠ t : ℝ in atTop, ∀ P : Func d → Prop, (∀ f, P f → ContDiff ℝ ∞ f) → ∀ c : Cut,
      plateN Ω P α c t ≤ count S.μ .closed 1 (p*t) + d*count S.μ .closed 1 (δ*t) + η*t^d := by
  filter_upwards [plate_space hΩ hS ha hb hd hp he] with t ht
  intro P hP c
  have hn : (dimensions P (mass Ω) (plateEnergy Ω α) c (t^4)).Nonempty := by
    exact ⟨0,fun _ => 0,fun z hz => (hz (Subsingleton.elim _ _)).elim⟩
  · obtain ⟨u,hu⟩ := Nat.sSup_mem hn (Plate.bounded hΩ _ ha hb hP c)
    refine ht u ?_ (fun z hz => ⟨(hu z hz).2.1,?_⟩)
    · intro i
      have hh := (hu (Pi.single i 1) (by intro h; simpa using congrFun h i)).1
      have heq : ∑ j, (Pi.single i (1:ℂ) : _ → ℂ) j • u j = u i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        simp
      rw [heq] at hh
      exact hP _ hh
    have hc := (hu z hz).2.2
    cases c
    · exact hc
    exact le_of_lt hc


theorem count_dilate {N : ℝ → ℝ} {A : ℝ}
    (h : Tendsto (fun t => N t / t^d) atTop (𝓝 A)) (hp : 0 < p) :
    Tendsto (fun t => N (p*t) / t^d) atTop (𝓝 (A*p^d)) := by
  refine ((h.comp (tendsto_id.const_mul_atTop hp)).mul_const (p^d)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply,id,mul_pow]
  field_simp

end Weyl.Packets
