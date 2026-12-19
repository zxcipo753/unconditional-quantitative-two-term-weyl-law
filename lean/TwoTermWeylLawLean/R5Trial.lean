module
public import TwoTermWeylLawLean.R5ScalarForms

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

open Dirichlet
open scoped ComplexConjugate

variable {n : ℕ} {u : Fin n → Func d} {s : Fin n → ℝ}

theorem energy_sum (hΩ : Domain Ω) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (ho : ∀ i j, pair Ω (u i) (u j) = if i=j then 1 else 0)
    (hs : ∀ i, ScalarMode Ω (frontier Ω) 0 (s i) (smoothField (u i)))
    (z : Fin n → ℂ) (hf : clamped Ω 1 (∑ i, z i • u i)) :
    mass Ω (∑ i, z i • u i) = ∑ i, ‖z i‖^2 ∧
    energy Ω 1 (∑ i, z i • u i) = ∑ i, s i * ‖z i‖^2 := by
  let f := ∑ i, z i • u i
  have he := smooth_essential hΩ.2.2.1 hΩ.2.2.2.1 (Impact.wall_null hΩ) hf.1
    (Clamped.wall hf le_rfl)
  have hi (i) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (hu i).continuous
  have hj (j i) := bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (smooth_partial (hu i) j).continuous
  have hq (i) : (∑ j, pair Ω (partialAt j (u i)) (partialAt j f)) =
      (s i : ℂ) * conj (z i) := by
    have hh := (hs i).2.2 _ he
    simpa only [smoothField,Pi.zero_apply,Complex.ofReal_zero,zero_mul,integral_zero,add_zero,
      scalar_coordinates hΩ hu ho,f] using hh
  constructor
  · apply Complex.ofReal_injective
    rw [← pair_self_real,Clamped.pair_sum (g:=∑ i, z i • u i) he.1.1 u hi,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change z i * pair Ω (u i) f = _
    rw [show pair Ω (u i) f = _ from scalar_coordinates hΩ hu ho z i,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · have hh (j) : (mass Ω (partialAt j f) : ℂ) =
        ∑ i, z i * pair Ω (partialAt j (u i)) (partialAt j f) := by
      rw [← pair_self_real,← Clamped.pair_sum (g:=partialAt j f) (he.1.2.2 j).1
        (fun i => partialAt j (u i)) (hj j),← partial_sum hu]
      
    apply Complex.ofReal_injective
    rw [Clamped.energy_one hΩ hf.1,Complex.ofReal_sum,Complex.ofReal_sum]
    change (∑ j, (mass Ω (partialAt j f) : ℂ)) = _
    simp_rw [hh]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum,hq,mul_left_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul]

theorem forms_into_clamped (hΩ : Domain Ω) (E : ℝ) :
    modeDims (hodgeMode (p:=0) Ω .dirichlet false) (formPair Ω) .closed E ⊆
      dimensions (clamped Ω 1) (mass Ω) (energy Ω 1) .closed E := by
  rintro n ⟨v,s,hv,ho⟩
  let u := fun i => scalarPart (v i)
  have hu (i) : ContDiff ℝ ∞ (u i) := (hv i).2.2.1 _
  have hm (i) := scalar_mode hΩ (hv i).2.2
  simp only [scalar_pair] at ho
  refine ⟨u,fun z hz => ?_⟩
  have hf : clamped Ω 1 (∑ i, z i • u i) := by
    constructor
    · have ht : ContDiff ℝ ∞ (fun y => ∑ i, z i • u i y) :=
        ContDiff.sum (f:=fun i y => z i • u i y) (fun i _ => (hu i).const_smul (z i))
      convert ht using 1
      funext y
      simp [Finset.sum_apply]
    intro y hy j hj I
    have hw (i) : u i y = 0 :=
      ((hv i).2.2.2.2 y hy).2 _ (fun i => Fin.elim0 i)
    obtain rfl : j = 0 := by omega
    simp [coordJet,iteratedFDeriv_zero_apply,Finset.sum_apply,hw]
  obtain ⟨h₁,h₂⟩ := energy_sum hΩ hu ho hm z hf
  refine ⟨hf,?_,?_⟩
  · rw [h₁]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,
      pow_pos (norm_pos_iff.mpr hi) _⟩
  · simp only [Cut.test,h₁,h₂,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv i).2.1 (sq_nonneg _)


end Weyl.Windows
