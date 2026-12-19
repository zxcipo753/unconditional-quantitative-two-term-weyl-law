module

public import TwoTermWeylLawLean.PlateCoercive
public import TwoTermWeylLawLean.PlateProbes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Plate
open Dirichlet Boundary

variable {d : ℕ} {Ω U : Set (V d)} {f : Func d}

def jet (i : Option (Fin d)) (f : Func d) : Func d := i.elim f (fun j => partialAt j f)

theorem jet_smooth (hf : ContDiff ℝ ∞ f) (i : Option (Fin d)) : ContDiff ℝ ∞ (jet i f) := by
  cases i with
  | none => exact hf
  | some j => exact smooth_partial hf j

theorem jet_sum {n : ℕ} (u : Fin n → Func d) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (z : Fin n → ℂ) (j : Option (Fin d)) :
    jet j (∑ i, z i • u i) = ∑ i, z i • jet j (u i) := by
  cases j with
  | none => rfl
  | some j =>
    funext x
    change fderiv ℝ (∑ i, z i • u i) x (axis j) = _
    have h := HasFDerivAt.sum (u := Finset.univ) (fun i _ =>
      (((hu i).differentiable (by simp) x).hasFDerivAt.const_smul (z i)))
    rw [h.fderiv,Finset.sum_apply]
    exact map_sum (ContinuousLinearMap.apply ℝ ℂ (axis j)) _ _

theorem detect (hΩ : Domain Ω) (E : ℝ) {α : ℝ}
    (ha : -1 / ((d : ℝ) - 1) < α) (hb : α < 1) :
    ∃ F : Finset (Space Ω), ∀ f : Func d, ContDiff ℝ ∞ f →
      0 < mass Ω f → plateEnergy Ω α f ≤ E * mass Ω f →
      ∃ j : Option (Fin d), ∃ g ∈ F, pair Ω (jet j f) g ≠ 0 := by
  obtain ⟨c,hc,hc'⟩ := coercive hΩ ha hb
  let t := 1 + |E| / c
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hp : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨F,hF⟩ := probes hΩ hp
  refine ⟨F,fun f hf hm he => ?_⟩
  by_contra! hn
  have h₁ := hF f hf (hn none)
  have h₂ : t * energy Ω 1 f ≤ energy Ω 2 f := by
    rw [hessian hΩ hf,Clamped.energy_one hΩ hf,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hF _ (smooth_partial hf i) (hn (some i))
  have h₃ : t^2 * mass Ω f ≤ energy Ω 2 f := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ hp.le).trans h₂
  have h₄ : E < c * t^2 := by
    have h₅ : E < c * t := by
      unfold t
      rw [mul_add,mul_div_cancel₀ _ hc.ne']
      linarith [le_abs_self E]
    exact h₅.trans_le (mul_le_mul_of_nonneg_left (le_self_pow₀ ht (by decide : 2 ≠ 0)) hc.le)
  have hl := (mul_le_mul_of_nonneg_left h₃ hc.le).trans ((hc' f hf).trans he)
  rw [← mul_assoc] at hl
  exact (mul_lt_mul_of_pos_right h₄ hm).not_ge hl

/-- The same finite bound works for the free problem, both mixed
problems and every further restriction of the smooth trial space. -/
theorem bounded (hΩ : Domain Ω) (E : ℝ) {α : ℝ}
    (ha : -1 / ((d : ℝ) - 1) < α) (hb : α < 1)
    {P : Func d → Prop} (hP : ∀ f, P f → ContDiff ℝ ∞ f) (c : Cut) :
    BddAbove (dimensions P (mass Ω) (plateEnergy Ω α) c E) := by
  classical
  obtain ⟨F,hF⟩ := detect hΩ E ha hb
  let J := Option (Fin d) × ↥F
  refine ⟨Fintype.card J,fun n hn => ?_⟩
  obtain ⟨u,hu⟩ := hn
  have hs (i : Fin n) : ContDiff ℝ ∞ (u i) := by
    have h := (hu (Pi.single i 1) (by intro he; simpa using congrFun he i)).1
    have he : ∑ j, (Pi.single i (1:ℂ) : Fin n → ℂ) j • u j = u i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [he] at h
    exact hP _ h
  let v := fun i (j : J) => pair Ω (jet j.1 (u i)) j.2.val
  have hl : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz i
    by_contra hi
    obtain ⟨hf,hm,he⟩ := hu z (fun h => hi (congrFun h i))
    obtain ⟨a,g,hg,hne⟩ := hF _ (hP _ hf) hm (by cases c; exact he; exact le_of_lt he)
    apply hne
    rw [jet_sum _ hs,Clamped.pair_sum (Lp.memLp g) _ (fun i =>
      bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (jet_smooth (hs i) a).continuous)]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] using
      congrFun hz (⟨a,⟨g,hg⟩⟩ : J)
  simpa only [Module.finrank_pi,Fintype.card_fin] using hl.fintype_card_le_finrank

end Weyl.Plate
