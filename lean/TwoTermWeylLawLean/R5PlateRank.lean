module
public import TwoTermWeylLawLean.R5PlateProbe

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Plate
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm
open scoped ComplexConjugate
variable {d : ℕ} {Ω : Set (V d)} {f : Func d} {S : Spectrum d}

theorem plate_probe (hΩ : Domain Ω) (hs : BasisFor Ω (frontier Ω) 0 S) {α : ℝ}
    (ha : -1 / ((d : ℝ) - 1) < α) (hb : α < 1) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ r : ℝ in atTop, ∃ k : Func d, ContDiff ℝ ∞ k ∧
      ∀ f : Func d, ContDiff ℝ ∞ f → 0 < mass Ω f → plateEnergy Ω α f ≤ r^4 * mass Ω f →
        ∃ j : Option (Fin d), ∃ i ∈ below S .closed (F*r),
          pair Ω (k * jet j f) (S.φ i).f ≠ 0 := by
  obtain ⟨c,hc,hc'⟩ := coercive hΩ ha hb
  obtain ⟨F,hF,h⟩ := spectral_probe hΩ hs
  let H := 1+1/c
  have h₁ : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH := zero_lt_one.trans_le h₁
  have hh : 1 < c * H^4 := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ h₁ (by decide)) hc.le)
    unfold H
    rw [mul_add,mul_one,mul_one_div,div_self hc.ne']
    linarith
  refine ⟨F*H,by positivity,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop hH).eventually h,eventually_gt_atTop 0] with r hr hp
  obtain ⟨k,hk,hk'⟩ := hr
  rw [mul_assoc]
  refine ⟨k,hk,fun f hf hm he => ?_⟩
  by_contra! hn
  have hu : (H*r)^2 * mass Ω f ≤ energy Ω 1 f := hk' f hf (hn none)
  have hv : (H*r)^2 * energy Ω 1 f ≤ energy Ω 2 f := by
    rw [hessian hΩ hf,Clamped.energy_one hΩ hf,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hk' _ (smooth_partial hf i) (hn (some i))
  have hl := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans hv) hc.le).trans ((hc' f hf).trans he)
  have ht : r^4 * mass Ω f < c*H^4 * (r^4 * mass Ω f) :=
    lt_mul_of_one_lt_left (by positivity) hh
  linarith only [ht,hl]

theorem plate_compare (hΩ : Domain Ω) (hs : BasisFor Ω (frontier Ω) 0 S) {α : ℝ}
    (ha : -1 / ((d : ℝ) - 1) < α) (hb : α < 1) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ r : ℝ in atTop,
      ∀ P : Func d → Prop, (∀ f, P f → ContDiff ℝ ∞ f) → ∀ c,
      sSup (dimensions P (mass Ω) (plateEnergy Ω α) c (r^4)) ≤
        (d+1) * (below S .closed (F*r)).ncard := by
  classical
  obtain ⟨F,hF,h⟩ := plate_probe hΩ hs ha hb
  refine ⟨F,hF,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨k,hk,hk'⟩ := hr
  intro P hP c
  apply csSup_le'
  rintro n ⟨u,hu⟩
  have hd (i : Fin n) : ContDiff ℝ ∞ (u i) := by
    have ht := (hu (Pi.single i 1) (by intro he; simpa using congrFun he i)).1
    have he : ∑ j, (Pi.single i (1:ℂ) : Fin n → ℂ) j • u j = u i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    exact hP _ (he ▸ ht)
  let J := Option (Fin d) × ↥(below S .closed (F*r))
  let v := fun i (j : J) => pair Ω (k * jet j.1 (u i)) (S.φ j.2).f
  have hl : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz i
    by_contra hi
    obtain ⟨hf,hm,he⟩ := hu z (fun h => hi (congrFun h i))
    obtain ⟨a,l,hl,hl'⟩ := hk' _ (hP _ hf) hm (by cases c; exact he; exact le_of_lt he)
    apply hl'
    have he' : k * jet a (∑ j, z j • u j) = ∑ j, z j • (k * jet a (u j)) := by
      rw [jet_sum _ hd,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
    rw [he',Clamped.pair_sum (hs.1 l).1.1.1 (fun j => k * jet a (u j)) (fun j =>
      bounded_memLp hΩ.2.2.1 hΩ.2.2.2.1 (hk.mul (jet_smooth (hd j) a)).continuous)]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] using
      congrFun hz (⟨a,⟨l,hl⟩⟩ : J)
  let := (finite_below hs .closed (F*r)).fintype
  simpa only [Module.finrank_pi,J,Fintype.card_prod,Fintype.card_option,
    Set.fintypeCard_eq_ncard,Fintype.card_fin] using hl.fintype_card_le_finrank


end Weyl.Plate
