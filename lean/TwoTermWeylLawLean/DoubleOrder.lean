module

public import TwoTermWeylLawLean.FirstContactRank
public import TwoTermWeylLawLean.JetReversal

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d k j : ℕ}

variable {T : Trial d} {Ω : Set (V d)} {x : Logbook d}

theorem Contacts.no_reversal (h : Contacts 2 T) (hd : 2 ≤ d)
    (hr : ∀ x, fderiv ℝ (T.u 1) 0 x = -fderiv ℝ (T.u 0) 0 x) : False := by
  have hi : 1 ∈ Icc 1 2 := ⟨le_rfl,by decide⟩
  have hj : Joint (fderiv ℝ (T.P 1) 0) 0 := by
    apply h.initial.bounce (h.wall 1 hi) (h.velocity 0 (by decide)) (h.transverse 1 hi).1
    intro x y
    have ht := h.symmetric 1 hi x y
    simp only [Nat.sub_self,hr,sub_neg_eq_add,inner_add_left] at ht
    change ⟪_ - (0 : V d),_⟫ = ⟪_ - (0 : V d),_⟫
    rw [sub_zero,sub_zero]
    linarith
  have hh : Function.Injective (fderiv ℝ (T.P 1) 0).toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun x hx => hj x hx rfl))
  have ht := LinearMap.finrank_range_of_inj hh
  rw [h.rank 1 hi,finrank_euclideanSpace_fin] at ht
  omega

theorem Germs.no_double (h : Germs 2 1 T) (hc : Contacts 2 T) (hd : 2 ≤ d) : False := by
  have h₁ : 1 ∈ Icc 1 2 := ⟨le_rfl,by decide⟩
  have h₂ : 2 ∈ Icc 1 2 := ⟨by decide,le_rfl⟩
  have hf := h.edge 1 h₁
  have hg := h.edge 2 h₂
  simp only [show (1 : ℕ) ≠ 2 by decide,ite_false] at hf
  simp only [ite_true] at hg
  have he : T.l 1 0 • T.u 1 0 + T.l 2 0 • T.u 2 0 = 0 := by
    rw [← show T.P 2 0 - T.P 1 0 = T.l 1 0 • T.u 1 0 from hf.1,← show T.P 1 0 - T.P 2 0 = T.l 2 0 • T.u 2 0 from hg.1]
    abel
  obtain ⟨hl,hu⟩ := opposite (h.pos 1 h₁) (h.pos 2 h₂) (hc.unit 1 h₁.2) (hc.unit 2 le_rfl) he
  apply hc.no_reversal hd
  intro x
  have ha := hf.test le_rfl ((at_test (h.P 2 h₂) x).sub (at_test (h.P 1 h₁) x))
    ((at_test (h.l 1 h₁) x).smul (at_test (h.u 1 h₁.2) x))
  have hb := hg.test le_rfl ((at_test (h.P 1 h₁) x).sub (at_test (h.P 2 h₂) x))
    ((at_test (h.l 2 h₂) x).smul (at_test (h.u 2 le_rfl) x))
  rw [← h.close.fst le_rfl]
  apply opposite_linear (h.pos 1 h₁) (hc.unit 1 h₁.2) (hc.velocity 1 h₁.2 x)
    (hc.velocity 2 le_rfl x) (by rw [hu,neg_neg])
    (p := fderiv ℝ (T.l 1) 0 x) (q := fderiv ℝ (T.l 2) 0 x)
  rw [← hl] at hb
  rw [← ha,← hb]
  abel

/-- For real two-impact orbits the section defect is already visible
at first order, even though the independent degree-one test succeeds. -/
theorem double_first (hΩ : Domain Ω) (hx : x ∈ periodicRecords Ω 2) :
    fderiv ℝ (sectionDefect Ω 2 x) x.1 ≠ 0 := by
  intro he
  have h := recorded_cycle hΩ hx
  obtain ⟨C,hC⟩ := slice_exists (le_trans (by decide) hΩ.1) x.1 h.hist.1
  have hf : Flat Ω 2 1 x := by
    intro n hn
    have : n = 1 := le_antisymm hn.2 hn.1
    subst n
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_one_apply,he]
    rfl
  exact (h.germs hΩ hC hf).no_double (h.contacts hΩ hC (by decide) le_rfl hf) hΩ.1

end Jet
end Weyl
