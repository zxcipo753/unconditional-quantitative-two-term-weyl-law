module
public import TwoTermWeylLawLean.R9Ivrii.TriReturn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! ## Sharp uniform orders for two and three reflections in all dimensions -/

public section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d : ℕ}

theorem TriOn.not_detected_one {g : E d → ℝ} {a b c : E d} (h : TriOn g a b c) :
    ¬Detected (bentBall g) 3 (triState a b) 1 := by
  rintro ⟨_,U,p,x,hp,hx,he,_,_,hne⟩
  have hg : TriGerm g a b c p x := by
    refine ⟨h,(hp.1.2.1.contDiffAt (hp.1.1.mem_nhds hx)).differentiableAt (by simp),?_,he⟩
    obtain ⟨V,_,hV⟩ := hp.2
    filter_upwards [hp.1.1.mem_nhds hx] with y hy
    exact (show p y ∈ sectionSpace (bentBall g) ∩ V from hV ▸ mem_image_of_mem p hy).1
  apply hne
  apply norm_eq_zero.mp
  rw [norm_iteratedFDeriv_one,hg.derivative,norm_zero]

theorem sharp_three (hd : 2 ≤ d) :
    ∃ Ω : Set (E d), Domain ∞ Ω ∧ ∃ z ∈ fixed Ω 3, ExactOrder Ω 3 z 2 := by
  obtain ⟨a,b,c,hab⟩ := equi_exists hd
  have h : TriOn (triCubic a b c) a b c := ⟨hab,rfl⟩
  have hΩ := h.smooth.bent_domain
  obtain ⟨k,hk,hk'⟩ := bounds_three hd _ hΩ _ h.periodic
  have hl : ∀ j : ℕ, Detected (bentBall (triCubic a b c)) 3 (triState a b) j → 2 ≤ j := by
    intro j hj
    have hp := hj.1
    by_contra hc
    obtain rfl : j = 1 := by omega
    exact h.not_detected_one hj
  obtain rfl : k = 2 := le_antisymm hk (hl k hk')
  exact ⟨_,hΩ,_,h.periodic,hk',fun j hj => hl j hj⟩

theorem optimal_three (hd : 2 ≤ d) : Optimal d 3 2 := by
  obtain ⟨Ω,h,z,hz,he⟩ := sharp_three hd
  refine ⟨⟨by decide,bounds_three hd⟩,?_⟩
  intro j hj
  obtain ⟨k,hk,hk'⟩ := hj.2 Ω h z hz
  exact (he.2 hk').trans hk

theorem short_optimal (hd : 2 ≤ d) : Optimal d 2 1 ∧ Optimal d 3 2 :=
  ⟨optimal_two hd,optimal_three hd⟩

end Ivrii
