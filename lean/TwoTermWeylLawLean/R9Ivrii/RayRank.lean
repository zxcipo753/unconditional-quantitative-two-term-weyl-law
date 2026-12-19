module
public import TwoTermWeylLawLean.R9Ivrii.CentralVariation
import Mathlib.Tactic.Ring

/-! ## Recovering a full formal ray chart at a transverse mark -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {G : Graph n} {w : Weights n}
    {e : Axes n} {c : Vars n → R n}

theorem center_zero_of_parallel {X Y N : Axis n → ℝ}
    (he : Y (e none) ≠ 0) (hn : N ⬝ᵥ Y ≠ 0) (hx : N ⬝ᵥ X = 0)
    (h : ∀ i : Fin n, X (e (some i)) * Y (e none) = X (e none) * Y (e (some i))) :
    X = 0 := by
  have hp : Y (e none) • X = X (e none) • Y := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | none => exact mul_comm _ _
    | some i => exact (mul_comm _ _).trans (h i)
  have hh := congrArg (fun v => N ⬝ᵥ v) hp
  simp only [dotProduct_smul,smul_eq_mul,hx,mul_zero] at hh
  rw [(mul_eq_zero.mp hh.symm).resolve_right hn,zero_smul] at hp
  exact (smul_eq_zero.mp hp).resolve_left he

theorem central_coords_zero (hg : G.Incident p) (hu : u ⬝ᵥ u = 1)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (he : constantCoeff (u (e none)) ≠ 0)
    (hc : ∀ i : Fin n, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none))
    (hw : ∀ i, constantCoeff (vary w (c i)) = 0) :
    centerVec (variation w p) = 0 ∧ centerVec (variation w u) = 0 := by
  have hn : centerVec (G.normal p) ⬝ᵥ centerVec u ≠ 0 := by
    rwa [dotProduct_comm,← center_dot]
  have hz : centerVec (G.normal p) ⬝ᵥ centerVec (variation w p) = 0 := by
    rw [← center_dot,variation_tangent hg,map_zero]
  have hv : centerVec u ⬝ᵥ centerVec u ≠ 0 := by rw [← center_dot,hu,map_one]; exact one_ne_zero
  have h0 : centerVec u ⬝ᵥ centerVec (variation w u) = 0 := by
    rw [← center_dot,variation_unit hu,map_zero]
  constructor
  · apply center_zero_of_parallel (e := e) he hn hz
    intro i
    simp only [centerVec,variation,(hc i).1,(hc i).2,Derivation.leibniz,smul_eq_mul,map_add,
      map_mul,hw,mul_zero,add_zero,zero_add]
    ring
  · apply center_zero_of_parallel (e := e) he hv h0
    intro i
    simp only [centerVec,variation,(hc i).1,Derivation.leibniz,smul_eq_mul,map_mul,map_add,
      hw,mul_zero,add_zero]
    ring

theorem choose_formal_axes (hu : u ⬝ᵥ u = 1) : ∃ e : Axes n, constantCoeff (u (e none)) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, constantCoeff (u i) ≠ 0 := by
    by_contra! hh
    have he := congrArg constantCoeff hu
    simp only [dotProduct,map_sum,map_mul,hh,mul_zero,Finset.sum_const_zero,map_one] at he
    exact zero_ne_one he
  let e : Axes n := Fintype.equivOfCardEq (by simp [Axis])
  exact ⟨e.trans (Equiv.swap (e none) i),by simpa only [Equiv.trans_apply,Equiv.swap_apply_left] using hi⟩

theorem full_of_contact_kernel (hg : G.Incident p) (hu : u ⬝ᵥ u = 1)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hk : ∀ w : Weights n, centerVec (variation w p) = 0 →
      centerVec (variation w u) = 0 → centerVec w = 0) : Full p u := by
  obtain ⟨e,he⟩ := choose_formal_axes hu
  let a := fun i : Fin n => u (e (some i)) * (u (e none))⁻¹
  let b := fun i : Fin n => p (e (some i)) - a i * p (e none)
  let c : Vars n → R n := Sum.elim a b
  have hc : ∀ i, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none) := by
    intro i
    refine ⟨?_,(sub_add_cancel _ _).symm⟩
    change _ = u (e (some i)) * (u (e none))⁻¹ * u (e none)
    rw [mul_assoc,MvPowerSeries.inv_mul_cancel _ he,mul_one]
  refine ⟨e,c,he,hc,(centralMatrix_nonsingular (c := c)).mpr ?_⟩
  intro w hw
  exact (central_coords_zero hg hu ht he hc hw).elim (hk w)

end Ivrii.Formal
