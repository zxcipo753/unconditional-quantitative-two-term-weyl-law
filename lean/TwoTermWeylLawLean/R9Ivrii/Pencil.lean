module
public import TwoTermWeylLawLean.R9Ivrii.Constancy
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! ## Varying a formal ray at fixed position, §§1.1–1.4

An invertible Jacobian at the center is already invertible over the
series ring. Thus velocities of slopes and intercepts may be prescribed
as series, not just at the reference ray. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal
variable {n q : ℕ} {P : Path n} {u p : V n}

abbrev Weights (n : ℕ) := Vars n → R n
def vary (w : Weights n) : Derivation ℝ (R n) (R n) :=
  ∑ j, w j • pderiv j

theorem vary_apply (w : Weights n) (f : R n) :
    vary w f = ∑ j, w j * pderiv j f := by
  change ((vary w : Derivation ℝ (R n) (R n)) : R n →ₗ[ℝ] R n) f = _
  unfold vary
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

def variation (w : Weights n) (v : V n) : V n := fun i => vary w (v i)

theorem variation_sum_diff (w : Weights n) (v : V n) :
    variation w v = ∑ j, w j • diff j v := by
  funext i
  simp only [variation, vary_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diff]

theorem variation_add (w : Weights n) (x y : V n) :
    variation w (x + y) = variation w x + variation w y := by
  funext j
  exact map_add _ _ _

theorem variation_smul (w : Weights n) (s : R n) (v : V n) :
    variation w (s • v) = s • variation w v + vary w s • v := by
  funext j
  simp only [variation, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz]
  rw [mul_comm (v j)]

theorem vary_const (w : Weights n) (r : ℝ) : vary w (C r) = 0 := by
  simp only [vary_apply, pderiv_C, mul_zero, Finset.sum_const_zero]

theorem variation_rotate (w : Weights n) (g : Motion n) (v : V n) :
    variation w (g.rotate v) = g.rotate (variation w v) := by
  funext i
  simp only [variation, Motion.rotate, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
    Derivation.leibniz, vary_const, smul_eq_mul, mul_zero, add_zero]

theorem variation_shift (w : Weights n) (g : Motion n) : variation w g.shift = 0 := by
  funext i
  exact vary_const w _

theorem variation_tangent {G : Graph n} (h : G.Incident p) (w : Weights n) :
    G.normal p ⬝ᵥ variation w p = 0 := by
  rw [variation_sum_diff, dotProduct_sum]
  simp only [dotProduct_smul, Graph.normal_diff h, smul_zero, Finset.sum_const_zero]

theorem prescribe (c : Vars n → R n)
    (h : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0)
    (v : Vars n → R n) : ∃ w : Weights n, ∀ i, vary w (c i) = v i := by
  let A : Matrix (Vars n) (Vars n) (R n) := Matrix.of fun i j => pderiv j (c i)
  have ha : IsUnit A.det := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, RingHom.map_det]
    exact h
  let w := A⁻¹.mulVec v
  have hw : A.mulVec w = v := by
    unfold w
    rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv ha, Matrix.one_mulVec]
  refine ⟨w, fun i => ?_⟩
  rw [vary_apply]
  exact (dotProduct_comm w (A i)).trans (congrFun hw i)

theorem Full.shift (h : Full p u) (t : R n) : Full (p + t • u) u := by
  obtain ⟨e, c, hb, hc, hd⟩ := h
  refine ⟨e, c, hb, fun i => ⟨(hc i).1, ?_⟩, hd⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hc i).2, (hc i).1]
  ring

/-- A pencil variation has nonzero direction variation. Its anchor may
slide only along the original line. -/
theorem Full.pencil (hn : 1 ≤ n) (h : Full p u) :
    ∃ w : Weights n, variation w u ≠ 0 ∧ ∃ a b : R n,
      a ≠ 0 ∧ a • variation w p = b • u := by
  obtain ⟨e, c, hb, hc, hd⟩ := h
  have hu : u (e none) ≠ 0 := by
    intro he
    exact hb (by rw [he, map_zero])
  obtain ⟨w, hw⟩ := prescribe c hd (Sum.elim (fun _ => 1) (fun _ => -p (e none)))
  have ha (i : Fin n) : vary w (c (.inl i)) = 1 := hw _
  have ht (i : Fin n) : vary w (c (.inr i)) = -p (e none) := hw _
  refine ⟨w, ?_, u (e none), vary w (p (e none)), hu, ?_⟩
  · intro hz
    let i : Fin n := ⟨0, hn⟩
    have hz' (j : Axis n) : vary w (u j) = 0 := congrFun hz j
    have he := congrArg (vary w) (hc i).1
    rw [hz', Derivation.leibniz, ha, hz', smul_zero, zero_add, smul_eq_mul, mul_one] at he
    exact hu he.symm
  · funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    cases i with
    | none => exact mul_comm _ _
    | some i =>
      simp only [Pi.smul_apply, variation, smul_eq_mul, (hc i).2, (hc i).1,
        map_add, Derivation.leibniz, ht, ha]
      ring

theorem first_pencil (hn : 1 ≤ n) (h : Valid q P) (hq : 0 < q) :
    ∃ w : Weights n, variation w (P.u 0) ≠ 0 ∧ variation w (P.p 1) = 0 := by
  have hf : Full (P.p 1) (P.u 0) := by
    rw [h.line 0 hq]
    exact h.full.shift _
  obtain ⟨w, hw, a, b, ha, he⟩ := hf.pencil hn
  refine ⟨w, hw, ?_⟩
  let N := (P.graph 0).normal (P.p 1)
  have ht : N ⬝ᵥ variation w (P.p 1) = 0 := variation_tangent (h.incidence 0 hq) w
  have hu : N ⬝ᵥ P.u 0 ≠ 0 := by
    rw [dotProduct_comm]
    intro hz
    exact h.transverse 0 hq (by rw [hz, map_zero])
  have eq := congrArg (fun v => N ⬝ᵥ v) he
  simp only [dotProduct_smul, ht, mul_zero, smul_eq_mul] at eq
  have hb := (mul_eq_zero.mp eq.symm).resolve_right hu
  rw [hb, zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left ha

end Ivrii.Formal
