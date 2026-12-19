module
public import TwoTermWeylLawLean.R9Ivrii.SlopeField
import Mathlib.Tactic.Ring

/-! ## A pencil through any transverse marking, with all individual jets fixed -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {G : Graph n} {e : Axes n} {a : Fin n → R n}

theorem pencil_coordinate (hf : Full p u) (hu : u ⬝ᵥ u = 1) (hg : G.Incident p)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hb : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = a i * u (e none)) (i : Fin n) :
    ∃ w, variation w p = 0 ∧ ∀ j, vary w (a j) = (Pi.single i 1 : Fin n → R n) j := by
  let b := e (some i)
  let t := u (e none)
  let Y : V n := t • (Pi.single b 1 - u b • u)
  have hy : u ⬝ᵥ Y = 0 := by
    rw [show Y = _ • _ from rfl,dotProduct_smul,dotProduct_sub,dotProduct_single_one,
      dotProduct_smul,hu,smul_eq_mul (u b),mul_one,sub_self,smul_zero]
  obtain ⟨w,hp,hv⟩ := lift_motion hf hu hg ht (X := 0) (dotProduct_zero _) hy
  refine ⟨w,hp,fun j => ?_⟩
  have h0 : t ≠ 0 := fun he => hb ((congrArg constantCoeff he).trans (map_zero _))
  have he := congrArg (vary w) (ha j)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at he
  have hd (k : Axis n) : vary w (u k) = t * ((Pi.single b 1 : V n) k - u b * u k) := congrFun hv k
  have hnone : e none ≠ b := by simp [b]
  have hj : (Pi.single b 1 : V n) (e (some j)) = (Pi.single i 1 : Fin n → R n) j := by
    simp [Pi.single_apply,b]
  rw [hd,hd,Pi.single_eq_of_ne hnone,hj,ha j] at he
  apply mul_left_cancel₀ h0
  change t * ((Pi.single i 1 : Fin n → R n) j - u b * (a j * t)) = a j * (t * (0 - u b * t)) +
    t * vary w (a j) at he
  rw [eq_sub_of_add_eq' he.symm]
  ring

theorem variation_jet_zero {w : Weights n} (hg : G.Incident p)
    (hp : variation w p = 0) (is : List (Fin n)) : vary w (G.jet p is) = 0 := by
  apply vary_subst_fixed (Graph.admissible hg)
  intro j
  rw [Graph.arg,map_sub,vary_const,sub_zero]
  exact congrFun hp _

variable (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]

theorem pencil_constants (hf : Full p u) (hu : u ⬝ᵥ u = 1) (hg : G.Incident p)
    (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hb : constantCoeff (u (e none)) ≠ 0)
    (ha : ∀ i, u (e (some i)) = a i * u (e none)) :
    let ι := algebraMap (R n) L
    ∃ K : Subfield L, AlgebraicIndependent K (ι ∘ a) ∧
      (∀ r : ℝ, ι (C r) ∈ K) ∧ (∀ j, ι (p j) ∈ K) ∧ (∀ is, ι (G.jet p is) ∈ K) := by
  let _ : IsDomain (R n) := NoZeroDivisors.to_isDomain _
  let ι := algebraMap (R n) L
  choose w hp hw using pencil_coordinate hf hu hg ht hb ha
  choose D hd using fun i => fraction_variation L (vary (w i))
  refine ⟨stationary D, stationary_independent D ?_,?_,?_,?_⟩
  · intro i j
    change D i (ι (a j)) = _
    rw [hd i,hw i]
    by_cases h : j = i
    · rw [h,Pi.single_eq_same,Pi.single_eq_same,map_one]
    · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]
  · intro r i
    rw [hd i,vary_const,map_zero]
  · intro j i
    rw [hd i,show vary (w i) (p j) = 0 from congrFun (hp i) j,map_zero]
  · intro is i
    rw [hd i,variation_jet_zero hg (hp i),map_zero]

end Ivrii.Formal
