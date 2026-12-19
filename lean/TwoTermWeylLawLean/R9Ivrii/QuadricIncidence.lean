module
public import TwoTermWeylLawLean.R9Ivrii.PrefixKernel
import Mathlib.Tactic.Ring

/-! ## Formal incidence on a quadric forces equality of tangent planes

The series parametrizing a transverse hit has all tangent variations
by fullness. Thus a vanishing quadratic polynomial already determines
the tangent at every regular mark. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {Q : Quadric n} {e : Axes n}

theorem vary_real (w : Weights n) (a : ℝ) : vary w (algebraMap ℝ (R n) a) = 0 := by
  rw [← c_eq_algebraMap,vary_const]

theorem Quadric.vary_value (Q : Quadric n) (w : Weights n) (r : Coord n → R n) :
    vary w (Q.value r) = Q.gradient r ⬝ᵥ (fun j => vary w (r j)) := by
  rw [Q.gradient_dot,value,map_add]
  congr 1
  · simp only [form,map_sum,Derivation.leibniz,smul_eq_mul,vary_real,mul_zero,add_zero,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [lin,map_sum,Derivation.leibniz,smul_eq_mul,vary_real,mul_zero,add_zero]

theorem tangent_proportional {N M : V n} {k : Axis n} (hk : N k = 1) (hm : M ≠ 0)
    (ht : ∀ X : V n, N ⬝ᵥ X = 0 → M ⬝ᵥ X = 0) :
    ∃ a : R n, a ≠ 0 ∧ ∀ j, M j = a * N j := by
  have he (j : Axis n) : M j = M k * N j := by
    let X : V n := Pi.single j 1 - N j • Pi.single k 1
    have hx : N ⬝ᵥ X = 0 := by
      simp only [X,dotProduct_sub,dotProduct_single_one,dotProduct_smul,smul_eq_mul,hk,
        mul_one,sub_self]
    have hh := ht _ hx
    rw [show X = _ - _ from rfl,dotProduct_sub,dotProduct_single_one,dotProduct_smul,
      dotProduct_single_one,smul_eq_mul,mul_comm (N j)] at hh
    exact sub_eq_zero.mp hh
  refine ⟨M k,fun hz => hm ?_,he⟩
  funext j
  exact (he j).trans (by rw [hz,zero_mul]; rfl)

theorem quadric_incidence {i : ℕ} (h : Valid q P) (hi : i < q)
    (hz : Q.value (Q.rel e (P.p (i+1))) = 0)
    (hg : Q.gradient (Q.rel e (P.p (i+1))) ≠ 0) :
    Q.At e (P.p (i+1)) ((P.graph i).normal (P.p (i+1))) := by
  let p := P.p (i+1)
  let G := P.graph i
  let N := G.normal p
  let M : V n := Q.gradient (Q.rel e p) ∘ e.symm
  have hk : N (G.axes none) = 1 := by simp [N,Graph.normal]
  have hm : M ≠ 0 := by
    intro he
    apply hg
    funext j
    simpa only [M,p,Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply]
      using congrFun he (e j)
  have hf : Full p (P.u i) := by
    unfold p
    rw [h.line i hi]
    exact (h.full_at i hi.le).shift _
  have ht : ∀ X : V n, N ⬝ᵥ X = 0 → M ⬝ᵥ X = 0 := by
    intro X hx
    obtain ⟨w,hw,_⟩ := lift_motion hf (h.unit i hi.le) (h.incidence i hi)
      (h.transverse i hi) hx (Y := 0) (dotProduct_zero _)
    have hd := congrArg (vary w) hz
    rw [Q.vary_value,map_zero] at hd
    rw [← hw,dotProduct,← Equiv.sum_comp e]
    simpa only [M,p,Function.comp_apply,Equiv.symm_apply_apply,dotProduct,Quadric.rel,
      map_sub,vary_real,sub_zero,variation] using hd
  obtain ⟨a,ha,he⟩ := tangent_proportional hk hm ht
  refine ⟨hz,a,ha,fun j => ?_⟩
  simpa only [M,Function.comp_apply,Equiv.symm_apply_apply] using he (e j)

end Ivrii.Formal
