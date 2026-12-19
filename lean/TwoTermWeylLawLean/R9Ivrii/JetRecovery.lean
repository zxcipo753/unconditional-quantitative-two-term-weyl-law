module
public import TwoTermWeylLawLean.R9Ivrii.LinearDescent
public import TwoTermWeylLawLean.R9Ivrii.FieldLines

/-! ## Recovering the entire individual jet from a marked point, §1.4

Horizontal contact velocities have full rank over the ambient field.
Descent of the linear system then places each higher derivative in the
original differential field. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n : ℕ} {p u : V n} {G : Graph n} {W : Vars n → Weights n}

theorem Graph.vary_jet (hg : G.Incident p) (w : Weights n) (is : List (Fin n)) :
    vary w (G.jet p is) = ∑ i, vary w (p (G.axes (some i))) * G.jet p (i :: is) := by
  let f := is.foldr (fun i t => pderiv i t) G.height
  change vary w (subst (G.arg p) f) = _
  rw [vary_apply]
  simp_rw [subst_partial (Graph.admissible hg),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [vary_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [arg,map_sub,pderiv_C,sub_zero,mul_left_comm,mul_comm (subst _ _)]
  rfl

theorem contact_velocity (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hW : TotalFrame W) (j : Fin n) :
    ∃ b : Weights n, ∀ k : Fin n,
      ∑ i, b i * vary (W i) (p (G.axes (some k))) = if k = j then 1 else 0 := by
  let i := G.axes (some j)
  let N := G.normal p
  let X : V n := Pi.single i 1 - N i • Pi.single (G.axes none) 1
  have hx : N ⬝ᵥ X = 0 := by
    rw [show X = _ - _ from rfl,dotProduct_sub,dotProduct_single_one,
      dotProduct_smul,dotProduct_single_one,smul_eq_mul]
    simp [N,Graph.normal]
  obtain ⟨w,hw,_⟩ := lift_motion hf hu hg ht hx (Y := 0) (dotProduct_zero _)
  obtain ⟨b,hb⟩ := hW w
  refine ⟨b,fun k => ?_⟩
  rw [← hb,show vary w (p (G.axes (some k))) = X (G.axes (some k)) from congrFun hw _]
  simp [X,i,Pi.single_apply]

variable {L : Type} [Field L] {ι : R n →+* L} {D : Vars n → Derivation ℤ L L}
    {F : Subfield L}

theorem recover_jets (hf : Full p u) (hu : u ⬝ᵥ u = 1)
    (hg : G.Incident p) (ht : constantCoeff (u ⬝ᵥ G.normal p) ≠ 0)
    (hW : TotalFrame W) (hD : ∀ i f, D i (ι f) = ι (vary (W i) f))
    (hF : DiffClosed D F) (hp : CoordsIn ι F p) (is : List (Fin n)) : ι (G.jet p is) ∈ F := by
  induction is with
  | nil =>
    change ι (subst (G.arg p) G.height) ∈ F
    rw [← hg.2]
    exact hp _
  | cons j is ih =>
    let A := fun i (k : Fin n) => ι (vary (W i) (p (G.axes (some k))))
    let x := fun k => ι (G.jet p (k :: is))
    apply linear_descent (A := A) (u := x) _ _ _ j
    · intro i k
      unfold A
      rw [← hD]
      exact hF i _ (hp _)
    · intro i
      have hh := hF i _ ih
      rw [hD,Graph.vary_jet hg,map_sum] at hh
      simp only [map_mul] at hh
      exact hh
    · intro k
      obtain ⟨b,hb⟩ := contact_velocity hf hu hg ht hW k
      refine ⟨ι ∘ b,fun r => ?_⟩
      simpa only [A,Function.comp_apply,map_sum,map_mul,apply_ite ι,map_one,map_zero]
        using congrArg ι (hb r)

end Ivrii.Formal
