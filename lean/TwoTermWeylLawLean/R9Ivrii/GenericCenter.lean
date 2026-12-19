module
public import TwoTermWeylLawLean.R9Ivrii.ArcVariable

/-! ## A generic point of the isotropic divisor in every positive slope dimension -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {A K : Type} [Field K] [Algebra ℝ K]

def fill (r : Fin n) (v : Others r → A) (x : A) (i : Fin n) :=
  if h : i = r then x else v ⟨i,h⟩

@[simp] theorem fill_self (r : Fin n) (v : Others r → A) (x : A) : fill r v x r = x := by
  simp [fill]

@[simp] theorem fill_rest (r : Fin n) (v : Others r → A) (x : A) (i : Others r) :
    fill r v x i.val = v i := by simp [fill,i.2]

theorem generic_center [IsAlgClosed K] (r : Fin n) {u : Others r ⊕ Fin n → K}
    (hu : AlgebraicIndependent ℝ u) : ∃ a b : Fin n → K, Generic a b := by
  let v := fun j => u (.inl j)
  let b := fun j => u (.inr j)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 + ∑ j, v j ^ 2)) (by decide : 0 < 2)
  let a := fill r v x
  refine ⟨a,b,generic_of_short (r := r) ?_ ?_⟩
  · rw [cone,split r]
    simp only [a,fill_self,fill_rest,hx]
    ring
  · have he : short r a b = u := by
      funext j
      cases j <;> simp [short,others,a,v,b]
    rwa [he]

theorem exists_center (hn : 1 ≤ n) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (_ : CharZero K) (_ : IsAlgClosed K)
      (a b : Fin n → K), Generic a b := by
  let r : Fin n := ⟨0,hn⟩
  obtain ⟨K,hK,hc,ha,φ,u,hu⟩ := ambient_extension ℝ (Others r ⊕ Fin n)
  let _ := φ.toAlgebra
  obtain ⟨a,b,h⟩ := generic_center r (independent_along φ hu)
  exact ⟨K,hK,φ.toAlgebra,hc,ha,a,b,h⟩

end Ivrii.Formal.NullArc
