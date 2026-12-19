module
public import TwoTermWeylLawLean.R9Ivrii.NullDivision
public import TwoTermWeylLawLean.R9Ivrii.ScaledIsotropic

/-! ## The leading form on a generic null direction

The leading coefficient of the line restriction vanishes at this
direction exactly when the squared Euclidean norm divides the top form.
This criterion is independent of the chosen frame. -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K : Type} [Field K] [Algebra ℝ K]
    {z : Axis n → K} {e : Axes n} {a b : Fin n → K}

theorem radial_eval {d : ℕ} (v : Fin d → K) : aeval v (radial d) = v ⬝ᵥ v := by
  simp [radial,dotProduct,pow_two]

theorem radial_kernel (hn : 1 ≤ n) (hi : AlgebraicIndependent ℝ (side e z))
    (hz : z ⬝ᵥ z = 0) (P : MvPolynomial (Axis n) ℝ) (hp : aeval z P = 0) :
    radial (n+1) ∣ P := by
  obtain ⟨W,U,V,he⟩ := radial_division e P
  have hx : z (e none) ^ 2 + aeval (side e z) (radial n) = 0 := by
    rw [← radial_eval,radial_split e,map_add,map_pow,aeval_X,extendSide,aeval_rename] at hz
    exact hz
  have hv : aeval (side e z) U + aeval (side e z) V * z (e none) = 0 := by
    rw [he,map_add,map_add,map_mul,map_mul,radial_eval,hz,zero_mul,zero_add,
      extendSide,aeval_rename,aeval_rename,aeval_X] at hp
    exact hp
  have ht : U ^ 2 + V ^ 2 * radial n = 0 := by
    apply algebraicIndependent_iff.mp hi
    rw [map_add,map_mul,map_pow,map_pow]
    linear_combination (aeval (side e z) U - aeval (side e z) V * z (e none)) * hv +
      aeval (side e z) V ^ 2 * hx
  obtain ⟨rfl,rfl⟩ := radial_real hn U V ht
  exact ⟨W,by simpa using he⟩

def NonCircular (P : MvPolynomial (Axis n) ℝ) : Prop :=
  ¬ radial (n+1) ∣ topForm P

theorem Generic.top_criterion (h : Generic a b) (hn : 1 ≤ n)
    (e : Axes n) (P : MvPolynomial (Axis n) ℝ) :
    aeval (vector e a) (topForm P) ≠ 0 ↔ NonCircular P := by
  constructor
  · rintro ht ⟨W,hW⟩
    apply ht
    rw [hW,map_mul,radial_eval,square_vector,h.null,zero_mul]
  · intro hp hz
    let r : Fin n := ⟨0,hn⟩
    obtain ⟨f,hf⟩ := h.scaled_free e r
    apply hp
    apply radial_kernel hn hf
    · rw [smul_dotProduct,dotProduct_smul,square_vector,h.null,smul_zero,smul_zero]
    · rw [top_scale,hz,mul_zero]

end Ivrii.Formal.NullArc
