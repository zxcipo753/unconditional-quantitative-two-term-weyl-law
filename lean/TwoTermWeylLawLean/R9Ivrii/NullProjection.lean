module
public import TwoTermWeylLawLean.R9Ivrii.PhaseReality
public import TwoTermWeylLawLean.R9Ivrii.GenericEmbedding

/-! ## Linear projection parallel to an isotropic line -/

@[expose] public section
noncomputable section
open Set
namespace Ivrii.Formal

variable {n : ℕ} {L M : Type} [Field L] [Field M]

abbrev ResidualAxes (a b : Axis n) := {k : Axis n // k ≠ a ∧ k ≠ b}

def lightFront (z : M) (a b : Axis n) (x : Axis n → M) :
    Unit ⊕ ResidualAxes a b → M :=
  Sum.elim (fun _ => x b - z * x a) (fun k => x k.val)

theorem axis_horizontal {e : Axes n} {k : Axis n} (hk : k ≠ e none) :
    ∃ i, k = e (some i) := by
  obtain ⟨j,rfl⟩ := e.surjective k
  cases j with
  | none => exact (hk rfl).elim
  | some i => exact ⟨i,rfl⟩

theorem rest_independent [CharZero M]
    {D : Fin n → Derivation ℤ M M} {e : Axes n} {x : Axis n → M} {F : Subfield M}
    (hf : F ≤ stationary D)
    (hh : ∀ i j, D i (x (e (some j))) = (Pi.single i 1 : Fin n → M) j)
    {a b : Axis n} (hv : e none = a ∨ e none = b) :
    AlgebraicIndependent F (fun k : ResidualAxes a b => x k.val) := by
  let y := fun j => x (e (some j))
  have hy : AlgebraicIndependent (stationary D) y := stationary_independent D hh
  have hy' : AlgebraicIndependent F y := (monomial_independence F y).mpr
    (subfield_independent hf ((monomial_independence _ _).mp hy))
  have he (k : ResidualAxes a b) : k.val ≠ e none := by
    rcases hv with h|h
    · rw [h]; exact k.2.1
    · rw [h]; exact k.2.2
  choose u hu using fun k => axis_horizontal (he k)
  have hi : Function.Injective u := by
    intro i j h
    exact Subtype.ext (by rw [hu i,hu j,h])
  have he' : (fun k : ResidualAxes a b => x k.val) = y ∘ u := by
    funext k
    rw [hu k]; rfl
  rw [he']
  exact hy'.comp u hi

theorem front_independent [CharZero M] {F : Subfield M} {a b : Axis n}
    {x : Axis n → M} {z : M}
    (h : AlgebraicIndependent F (fun k : ResidualAxes a b => x k.val))
    (d : Derivation ℤ M M) (hf : ∀ y ∈ F, d y = 0)
    (hk : ∀ k : ResidualAxes a b, d (x k.val) = 0)
    (hu : d (x b - z * x a) ≠ 0) :
    AlgebraicIndependent F (lightFront z a b x) := by
  rw [lightFront,AlgebraicIndependent.sumElim_iff]
  refine ⟨h,?_⟩
  rw [algebraicIndependent_unique_type_iff]
  intro ht
  apply hu
  have hl : generated F (range fun k : ResidualAxes a b => x k.val) ≤
      stationary (fun _ : Unit => d) := by
    apply generated_le
    · exact fun y hy _ => hf y hy
    rintro _ ⟨k,rfl⟩ _
    exact hk k
  exact algebraic_is_constant (algebraic_adjoin_iff.mp ht) d (fun y => hl y.2 ())

end Ivrii.Formal
