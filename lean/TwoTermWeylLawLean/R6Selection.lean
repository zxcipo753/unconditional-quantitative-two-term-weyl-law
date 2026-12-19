module
public import TwoTermWeylLawLean.R6Leading

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem extend {n : ℕ} {v : Fin n → E} (h : Orthonormal ℂ v)
    {x : E} (hx : ‖x‖ = 1) (ho : x ∈ (Submodule.span ℂ (range v))ᗮ) :
    Orthonormal ℂ (Fin.cons x v : Fin (n+1) → E) := by
  have hv (i) : ⟪v i,x⟫ = 0 := (Submodule.span ℂ (range v)).inner_right_of_mem_orthogonal
    (Submodule.subset_span (mem_range_self i)) ho
  have hw (i) : ⟪x,v i⟫ = 0 := by rw [← inner_conj_symm,hv,map_zero]
  apply orthonormal_iff_ite.mpr
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [hv,hw,inner_self_eq_norm_sq_to_K,hx,orthonormal_iff_ite.mp h,Ne.symm (Fin.succ_ne_zero _)]

/-- Repeatedly take an orthogonal unit vector in the bad set.
The remaining subspace meets the unit sphere only in good directions. -/
theorem selection [FiniteDimensional ℂ E] (P : E → Prop) :
    ∃ (n : ℕ) (v : Fin n → E), Orthonormal ℂ v ∧ (∀ i, ¬ P (v i)) ∧
      ∀ x ∈ (Submodule.span ℂ (range v))ᗮ, ‖x‖ = 1 → P x := by
  classical
  let A := {n : ℕ | ∃ v : Fin n → E, Orthonormal ℂ v ∧ ∀ i, ¬ P (v i)}
  have hb : BddAbove A := by
    refine ⟨finrank ℂ E,?_⟩
    rintro n ⟨v,hv,_⟩
    simpa using hv.linearIndependent.fintype_card_le_finrank
  have ha : A.Nonempty := by
    refine ⟨0,Fin.elim0,orthonormal_iff_ite.mpr fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨v,hv,he⟩ := Nat.sSup_mem ha hb
  refine ⟨_,v,hv,he,fun x hx hn => ?_⟩
  by_contra hp
  have hi : sSup A + 1 ∈ A := by
    refine ⟨Fin.cons x v,extend hv hn hx,?_⟩
    intro i
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using hp
    · rename_i j; simpa only [Fin.cons_succ] using he j
  exact (Nat.lt_succ_self _).not_ge (le_csSup hb hi)

theorem select_rank [FiniteDimensional ℂ E] (P : E → Prop) (r : ℝ)
    (h : ∀ (n : ℕ) (v : Fin n → E), Orthonormal ℂ v → (∀ i, ¬ P (v i)) → (n:ℝ) ≤ r) :
    ∃ W : Submodule ℂ E, (finrank ℂ E : ℝ) - r ≤ finrank ℂ W ∧
      ∀ x ∈ W, ‖x‖ = 1 → P x := by
  obtain ⟨n,v,hv,he,hh⟩ := selection P
  let U := Submodule.span ℂ (range v)
  refine ⟨Uᗮ,?_,hh⟩
  have hr : finrank ℂ U = n := by
    rw [show U = Submodule.span ℂ (range v) from rfl,finrank_span_eq_card hv.linearIndependent,
      Fintype.card_fin]
  rw [← U.finrank_add_finrank_orthogonal,hr,Nat.cast_add]
  linarith [h n v hv he]

end Weyl.Packets
