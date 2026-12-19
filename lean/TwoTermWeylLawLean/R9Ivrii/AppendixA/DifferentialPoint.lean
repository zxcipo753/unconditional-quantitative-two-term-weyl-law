module
public import TwoTermWeylLawLean.R9Ivrii.AppendixA.DifferentialTaylor

/-! # Real Taylor solutions from finite type points on the ambient field -/
@[expose] public section
noncomputable section
open Set MvPowerSeries
namespace Ivrii.AppendixA.Diff
variable {σ ι A : Type} [CommRing A] {D : σ → Derivation ℤ A A}

open Transfer

def FinitePoints (F : Type) [Field F] : Prop :=
  ∀ s : Set F, s.Finite → Nonempty (Subring.closure s →+* ℝ)

theorem hyperreal_points : FinitePoints ℝ* := by
  intro s hs
  have _ : Algebra.FiniteType ℤ (Subring.closure s) :=
    (Algebra.FiniteType.adjoin_of_finite (R := ℤ) hs).equiv
      (Subring.closureEquivAdjoinInt _).symm
  obtain ⟨f,_⟩ := lift_finite_type (Subring.closure s).subtype
  exact ⟨f 0⟩

theorem restrict_deriv (B : Subring A) (d : Derivation ℤ A A) (h : ∀ x ∈ B, d x ∈ B) :
    ∃ δ : Derivation ℤ B B, ∀ x : B, (δ x : A) = d x := by
  let f : B →ₗ[ℤ] A := d.toLinearMap.comp B.subtype.toAddMonoidHom.toIntLinearMap
  let g : B →ₗ[ℤ] B := f.codRestrict B.toAddSubgroup.toIntSubmodule fun x => h _ x.2
  exact ⟨Derivation.mk' g (fun x y => Subtype.ext (d.leibniz x.val y.val)),fun _ => rfl⟩

variable [Fintype σ]

structure TaylorPoint (D : σ → Derivation ℤ A A) (B : Subring A) where
  map : B →+* MvPowerSeries σ ℝ
  closed : ∀ i, ∀ x ∈ B, D i x ∈ B
  deriv : ∀ i (x : B), pderiv i (map x) = map ⟨D i x,closed i x x.2⟩

theorem Commutes.point (h : Commutes D) {B : Subring A}
    (hb : ∀ i, ∀ x ∈ B, D i x ∈ B) (φ : B →+* ℝ) :
    ∃ t : TaylorPoint D B, ∀ x : B, constantCoeff (t.map x) = φ x := by
  choose d hd using fun i => restrict_deriv B (D i) (hb i)
  have hc : Commutes d := by
    intro i j x
    apply Subtype.ext
    simp only [hd,h i j]
  refine ⟨⟨taylor φ hc,hb,?_⟩,taylor_at φ hc⟩
  intro i x
  rw [taylor_partial]
  exact congrArg _ (Subtype.ext (hd i x))

variable {F : Type} [Field F] [CharZero F] {d : σ → Derivation ℤ F F}

theorem Commutes.specialize [LinearOrder σ] [Finite ι] [LinearOrder ι] (h : Commutes d)
    (hp : FinitePoints F) (g : ι → F) : Nonempty (TaylorPoint d (algebra d g)) := by
  obtain ⟨k,_,S,hs⟩ := (h.prolongs g).finite_separants 0
  obtain ⟨φ⟩ := hp (low (entries d g) k ∪ (fun x => x⁻¹) '' S)
    (((finite_low k).image _).union (hs.finite.image _))
  obtain ⟨ψ,_⟩ := hs.extend φ
  obtain ⟨t,_⟩ := h.point (B := algebra d g) (fun i _ hx => h.closed g i hx) ψ
  exact ⟨t⟩

theorem Commutes.finite_point (h : Commutes d) (hp : FinitePoints F) {s : Set F}
    (hs : s.Finite) : ∃ B : Subring F, s ⊆ B ∧ Nonempty (TaylorPoint d B) := by
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let _ : Fintype s := hs.fintype
  let _ : LinearOrder s := LinearOrder.lift' (Fintype.equivFin s) (Fintype.equivFin s).injective
  let g : s → F := Subtype.val
  exact ⟨algebra d g,fun x hx => generator_mem g ⟨x,hx⟩,h.specialize hp g⟩

end Ivrii.AppendixA.Diff
