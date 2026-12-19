module
public import TwoTermWeylLawLean.Upgrade58.UnitWindow
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet Real Asymptotics

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Module

variable {H X Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {J : H →L[ℂ] X} {u v : ℕ → H}

/-- Only trial vectors perpendicular to the comparison space contribute to the
excess dimension. Their boundary costs can be summed in any reference band. -/
theorem defect_rank (hv : Orthonormal ℂ (fun i => J (v i)))
    (g : ℕ → X) {w : ℕ → X} (hw : Orthonormal ℂ w)
    (y : ℕ → Y) (I L F : Finset ℕ) {δ N : ℝ} (hd : 0 ≤ δ) (hn : 0 ≤ N)
    (h : ∀ x, x = truncation J v I x → ‖J x‖ = 1 →
      (∀ i ∈ L, ⟪g i,J x⟫ = 0) →
      δ ≤ N * ‖∑ i ∈ F, ⟪w i,J x⟫ • y i‖^2) :
    δ * ((I.card:ℝ) - L.card) ≤ N * ∑ i ∈ F, ‖y i‖^2 := by
  classical
  let f := fun i : I => J (v i)
  have hf : Orthonormal ℂ f := hv.comp Subtype.val Subtype.val_injective
  let V := Submodule.span ℂ (range f)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range f)
  have fix (x : X) (hx : x ∈ V) : projector f x = x := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact projector_fixes hf i
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | smul a x _ hx => rw [map_smul,hx]
  let A : V →ₗ[ℂ] (↥L → ℂ) := LinearMap.pi fun i =>
    (innerSL ℂ (g i)).toLinearMap.comp V.subtype
  let W := LinearMap.ker A
  have hr : I.card ≤ L.card + finrank ℂ W := by
    have he := A.finrank_range_add_finrank_ker
    have hV : finrank ℂ V = I.card := by
      rw [show V = Submodule.span ℂ (range f) from rfl,finrank_span_eq_card hf.linearIndependent,
        Fintype.card_coe]
    have ha := Submodule.finrank_le (LinearMap.range A)
    rw [finrank_pi,Fintype.card_coe] at ha
    rw [← hV,← he]; exact Nat.add_le_add_right ha _
  let b := stdOrthonormalBasis ℂ W
  let z := fun i => ((b i).val : X)
  have hz : Orthonormal ℂ z := orthonormal_iff_ite.mpr fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have hle (i) : δ ≤ N * ‖∑ k ∈ F, ⟪w k,z i⟫ • y k‖^2 := by
    let x := ∑ k ∈ I, ⟪J (v k),z i⟫ • v k
    have he : J x = z i := by
      refine Eq.trans ?_ (fix (z i) (b i).val.property)
      rw [projector_apply]
      unfold x
      rw [map_sum,← Finset.sum_coe_sort]
      simp only [map_smul,f]
    have hc (k) (hk : k ∈ L) : ⟪g k,z i⟫ = 0 :=
      congrFun (LinearMap.mem_ker.mp (b i).property) ⟨k,hk⟩
    simpa only [he] using h x (by rw [truncation,he]) (by rw [he]; exact hz.1 i)
      (by rw [he]; exact hc)
  have hsum := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)).trans
    (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (vector_bessel hw hz F _ y) hn :
      (∑ i, N * ‖∑ k ∈ F, ⟪w k,z i⟫ • y k‖^2) ≤ N * ∑ k ∈ F, ‖y k‖^2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm _ δ] at hsum
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (by exact_mod_cast hr)) hd).trans hsum

end Weyl.Upgrade58.NonlocalRobinTraceNorm
