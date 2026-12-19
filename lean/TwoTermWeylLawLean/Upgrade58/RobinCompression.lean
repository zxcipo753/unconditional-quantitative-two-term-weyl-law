module

public import TwoTermWeylLawLean.Upgrade58.RobinBands

@[expose] public section
noncomputable section

open Set
open scoped ComplexInnerProductSpace

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
namespace Compression

variable {Y B : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] {n m : ℕ}

/-- The ambient Hilbert spaces can both be infinite dimensional. -/
def active (g : Fin n → Y) (f : Fin m → Y) := Submodule.span ℂ (range g ∪ range f)

instance finite (g : Fin n → Y) (f : Fin m → Y) :
    FiniteDimensional ℂ (active g f) :=
  FiniteDimensional.span_of_finite _ ((finite_range g).union (finite_range f))

def left (g : Fin n → Y) (f : Fin m → Y) (i : Fin n) : active g f :=
  ⟨g i,Submodule.subset_span (Or.inl (mem_range_self i))⟩

def right (g : Fin n → Y) (f : Fin m → Y) (j : Fin m) : active g f :=
  ⟨f j,Submodule.subset_span (Or.inr (mem_range_self j))⟩

variable {g : Fin n → Y} {f : Fin m → Y} {R : ℝ}
  {s : Fin n → ℝ} {ν : Fin m → ℝ}

def band (Γ : Y →ₗ[ℂ] B) (T : B →L[ℂ] B) (hg : Orthonormal ℂ g) (hf : Orthonormal ℂ f)
    (hs : ∀ i, R < s i) (hν : ∀ j, ν j ≤ R^2)
    (he : ∀ i j, (((s i)^2 - ν j : ℝ) : ℂ) * ⟪g i,f j⟫ = -⟪Γ (g i),T (Γ (f j))⟫) :
    SeparatedBandData (active g f) (active (Γ ∘ g) (Γ ∘ f)) R := by
  let K := active (Γ ∘ g) (Γ ∘ f)
  let P := K.orthogonalProjectionOnto
  let γ := P.toLinearMap.comp (Γ.comp (active g f).subtype)
  let A := P.toLinearMap.comp (T.toLinearMap.comp K.subtype)
  have hl (i) : γ (left g f i) = left (Γ ∘ g) (Γ ∘ f) i :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (left (Γ ∘ g) (Γ ∘ f) i)
  have hr (j) : γ (right g f j) = right (Γ ∘ g) (Γ ∘ f) j :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (right (Γ ∘ g) (Γ ∘ f) j)
  refine ⟨n,m,left g f,right g f,?_,?_,s,ν,hs,hν,γ,A,‖T‖,norm_nonneg _,?_,?_⟩
  · exact ⟨hg.1,fun i j hij => hg.2 hij⟩
  · exact ⟨hf.1,fun i j hij => hf.2 hij⟩
  · exact fun y => (K.norm_orthogonalProjectionOnto_apply_le (T y.val)).trans (T.le_opNorm _)
  · intro i j
    rw [hl,hr]
    change _ = -⟪left (Γ ∘ g) (Γ ∘ f) i,K.orthogonalProjectionOnto (T (Γ (f j)))⟫
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact he i j

def block (g : Fin n → Y) (f : Fin m → Y) : active g f →ₗ[ℂ] active g f :=
  ∑ i, ∑ j, ⟪g i,f j⟫ •
    ((LinearMap.toSpanSingleton ℂ (active g f) (left g f i)).comp
      (innerSL ℂ (right g f j)).toLinearMap)

theorem near (Γ : Y →ₗ[ℂ] B) (T : B →L[ℂ] B) (hg : Orthonormal ℂ g) (hf : Orthonormal ℂ f)
    {v : ℝ} (hR : 0 < R) (hv : 0 < v)
    (hs : ∀ i, R + v ≤ s i) (hν : ∀ j, ν j ≤ R^2)
    (he : ∀ i j, (((s i)^2 - ν j : ℝ) : ℂ) * ⟪g i,f j⟫ = -⟪Γ (g i),T (Γ (f j))⟫) :
    traceNorm (block g f) ≤ ‖T‖ * (Real.sqrt (∑ i, ‖Γ (g i)‖ ^ 2) *
      Real.sqrt (∑ j, ‖Γ (f j)‖ ^ 2)) / (2 * R * v) := by
  let D := band Γ T hg hf (fun i => lt_of_lt_of_le (lt_add_of_pos_right _ hv) (hs i)) hν he
  have h := near_band_traceNorm_bound hR hv D hs
  let K := active (Γ ∘ g) (Γ ∘ f)
  have hl (i) : ‖D.Γ (D.g i)‖ = ‖Γ (g i)‖ :=
    K.norm_orthogonalProjectionOnto_apply (left (Γ ∘ g) (Γ ∘ f) i).property
  have hr (j) : ‖D.Γ (D.f j)‖ = ‖Γ (f j)‖ :=
    K.norm_orthogonalProjectionOnto_apply (right (Γ ∘ g) (Γ ∘ f) j).property
  simp_rw [hl,hr] at h
  exact h

theorem far (Γ : Y →ₗ[ℂ] B) (T : B →L[ℂ] B) (hg : Orthonormal ℂ g) (hf : Orthonormal ℂ f)
    {v C : ℝ} (hR : 0 < R) (hv : 0 < v) (hc : 0 ≤ C)
    (hs : ∀ i, R + v ≤ s i) (hν : ∀ j, ν j ≤ R^2)
    (he : ∀ i j, (((s i)^2 - ν j : ℝ) : ℂ) * ⟪g i,f j⟫ = -⟪Γ (g i),T (Γ (f j))⟫)
    (ht : ∀ a : Fin n → ℂ,
      ‖∑ i, a i • Γ (g i)‖ ≤ C * Real.sqrt v * Real.sqrt (∑ i, ‖a i‖ ^ 2)) :
    traceNorm (block g f) ≤ ‖T‖ * C * Real.sqrt (m:ℝ) *
      Real.sqrt (∑ j, ‖Γ (f j)‖ ^ 2) * v ^ (-(3:ℝ) / 2) := by
  let D := band Γ T hg hf (fun i => lt_of_lt_of_le (lt_add_of_pos_right _ hv) (hs i)) hν he
  let K := active (Γ ∘ g) (Γ ∘ f)
  have htr (a : Fin D.n₀ → ℂ) :
      ‖D.Γ (∑ i, a i • D.g i)‖ ≤ C * Real.sqrt v * Real.sqrt (∑ i, ‖a i‖ ^ 2) := by
    have h : D.Γ (∑ i, a i • D.g i) = K.orthogonalProjectionOnto (∑ i, a i • Γ (g i)) := by
      simp only [map_sum,map_smul]
      rfl
    rw [h]
    exact (K.norm_orthogonalProjectionOnto_apply_le _).trans (ht a)
  have h := far_band_traceNorm_bound hR hv hc D hs htr
  have hr (j) : ‖D.Γ (D.f j)‖ = ‖Γ (f j)‖ :=
    K.norm_orthogonalProjectionOnto_apply (right (Γ ∘ g) (Γ ∘ f) j).property
  simp_rw [hr] at h
  exact h

end Compression
end Weyl.Upgrade58.NonlocalRobinTraceNorm
