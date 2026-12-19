module

public import TwoTermWeylLawLean.Upgrade58.RobinModes
public import TwoTermWeylLawLean.Upgrade58.RobinCompression

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal ComplexInnerProductSpace

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d n m : ℕ} {Ω D : Set (V d)} {T : Operator Ω}

def fieldL2 {u : Field d} (h : H1 Ω u) : Space Ω := h.1.toLp u.f

theorem field_inner {u v : Field d} (hu : H1 Ω u) (hv : H1 Ω v) :
    ⟪fieldL2 hu,fieldL2 hv⟫ = pair Ω v.f u.f := by
  rw [inner_pair]
  exact pair_congr hv.1.coeFn_toLp hu.1.coeFn_toLp

theorem field_orthonormal {u : Fin n → Field d} (h : ∀ i, H1 Ω (u i))
    (he : ∀ i j, pair Ω (u i).f (u j).f = if i = j then 1 else 0) :
    Orthonormal ℂ (fun i => fieldL2 (h i)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [field_inner,he]
  simp only [eq_comm]

/-- Near and far trace norm estimates on the actual L² spans of the two
families of weak modes, for a general bounded operator on the boundary.
The far estimate uses only the reference trace inequality. -/
theorem separated_modes (hΩ : Domain Ω)
    {g : Fin n → Field d} {f : Fin m → Field d} {s : Fin n → ℝ} {ν : Fin m → ℝ}
    (hg : ∀ i, ScalarMode Ω D 0 (s i ^ 2) (g i)) (hf : ∀ j, Mode Ω D T (ν j) (f j))
    (ho : ∀ i j, pair Ω (g i).f (g j).f = if i = j then 1 else 0)
    (ho' : ∀ i j, pair Ω (f i).f (f j).f = if i = j then 1 else 0)
    {R v : ℝ} (hR : 0 < R) (hv : 0 < v) (hs : ∀ i, R + v ≤ s i)
    (hν : ∀ j, ν j ≤ R^2) :
    let X := fun i => fieldL2 (hg i).1.1
    let Y := fun j => fieldL2 (hf j).choose.1
    let a := fun i => traceY (hg i).1.1
    let b := fun j => traceY (hf j).choose.1
    traceNorm (Compression.block X Y) ≤ ‖T‖ * (Real.sqrt (∑ i, ‖a i‖ ^ 2) *
      Real.sqrt (∑ j, ‖b j‖ ^ 2)) / (2 * R * v) ∧
    ∀ C : ℝ, 0 ≤ C → (∀ z : Fin n → ℂ,
      ‖∑ i, z i • a i‖ ≤ C * Real.sqrt v * Real.sqrt (∑ i, ‖z i‖ ^ 2)) →
      traceNorm (Compression.block X Y) ≤ ‖T‖ * C * Real.sqrt (m:ℝ) *
        Real.sqrt (∑ j, ‖b j‖ ^ 2) * v ^ (-(3:ℝ) / 2) := by
  obtain ⟨Γ,hΓ⟩ := trace_linear hΩ
  let X := fun i => fieldL2 (hg i).1.1
  let Y := fun j => fieldL2 (hf j).choose.1
  have hx : Orthonormal ℂ X := field_orthonormal _ ho
  have hy : Orthonormal ℂ Y := field_orthonormal _ ho'
  have ha (i) : Γ (X i) = traceY (hg i).1.1 := hΓ _ (hg i).1.1
  have hb (j) : Γ (Y j) = traceY (hf j).choose.1 := hΓ _ (hf j).choose.1
  have he (i j) : (((s i)^2 - ν j : ℝ) : ℂ) * ⟪X i,Y j⟫ = -⟪Γ (X i),T (Γ (Y j))⟫ := by
    rw [ha,hb]
    unfold X Y
    rw [field_inner]
    exact (cross_identity (hg i) (hf j)).choose_spec
  constructor
  · have hh := Compression.near Γ T hx hy hR hv hs hν he
    simp_rw [ha,hb] at hh
    exact hh
  · intro C hc ht
    have hh := Compression.far Γ T hx hy hR hv hc hs hν he
    simp_rw [ha,hb] at hh
    exact hh ht

theorem bounded_robin_modes {σ : V d → ℝ} (hD : MeasurableSet D)
    (hσ : MemLp σ ⊤ (area Ω)) :
    ∃ T : Operator Ω, T.IsSymmetric ∧ ‖T‖ ≤ lpNorm σ ⊤ (area Ω) ∧
      ∀ ν u, ScalarMode Ω D σ ν u → Mode Ω D T ν u := by
  obtain ⟨T,hT,ht,he⟩ := multiplier hσ
  exact ⟨T,hT,ht,fun _ _ hu => mode_of_multiplier hD he hu⟩

end Weyl.Upgrade58.NonlocalRobinTraceNorm
