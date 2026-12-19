module
public import TwoTermWeylLawLean.R8WallCapacity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

/-- A fixed collar multiplier can carry only O(mass(k) t^d)
independent low-gradient states with a positive fraction of their
mass in the collar. The constant is independent of the multiplier. -/
theorem wall_rank (hΩ : Domain Ω) {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : Func d, ContDiff ℝ ∞ k → (∀ x, ‖k x‖ ≤ 1) →
      ∀ᶠ t : ℝ in atTop, ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
        (L : E →ₗ[ℂ] Func d), (∀ z, ContDiff ℝ ∞ (L z)) →
        (∀ z, z ≠ 0 → 0 < mass Ω (L z) ∧
          energy Ω 1 (L z) ≤ A*t^2 * mass Ω (L z) ∧ ε * mass Ω (L z) ≤ mass Ω (k * L z)) →
        (finrank ℂ E : ℝ) ≤ B * mass Ω k * t^d := by
  let D := (2*A+2*d)/ε
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨C,H,hc,hh,hl⟩ := trim_layer hΩ hd
  have ha := coefficient_pos d
  let B := C*(2*a d*(√(2*C*H/ε))^d)/ε
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,fun k hk hn => ?_⟩
  filter_upwards [hl,scaled_gradient (H:=A) hΩ hk hn,eventually_gt_atTop 0] with t ht hg hp
  intro E _ _ _ L hs hv
  obtain ⟨z,hz,ho⟩ := mass_basis hΩ L hs (fun x hx => (hv x hx).1)
  let u := fun i => L (z i)
  have hu (i) : ContDiff ℝ ∞ (u i) := hs _
  have hm (i) : mass Ω (u i) = 1 := by
    rw [← Clamped.mass_eq (ambient_ae hΩ (hu i)),ho.1 i,one_pow]
  obtain ⟨j,hj,hjn,hjz,hj'⟩ := ht
  have ht' (i) : ε ≤ C * mass Ω ((j*k)*u i) ∧ energy Ω 1 ((j*k)*u i) ≤ H*t^2 := by
    obtain ⟨_,h₁,h₂⟩ := hv _ (hz i)
    have h₃ := hg _ (hu i) h₁
    change ε * mass Ω (u i) ≤ mass Ω (k * u i) at h₂
    rw [hm,mul_one] at h₂ h₃
    have h₄ : energy Ω 1 (k*u i) ≤ D*t^2 * mass Ω (k*u i) := by
      refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ D*t^2)))
      unfold D
      exact le_of_eq (by field_simp)
    obtain ⟨h₅,h₆⟩ := hj' _ (hk.mul (hu i)) h₄
    rw [mul_assoc]
    refine ⟨h₂.trans h₅,h₆.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (mass_contraction hΩ hk hn (hu i))
      (show 0 ≤ H*t^2 by positivity)).trans_eq (by rw [hm,mul_one])
  refine (column_count hΩ hu ho (hj.mul hk) (by intro y hy; simp [hjz y hy])
    hc hh he hp (fun i => (ht' i).1) (fun i => (ht' i).2)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mass_contraction hΩ hj hjn hk)
    hB.le) (by positivity)

end Weyl.Packets
