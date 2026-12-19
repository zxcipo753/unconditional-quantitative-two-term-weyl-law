module

public import TwoTermWeylLawLean.Cutoffs

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics Metric
open scoped RealInnerProductSpace ContDiff Topology ENNReal ComplexConjugate

namespace Weyl

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
  {u v : Field d} {a b : ℝ}

theorem pair_swap (Ω : Set (V d)) (f g : Func d) : conj (pair Ω f g) = pair Ω g f := by
  simp only [pair, ← integral_conj, map_mul, starRingEnd_self_apply]
  simp only [mul_comm]

/-- The real Robin term is Hermitian as well. No boundary regularity
or ordering of the eigenvalues is required in this step. -/
theorem mode_orthogonal (hu : ScalarMode Ω D σ a u) (hv : ScalarMode Ω D σ b v)
    (hne : a ≠ b) : pair Ω u.f v.f = 0 := by
  have h := congrArg (fun z : ℂ => conj z) (hv.2.2 u hu.1)
  simp only [map_add, map_sum, pair_swap, ← integral_conj, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply] at h
  have he : (a : ℂ) * pair Ω u.f v.f = (b : ℂ) * pair Ω u.f v.f := by
    rw [← hu.2.2 v hv.1, ← h]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by dsimp; ring)
  have hn : (a : ℂ) - (b : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  exact (mul_eq_zero.mp (show ((a : ℂ) - (b : ℂ)) * pair Ω u.f v.f = 0 by
    rw [sub_mul, he, sub_self])).resolve_left hn

def expansion (S : Spectrum d) (F : Finset ℕ) (z : ℕ → ℂ) : Func d :=
  fun x => ∑ i ∈ F, z i * (S.φ i).f x

theorem expansion_lp (h : BasisFor Ω D σ S) (F : Finset ℕ) (z : ℕ → ℂ) :
    MemLp (expansion S F z) 2 (dx Ω) :=
  memLp_finsetSum F (fun i _ => (h.1 i).1.1.1.const_mul (z i))

theorem pair_expansion (h : BasisFor Ω D σ S) (F : Finset ℕ) (z : ℕ → ℂ)
    {g : Func d} (hg : MemLp g 2 (dx Ω)) :
    pair Ω (expansion S F z) g = ∑ i ∈ F, z i * pair Ω (S.φ i).f g := by
  unfold pair expansion
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  · intro i _
    exact ((h.1 i).1.1.1.integrable_mul hg.star).const_mul _

def coeff (Ω : Set (V d)) (S : Spectrum d) (u : Field d) (i : ℕ) : ℂ :=
  pair Ω u.f (S.φ i).f

theorem mode_expansion_ae (h : BasisFor Ω D σ S) (hu : ScalarMode Ω D σ a u)
    (F : Finset ℕ) (hF : ∀ j, S.μ j = a → j ∈ F) :
    u.f =ᵐ[dx Ω] expansion S F (coeff Ω S u) := by
  let z := coeff Ω S u
  have hproj := expansion_lp h F z
  have hv : ∀ j, pair Ω (u.f - expansion S F z) (S.φ j).f = 0 := by
    intro j
    have hi := (h.1 j).1.1.1
    have hdiff : pair Ω (u.f - expansion S F z) (S.φ j).f =
        pair Ω u.f (S.φ j).f - pair Ω (expansion S F z) (S.φ j).f := by
      simp only [pair,Pi.sub_apply,sub_mul]
      exact integral_sub (hu.1.1.1.integrable_mul hi.star) (hproj.integrable_mul hi.star)
    rw [hdiff,pair_expansion h F z hi]
    simp only [h.2.1,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split
    · exact sub_self _
    · rename_i hn
      rw [sub_zero]
      exact mode_orthogonal hu (h.1 j) (fun he => hn (hF j he.symm))
  filter_upwards [h.2.2.1 _ (hu.1.1.1.sub hproj) hv] with x hx
  exact sub_eq_zero.mp hx

theorem mode_expansion (ho : IsOpen Ω) (h : BasisFor Ω D σ S) (hu : ScalarMode Ω D σ a u)
    (F : Finset ℕ) (hF : ∀ j, S.μ j = a → j ∈ F) :
    EqOn u.f (expansion S F (coeff Ω S u)) Ω := by
  apply Measure.eqOn_of_ae_eq (mode_expansion_ae h hu F hF) hu.2.1.continuousOn
  · exact continuousOn_finsetSum F (fun i _ =>
      continuousOn_const.mul (h.1 i).2.1.continuousOn)
  · rw [ho.interior_eq]
    exact subset_closure

theorem mode_parseval (h : BasisFor Ω D σ S) (hu : ScalarMode Ω D σ a u)
    (F : Finset ℕ) (hF : ∀ j, S.μ j = a → j ∈ F) :
    (∑ i ∈ F, ‖coeff Ω S u i‖ ^ 2) = mass Ω u.f := by
  have he := mode_expansion_ae h hu F hF
  have h₁ : pair Ω (expansion S F (coeff Ω S u)) u.f = pair Ω u.f u.f := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [pair_expansion h F _ hu.1.1.1] at h₁
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, mass, ← integral_complex_ofReal]
  convert h₁ using 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← pair_swap, coeff, Complex.mul_conj, Complex.sq_norm]
  · simp only [pair,Complex.mul_conj,Complex.sq_norm]

theorem mode_bound (ho : IsOpen Ω) (h : BasisFor Ω D σ S) (hu : ScalarMode Ω D σ a u)
    (F : Finset ℕ) (hF : ∀ j, S.μ j = a → j ∈ F) {x : V d} (hx : x ∈ Ω) :
    ‖u.f x‖ ^ 2 ≤ mass Ω u.f * ∑ i ∈ F, ‖(S.φ i).f x‖ ^ 2 := by
  rw [← mode_parseval h hu F hF, mode_expansion ho h hu F hF hx]
  unfold expansion
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Any normalized eigenfunction gives a lower bound for the jump, even
if the basis mixes the radial mode with other modes at the same frequency. -/
theorem mode_jump (ho : IsOpen Ω) (h : BasisFor Ω D σ S) {t : ℝ}
    (hu : ScalarMode Ω D σ (t^2) u) (hm : mass Ω u.f = 1) {x : V d} (hx : x ∈ Ω) :
    ‖u.f x‖ ^ 2 ≤ diagonal S .closed t x - diagonal S .strict t x := by
  let A := finite_below h .closed t
  let B := finite_below h .strict t
  have hsub : B.toFinset ⊆ A.toFinset := by
    intro i hi
    apply A.mem_toFinset.mpr
    exact le_of_lt (show S.μ i < t^2 from B.mem_toFinset.mp hi)
  have hF : ∀ j, S.μ j = t^2 → j ∈ A.toFinset \ B.toFinset := by
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨A.mem_toFinset.mpr hj.le,?_⟩
    intro hj'
    exact hj.not_lt (B.mem_toFinset.mp hj')
  rw [diagonal_finite .closed t x A,diagonal_finite .strict t x B,
    ← Finset.sum_sdiff_eq_sub hsub]
  simpa only [hm, one_mul] using mode_bound ho h hu _ hF hx

namespace Ball

def U := ball (0 : V 3) 1

theorem center_of_modes (hs : ∃ S, BasisFor U (frontier U) 0 S)
    (hm : ∀ k : ℕ, 1 ≤ k → ∃ u, ScalarMode U (frontier U) 0 (freq k ^ 2) u ∧
      mass U u.f = 1 ∧ ‖u.f 0‖ ^ 2 = freq k ^ 2 / (2 * Real.pi)) :
    CenterE := by
  refine ⟨hs, ?_⟩
  intro S hS
  apply failure_of_jump hS
  intro k hk
  obtain ⟨u,hu,hm',he⟩ := hm k hk
  rw [← he]
  exact mode_jump isOpen_ball hS hu hm' (mem_ball_self one_pos)

end Ball

end Weyl

