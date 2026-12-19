module

public import TwoTermWeylLawLean.Upgrade58.WeakGrid

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}

def unitMass (d : ℕ) := volume.real (ball (0 : V d) 1) * (directions d).real univ

theorem ball_mass (hΩ : Domain Ω) (x : V d) {a : ℝ} (ha : 0 < a) :
    (liouville Ω).real (ball x a ×ˢ univ) ≤ a^d * unitMass d := by
  have hd := hΩ.1
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have : IsFiniteMeasure (directions d) := by unfold directions; infer_instance
  have hdim : Module.finrank ℝ (V d) = d := finrank_euclideanSpace_fin
  have h := Measure.restrict_le_self (μ := volume) (s := Ω) (ball x a)
  rw [measureReal_def,liouville,Measure.prod_prod,ENNReal.toReal_mul]
  refine (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono (show volume (ball x a) < ⊤ from measure_ball_lt_top).ne h)
      ENNReal.toReal_nonneg).trans_eq ?_
  rw [Measure.addHaar_ball volume x ha.le,hdim,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),mul_assoc]
  rfl

theorem weak_cover_mass (hΩ : Domain Ω) (L N : ℕ) (hN : 0 < N) (δ : ℝ)
    (F : Finset (V d)) (hc : ∀ y ∈ frontier Ω, ‖gradient (wallValue G) y‖ ≤ δ →
      ∃ x ∈ F, dist y x ≤ 1 / (N:ℝ)) :
    (liouville Ω).real (weakHits Ω G L δ) ≤
      ((L:ℝ)*N+1) * (F.card * ((2/(N:ℝ))^d * unitMass d)) := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  let U := ⋃ x ∈ F, ball x (2/(N:ℝ))
  have hu : MeasurableSet U := (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet
  refine (hit_grid hΩ L N hN δ U hu ?_).trans ?_
  · intro y hy hg z hz
    obtain ⟨x,hx,h⟩ := hc y hy hg
    refine mem_iUnion₂.mpr ⟨x,hx,mem_ball.mpr ?_⟩
    refine (dist_triangle z y x).trans_lt ((add_lt_add_of_lt_of_le (mem_ball.mp hz) h).trans_eq ?_)
    rw [← add_div,one_add_one_eq_two]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : U ×ˢ (univ : Set (Dir d)) = ⋃ x ∈ F, ball x (2/(N:ℝ)) ×ˢ univ := by
    ext z
    simp [U]
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := F) fun x _ => ball_mass hΩ x (by positivity : 0 < 2/(N:ℝ)))

/-- A static covering condition of codimension two in the ambient
space suffices even if the wall is not convex or its equation is singular.
The centers need not be on the wall or on the singular set. -/
theorem weakLoss_of_cover (hΩ : Domain Ω) {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ᶠ L : ℕ in atTop, ∃ F : Finset (V d),
      (F.card:ℝ) ≤ C * ((L:ℝ)^2)^(d-2) ∧
      ∀ y ∈ frontier Ω, ‖gradient (wallValue G) y‖ ≤ ((L:ℝ)^k)⁻¹ →
        ∃ x ∈ F, dist y x ≤ 1 / ((L:ℝ)^2)) : WeakLoss Ω G := by
  have hd := hΩ.1
  have hu : 0 ≤ unitMass d := mul_nonneg measureReal_nonneg measureReal_nonneg
  refine ⟨k,2 * C * 2^d * unitMass d,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with L h hL
  obtain ⟨F,hF,h⟩ := h
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hp : 0 < (L:ℝ) := by linarith
  have h' := weak_cover_mass (G := G) hΩ L (L^2) (by positivity) ((L:ℝ)^k)⁻¹ F
    (by simpa only [Nat.cast_pow] using h)
  rw [Nat.cast_pow] at h'
  have h₁ : (L:ℝ)*L^2+1 ≤ 2*L^3 := by linarith [one_le_pow₀ hl (n := 3)]
  refine h'.trans ((mul_le_mul h₁ (mul_le_mul_of_nonneg_right hF (by positivity))
    (by positivity) (by positivity)).trans_eq ?_)
  rw [div_pow,show ((L:ℝ)^2)^d = ((L:ℝ)^2)^(d-2) * ((L:ℝ)^2)^2 by
    rw [← pow_add,Nat.sub_add_cancel hd]]
  field_simp

end Weyl.Upgrade58
