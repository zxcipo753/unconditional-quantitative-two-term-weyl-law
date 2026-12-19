module

public import TwoTermWeylLawLean.TraceGraph
public import TwoTermWeylLawLean.Powers

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal ComplexConjugate

namespace Weyl

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

variable {F : Type} [AddCommGroup F] [Module ℂ F] {P : F → Prop} {M Q U W : F → ℝ}

theorem dimensions_antitone (h : ∀ u, P u → Q u ≤ U u) (c : Cut) (E : ℝ) :
    dimensions P M U c E ⊆ dimensions P M Q c E := by
  rintro n ⟨u,hu⟩
  refine ⟨u,fun z hz => ?_⟩
  obtain ⟨ha,hp,he⟩ := hu z hz
  refine ⟨ha,hp,?_⟩
  cases c
  · exact (h _ ha).trans he
  · exact (h _ ha).trans_lt he

theorem variational_sandwich {m : ℕ} {A B : ℝ}
    (hQ : Variational Ω P M Q m A B) (hW : Variational Ω P M W m A B)
    (h : ∀ u, P u → Q u ≤ U u ∧ U u ≤ W u) : Variational Ω P M U m A B := by
  intro c
  have h₁ (E : ℝ) : dimensions P M U c E ⊆ dimensions P M Q c E :=
    dimensions_antitone (fun u hu => (h u hu).1) c E
  have h₂ (E : ℝ) : dimensions P M W c E ⊆ dimensions P M U c E :=
    dimensions_antitone (fun u hu => (h u hu).2) c E
  have hb (E : ℝ) := ((hQ c).1 E).mono (h₁ E)
  refine ⟨hb,law_sandwich (hW c).2 (hQ c).2 (Eventually.of_forall fun t => ?_)⟩
  exact ⟨Nat.cast_le.mpr (csSup_le_csSup' (hb _) (h₂ _)),
    Nat.cast_le.mpr (csSup_le_csSup' ((hQ c).1 _) (h₁ _))⟩

namespace Slip

def wallMass (u : VectorField d) (y : V d) := ∑ i, ‖(u.entry i).tr y‖^2

def constantEnergy (Ω : Set (V d)) (μ r : ℝ) (u : VectorField d) :=
  2 * μ * strain Ω u + r * ∫ y, wallMass u y ∂area Ω

theorem boundary_estimate (K : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → Fin d → ℝ)
    (hb : ∀ i j, ‖K i j‖ ≤ b i j) (z : Fin d → ℂ) :
    |(∑ i, ∑ j, K i j * z j * conj (z i)).re| ≤
      (∑ i, ∑ j, b i j) * ∑ i, ‖z i‖^2 := by
  let q := ∑ i, ‖z i‖^2
  have hq (j) : ‖z j‖^2 ≤ q :=
    Finset.single_le_sum (f := fun i => ‖z i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_assoc]
  exact mul_le_mul (hb i j) (show ‖z j‖ * ‖z i‖ ≤ q by
    nlinarith [hq i,hq j,sq_nonneg (‖z i‖ - ‖z j‖)]) (by positivity)
      ((norm_nonneg _).trans (hb i j))

theorem slip_bounds {K : Friction d} (hK : HermitianTangential Ω K) (μ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : VectorField d, mixed Ω .neumann u →
      constantEnergy Ω μ (-C) u ≤ slipEnergy Ω μ K u ∧
      slipEnergy Ω μ K u ≤ constantEnergy Ω μ C u := by
  let b := fun i j => lpNorm (fun y => K y i j) ⊤ (area Ω)
  let C := ∑ i, ∑ j, b i j
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  refine ⟨C,hc,fun u hu => ?_⟩
  have hm : Integrable (wallMass u) (area Ω) := by
    refine integrable_finsetSum _ fun i _ => ?_
    exact MemLp.integrable_norm_pow (p := 2) (by simpa using (hu.1 i).2.1) (by decide)
  have hb : ∀ᵐ y ∂area Ω, ∀ i j, ‖K y i j‖ ≤ b i j := by
    simp only [ae_all_iff]
    exact fun i j => ae_le_lpNorm_exponent_top (hK.1 i j)
  let f := fun y => (∑ i, ∑ j, K y i j * (u.entry j).tr y * conj ((u.entry i).tr y)).re
  have he : |∫ y, f y ∂area Ω| ≤ C * ∫ y, wallMass u y ∂area Ω := by
    rw [← Real.norm_eq_abs,← integral_const_mul]
    apply norm_integral_le_of_norm_le (hm.const_mul C)
    filter_upwards [hb] with y hy
    rw [Real.norm_eq_abs]
    exact boundary_estimate (K y) b hy (fun i => (u.entry i).tr y)
  unfold slipEnergy constantEnergy
  rw [neg_mul]
  exact ⟨add_le_add_right (abs_le.mp he).1 _,add_le_add_right (abs_le.mp he).2 _⟩

end Slip
end Weyl
