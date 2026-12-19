module
public import TwoTermWeylLawLean.Upgrade58.SpatialLoss
@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Upgrade58
open Real Impact
variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d}
variable {G : MvPolynomial (Fin d) ℝ} {o : Bool}

/-- A single prescribed precision per integer size; the estimate is
uniform in the number of reflections. -/
def IntegerBoxes (Ω : Set (V d)) (G : MvPolynomial (Fin d) ℝ) (o : Bool) : Prop :=
  ∃ B : ℝ, 2 ≤ B ∧ ∀ q n : ℕ, 1 ≤ q → B^q ≤ (n:ℝ) →
    (liouville Ω).real (pathBox G q n ((n:ℝ)^(-(B^q) : ℝ)) o) ≤ (n:ℝ)⁻¹

theorem pathBox_mono {H K ε δ : ℝ} {q : ℕ}
    (hH : 0 < H) (hk : H ≤ K) (he : 0 ≤ ε) (hd : ε ≤ δ) :
    pathBox G q H ε o ⊆ pathBox G q K δ o := by
  have hi := one_div_le_one_div_of_le hH hk
  simp only [one_div] at hi
  rintro z ⟨P,u,t,hp,hu,hf,hc,hr,hs⟩
  refine ⟨P,u,t,hp,hu,fun i h => ?_,fun i h j => (hc i h j).trans hk,fun i h => ?_,
    hs.trans (pow_le_pow_left₀ he hd _)⟩
  · obtain ⟨a,b,c,e⟩ := hf i h
    exact ⟨a,b,hi.trans c,e.trans hk⟩
  · obtain ⟨a,b,c⟩ := hr i h
    exact ⟨a,hi.trans b,c⟩

theorem PathVolume.integer {o : Bool} (h : PathVolume Ω G o) : IntegerBoxes Ω G o := by
  obtain ⟨B,A,m,hb,ha,h⟩ := h
  let C := max A (max 2 (B*((m:ℝ)+3)))
  have ha' : A ≤ C := le_max_left _ _
  have hc : 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hm : B*((m:ℝ)+3) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hb' : 0 < B := by linarith
  have hc' : 0 < C := by linarith
  refine ⟨C,hc,fun q n hq hn => ?_⟩
  have hq' : (q:ℝ) ≤ (n:ℝ) := by
    have h₂ : q < 2^q := Nat.lt_two_pow_self
    exact (show (q:ℝ) ≤ 2^q by exact_mod_cast h₂.le).trans
      ((pow_le_pow_left₀ (by norm_num) hc q).trans hn)
  have hcn : C ≤ (n:ℝ) :=
    (show C ≤ C^q by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ C) hq).trans hn
  have h₂ : 2 ≤ (n:ℝ) := hc.trans hcn
  have hn' : 0 < (n:ℝ) := by linarith
  have he : B^q*((m:ℝ)+3) ≤ C^q := by
    have hl := pow_le_pow_left₀ (by positivity) hm q
    rw [mul_pow] at hl
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hl
    simpa using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 ≤ (m:ℝ)+3) hq
  have hf : B^q ≤ (n:ℝ) := (pow_le_pow_left₀ hb'.le
    (by nlinarith [mul_nonneg hb'.le (Nat.cast_nonneg (α := ℝ) m)] : B ≤ C) q).trans hn
  refine (h q hq n _ hq' h₂ (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp; positivity))).trans ?_
  have hx : ((n:ℝ)^(-(C^q) : ℝ))^((B^q)⁻¹:ℝ) ≤ ((n:ℝ)^(m+3))⁻¹ := by
    rw [← Real.rpow_mul hn'.le,← Real.rpow_natCast (n:ℝ) (m+3),← Real.rpow_neg hn'.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    rw [neg_mul,neg_le_neg_iff,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    push_cast
    rwa [mul_comm]
  calc
    _ ≤ (n:ℝ) * ((n:ℝ) * (n:ℝ)^m * ((n:ℝ)^(m+3))⁻¹) := by
      have := ha'.trans hcn
      gcongr
    _ = _ := by rw [pow_add]; field_simp

theorem IntegerBoxes.volume (ho : Domain Ω) (h : IntegerBoxes Ω G o) : PathVolume Ω G o := by
  obtain ⟨B,hb,h⟩ := h
  have : IsFiniteMeasure (liouville Ω) := finite_liouville ho.2.2.2.1
  let A := (liouville Ω).real univ + 2
  have ha : 2 ≤ A := le_add_of_nonneg_left measureReal_nonneg
  have hb' : 0 < B := by linarith
  refine ⟨B,A,1,by linarith,by linarith,fun q hq H ε _ hh he _ => ?_⟩
  rw [pow_one]
  let x := ε^((B^q)⁻¹:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hq' : 2 ≤ B^q := hb.trans
    (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ B) hq)
  by_cases hz : 1 ≤ B^q*H*x
  · exact (measureReal_mono (subset_univ _)).trans
      ((show (liouville Ω).real univ ≤ A by unfold A; linarith).trans
        (le_mul_of_one_le_right (by linarith : 0 ≤ A) hz))
  have hl : B^q*H < x⁻¹ := by
    rw [← one_div]; exact (lt_div_iff₀ hx).mpr (lt_of_not_ge hz)
  let n := ⌊x⁻¹⌋₊
  have hn : (n:ℝ) ≤ x⁻¹ := Nat.floor_le (by positivity)
  have hn' : x⁻¹ < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : B^q ≤ (n:ℝ) := by nlinarith
  have h₂ : H ≤ (n:ℝ) := by nlinarith
  have h₃ : 0 < (n:ℝ) := by linarith
  have hd : ε ≤ (n:ℝ)^(-(B^q) : ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos h₃ hn (by simp; positivity))
    rw [Real.inv_rpow hx.le,Real.rpow_neg hx.le,inv_inv]
    exact (Real.rpow_inv_rpow he.le (by positivity : B^q ≠ 0)).ge
  refine (measureReal_mono (pathBox_mono (by linarith : 0 < H) h₂ he.le hd)).trans
    ((h q n hq h₁).trans ?_)
  have h₄ : (n:ℝ)⁻¹ ≤ 2*x := by
    rw [inv_le_iff_one_le_mul₀ h₃]
    have h₅ := (inv_lt_iff_one_lt_mul₀ hx).mp hn'
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (n:ℝ) by linarith) hx.le]
  refine h₄.trans (mul_le_mul ha ?_ hx.le (by linarith))
  exact le_mul_of_one_le_left hx.le (by nlinarith)

theorem integerBoxes_iff (ho : Domain Ω) : IntegerBoxes Ω G o ↔ PathVolume Ω G o :=
  ⟨IntegerBoxes.volume ho,PathVolume.integer⟩

end Weyl.Upgrade58
