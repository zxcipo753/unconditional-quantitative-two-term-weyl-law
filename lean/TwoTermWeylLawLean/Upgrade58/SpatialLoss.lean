module

public import TwoTermWeylLawLean.Upgrade58.SpatialScale

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}

theorem PathVolume.oriented (hΩ : Domain Ω) (hv : PathVolume Ω G false) :
    PathVolume Ω G true := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨B,A,m,hb,ha,h⟩ := hv
  refine ⟨B,A,m,hb,ha,fun q hq H ε hh hh' he he' =>
    le_trans (measureReal_mono ?_) (h q hq H ε hh hh' he he')⟩
  rintro z ⟨P,u,t,hp,hu,hf,hc,hr,hs⟩
  refine ⟨P,u,t,hp,hu,hf,hc,hr,?_⟩
  simp only [Bool.false_eq_true,ite_false,add_zero,ite_true] at hs ⊢
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hs

def WeakLoss (Ω : Set (V d)) (G : MvPolynomial (Fin d) ℝ) : Prop :=
  ∃ (k : ℕ) (W : ℝ), 0 ≤ W ∧ ∀ᶠ L : ℕ in atTop,
    (liouville Ω).real (weakHits Ω G L ((L:ℝ)^k)⁻¹) ≤ W / L

theorem regular_weakLoss (hΩ : Domain Ω)
    (hr : ∀ y ∈ frontier Ω, gradient (wallValue G) y ≠ 0) : WeakLoss Ω G := by
  refine ⟨1,0,le_rfl,?_⟩
  filter_upwards [weakHits_vanish hΩ hr] with L h
  simp [h]

theorem rate_of_spatial_volume (hΩ : Domain Ω)
    (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hv : PathVolume Ω G false) (he : WeakLoss Ω G) (hC : TheoremC) (w : Wall) :
    Spectral Ω (w.D Ω) 0 fun S => ∀ c, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      |err Ω w S c t| ≤ C * t ^ (d-1) / doubleLog t := by
  obtain ⟨k,W,hW,h⟩ := he
  have hb : (0:ℝ) < 1/4 := by norm_num
  exact rate_of_paths hΩ hw (estimates_of_volume hΩ hw hb (hv.oriented hΩ) hW h)
    hC hb (by norm_num) w

/-- Only positive hit indices are counted. The spatial error ignores direction. -/
def nearLoop (Ω : Set (V d)) (B : ℝ) (L : ℕ) : Set (State d) :=
  {z | ∃ o, Regular Ω z o ∧ ∃ q ∈ Icc 1 L, ∃ s : ℝ, s ≤ 5*L ∧
    s ∈ Ico (o.t q) (o.t (q+1)) ∧ ‖o.atFlight q s - z.1‖ ≤ tolerance B L}

/-- Enlarge the auxiliary time horizon to L^7. The attendant increase
in the box size costs only a fixed polynomial, absorbed by tolerance_decay. -/
theorem loop_loss (hΩ : Domain Ω) (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hv : PathVolume Ω G false) (he : WeakLoss Ω G) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      (liouville Ω).real (nearLoop Ω B L) ≤ C / (L:ℝ)^7 := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨k,W,hW,hw'⟩ := he
  obtain ⟨C,hC,hc⟩ := largeCollar_loss hΩ
  obtain ⟨B,A,hB,hA,hb⟩ := spatial_boxes hΩ hv k
  have ht : Tendsto (fun L : ℕ => L^7) atTop atTop := tendsto_pow_atTop (by decide)
  refine ⟨B,C+W+A,hB,by positivity,?_⟩
  filter_upwards [ht.eventually hw',ht.eventually hc,ht.eventually (path_geometry hΩ hw k),
    hb,eventually_ge_atTop 5] with L hW' hC' hg hbox hL
  let E := largeCollar Ω (L^7) ∪ weakHits Ω G (L^7) (((↑(L^7) : ℝ)^k)⁻¹)
  have hE : (liouville Ω).real E ≤ (C+W)/(L:ℝ)^7 := by
    refine (measureReal_union_le _ _).trans ((add_le_add hC' hW').trans_eq ?_)
    rw [← add_div,Nat.cast_pow]
  rw [add_div (C+W)]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hE hbox.2))
  rintro z ⟨o,ho,q,hq,s,hs,hi,he'⟩
  by_cases hz : z ∈ E
  · exact Or.inl hz
  refine Or.inr (mem_biUnion (Finset.mem_Icc.mpr hq) ?_)
  have hl : 5 ≤ (L:ℝ) := by exact_mod_cast hL
  have hsl : s ≤ (↑(L^7) : ℝ) := by
    rw [Nat.cast_pow]
    exact hs.trans ((show 5 * (L:ℝ) ≤ (L:ℝ)^2 by nlinarith).trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  have hgap := he'.trans hbox.1
  rw [← Nat.cast_pow] at hgap
  obtain ⟨h₁,h₂,h₃⟩ := hg q hq.1 z hz o ho s hsl hi hgap
  rw [← Nat.cast_pow]
  exact orbit_in_box_for false hΩ ho hq.1 (by simpa using he') hw h₁ h₂ h₃

end Weyl.Upgrade58
