module

public import TwoTermWeylLawLean.Upgrade58.SpatialLoss

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Topology

namespace Weyl.Upgrade58
open Impact

variable {d : ℕ} {Ω : Set (V d)} {G : MvPolynomial (Fin d) ℝ}

/-- Both time orientations, including initial states with no complete orbit. -/
def loopExclusion (Ω : Set (V d)) (B : ℝ) (L : ℕ) : Set (State d) :=
  let E := nearLoop Ω B L ∪ {z | ¬ ∃ o, Regular Ω z o}
  (E ∪ reverse ⁻¹' E) ∪ exclusion Ω 0 4 L

theorem exclusion_loss (hΩ : Domain Ω) (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hv : PathVolume Ω G false) (he : WeakLoss Ω G) :
    ∃ B C : ℝ, 1 ≤ B ∧ ∀ L : ℕ, 1 ≤ L →
      (liouville Ω).real (loopExclusion Ω B L) ≤ C / (L:ℝ)^7 := by
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  obtain ⟨B,A,hB,_,h⟩ := loop_loss hΩ hw hv he
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨C,hc⟩ := collar_seventh hΩ (le_refl 0)
  let K := max A ((liouville Ω).real univ * (N:ℝ)^7)
  refine ⟨B,K+K+C,hB,fun L hL => ?_⟩
  let E := nearLoop Ω B L ∪ {z | ¬ ∃ o, Regular Ω z o}
  have hn : (liouville Ω).real {z | ¬ ∃ o, Regular Ω z o} = 0 := by
    rw [measureReal_def,ae_iff.mp (regular_ae hΩ),ENNReal.toReal_zero]
  have hE : (liouville Ω).real E ≤ K / (L:ℝ)^7 := by
    apply (measureReal_union_le _ _).trans
    rw [hn,add_zero]
    have hl : 0 < (L:ℝ) := by exact_mod_cast hL
    rcases le_total N L with h'|h'
    · exact (hN L h').trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [le_div_iff₀ (by positivity)]
    exact le_max_of_le_right (mul_le_mul (measureReal_mono (subset_univ _))
      (by gcongr) (by positivity) measureReal_nonneg)
  have hr : (liouville Ω).real (reverse ⁻¹' E) ≤ K / (L:ℝ)^7 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) ((reverse_preserving Ω).measure_preimage_le E)).trans hE
  rw [add_div,add_div]
  exact (measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hE hr)) (hc L hL))

theorem good_separation {B T s : ℝ} {L : ℕ} {x : V d} {v : Dir d}
    (hΩ : Domain Ω) (hv : v ∈ goodDirections Ω (loopExclusion Ω B) L T x)
    (ht : T ≤ L) (hs : tolerance B L < s)
    (w : State d) (hw : w = (x,v) ∨ w = reverse (x,v)) :
    (∃ o, Regular Ω w o) ∧ ∀ r ∈ Icc s (5*T),
      tolerance B L < ‖(flow Ω r w).1 - x‖ := by
  have hn : w ∉ nearLoop Ω B L ∪ {z | ¬ ∃ o, Regular Ω z o} := by
    intro h
    apply hv.1
    rcases hw with rfl|rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  have hx : w.1 = x := by rcases hw with rfl|rfl <;> rfl
  have hr : ∃ o, Regular Ω w o := by
    by_contra h
    exact hn (Or.inr h)
  refine ⟨hr,fun r h => ?_⟩
  obtain ⟨o,ho,i,hi,hi'⟩ := (reaches hr.choose_spec r).choose_spec
  have hf : (flow Ω r w).1 = o.atFlight i r := by
    rw [(reaches hr.choose_spec r).choose_spec.eval hΩ.2.2.1]
    exact congrArg Prod.fst hi'.symm
  have hpos : 0 < r := (exp_pos _).trans (hs.trans_le h.1)
  have hi0 : 0 ≤ i := by
    by_contra! hh
    exact hpos.not_ge (hi.2.le.trans ((ho.mono.monotone (by omega : i+1 ≤ 0)).trans ho.2.1.le))
  rw [hf,← hx]
  rcases hi0.eq_or_lt with h0|h0
  · rw [← h0,ho.initialLine,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,
      ← ho.2.2.2.2.1,ho.speed,mul_one]
    exact hs.trans_le h.1
  let q := i.toNat
  have hq : (q:ℤ) = i := Int.toNat_of_nonneg hi0
  have hq' : q ≤ L := by
    by_contra! hh
    exact hv.2 ⟨w,hw,o,ho,q,hh,by rw [hq]; exact hi.1.trans h.2⟩
  apply lt_of_not_ge
  intro he
  exact hn (Or.inl ⟨o,ho,q,⟨by omega,hq'⟩,r,h.2.trans (by linarith),by rw [hq]; exact hi,
    by rw [hq]; exact he⟩)

theorem spatial_angular (hΩ : Domain Ω) (hw : ∀ y ∈ frontier Ω, wallValue G y = 0)
    (hv : PathVolume Ω G false) (he : WeakLoss Ω G)
    {s p : ℝ} (hs : 0 < s) (hp : 2 < p) (hp' : p < 3) :
    ∃ (B : ℝ) (A : V d → ℝ), 1 ≤ B ∧ Integrable A (dx Ω) ∧
      ∀ᵐ x ∂dx Ω, 1 ≤ A x ∧ ∀ L : ℕ, 1 ≤ L → ∀ T : ℝ, s ≤ T →
        (directions d).real (goodDirections Ω (loopExclusion Ω B) L T x)ᶜ ≤ A x * (T/L)^p := by
  obtain ⟨B,_,hB,h⟩ := exclusion_loss hΩ hw hv he
  obtain ⟨A,hA,ha⟩ := good_mass hΩ hs hp hp' h
  exact ⟨B,A,hB,hA,ha⟩

end Weyl.Upgrade58
