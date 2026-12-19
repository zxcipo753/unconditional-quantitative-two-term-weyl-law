module
public import TwoTermWeylLawLean.R9Eight
public import TwoTermWeylLawLean.SmoothTubes
public import TwoTermWeylLawLean.JetToReturn
import all TwoTermWeylLawLean.SmoothTubes

/-! Localization of the smooth tube argument to the first eight contacts.
The observation parameter is independent of the logarithmic spectral window. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Tubes

open Jet Slicing


theorem eight_tests {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) (hl : q ≤ 8) :
    (Jet.failures d q).Nonempty ∧ (Jet.exponents d q (Jet.index d q)).Nonempty := by
  have h := Jet.Bridge.through_eight hd hq hl
  exact ⟨h,Jet.exponents_nonempty_of_failures hd hq h⟩

theorem eight_null {d q : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hq : 1 ≤ q)
    (hl : q ≤ 8) (L : ℕ) : liouville Ω (nearSection Ω L 0 q) = 0 :=
  Variation.section_null hΩ (Jet.nonflat_of_failure hΩ hq (eight_tests hΩ.1 hq hl).1) L

private theorem sector_eight {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {M : ℕ → ℕ} (hM : Majorants Ω M) :
    ∃ (L₀ : ℕ) (C₀ : ℝ), 2 ≤ L₀ ∧ 0 < C₀ ∧
      ∀ (L : ℕ), L₀ ≤ L → ∀ (ε : ℝ), 0 < ε → ε < 1 → C₀ * ε ≤ (L : ℝ)⁻¹ / 2 →
      ∀ q ∈ Icc 1 8,
        let n := Jet.index d q
        let A := sInf (Jet.exponents d q n)
        let k := 100 + d + q + n
        let D₁ := 10 * A + 10 * n + 100
        let U : ℝ := (base M n L : ℝ) ^ k
        liouville Ω {z : State d | GoodReturn Ω L ε q z ∧
            (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1,by have := hΩ.1; omega⟩} ≤
          ENNReal.ofReal ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
            ε ^ ((n : ℝ)⁻¹)) := by
  obtain ⟨hM_mono,hM2,ρ,hρ_pos,hbd⟩ := hM
  obtain ⟨rCol,CCol,MCol,hbCol⟩ := Collar.uniform hΩ
  obtain ⟨cΩ,hcΩ_pos,_,hsp⟩ := Charge.spacing hΩ hbCol
  obtain ⟨RΩ0,hRΩ0⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
  let RΩ : ℝ := max RΩ0 1
  have hRΩ_pos : 0 < RΩ := by dsimp only [RΩ]; positivity
  have hR : ∀ x ∈ closure Ω, ‖x‖ ≤ RΩ := by
    intro x hx
    have hcl : closure Ω ⊆ closedBall (0 : V d) RΩ :=
      closure_minimal (hRΩ0.trans (closedBall_subset_closedBall (le_max_left _ _))) isClosed_closedBall
    simpa [mem_closedBall_zero_iff] using hcl hx
  let D : ℝ := 2 * RΩ
  have hD : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := by
    intro x hx y hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ RΩ + RΩ := add_le_add (hR x hx) (hR y hy)
      _ = D := by ring
  let L₀ : ℕ := max 2 (max (Nat.ceil (10 * D) + 1) (max (Nat.ceil (10 / ρ) + 1) (Nat.ceil (20 / cΩ) + 1)))
  refine ⟨L₀,1 + D,le_max_left _ _,by positivity,fun L hL ε hε hε1 hsmall q hq => ?_⟩
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := by omega
  have hq1 : 1 ≤ q := hq.1
  have hL_D : 10 * D ≤ (L : ℝ) := by
    have h1 : Nat.ceil (10 * D) + 1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
    have h2 : (Nat.ceil (10 * D) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show Nat.ceil (10 * D) ≤ L by omega)
    exact (Nat.le_ceil _).trans h2
  have hL_ρ : 10 / ρ ≤ (L : ℝ) := by
    have h1 : Nat.ceil (10 / ρ) + 1 ≤ L :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
    have h2 : (Nat.ceil (10 / ρ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show Nat.ceil (10 / ρ) ≤ L by omega)
    exact (Nat.le_ceil _).trans h2
  have hL_c : 20 / cΩ ≤ (L : ℝ) := by
    have h1 : Nat.ceil (20 / cΩ) + 1 ≤ L :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
    have h2 : (Nat.ceil (20 / cΩ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show Nat.ceil (20 / cΩ) ≤ L by omega)
    exact (Nat.le_ceil _).trans h2
  set n := Jet.index d q
  have hn : 1 ≤ n := Jet.index_positive (eight_tests hΩ.1 hq1 hq.2).1
  set A := sInf (Jet.exponents d q n)
  have hA : A ∈ Jet.exponents d q n := Nat.sInf_mem (eight_tests hΩ.1 hq1 hq.2).2
  set k := 100 + d + q + n
  set R : ℝ := (base M n L : ℝ)
  set U : ℝ := R ^ k
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hM_ge2 : (2 : ℝ) ≤ (M (n + 2) : ℝ) := by exact_mod_cast hM2 (n + 2)
  have hR_eq : R = (L : ℝ) ^ 4 * (M (n + 2) : ℝ) := by
    dsimp only [R,base]; push_cast; rfl
  have hR_ge32 : (32 : ℝ) ≤ R := by
    rw [hR_eq]
    have hL4 : (16 : ℝ) ≤ (L : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL_ge2 4
      norm_num at this; exact this
    nlinarith
  have hR_ge1 : (1 : ℝ) ≤ R := by linarith
  have hU_geR2 : R ^ 2 ≤ U := pow_le_pow_right₀ hR_ge1 (by dsimp only [k]; omega)
  have hU_geR : R ≤ U := le_self_pow₀ hR_ge1 (by dsimp only [k]; omega)
  have h10k_le_U : (10 * k : ℝ) ≤ U := by
    have h1 : (10 * k : ℝ) ≤ (32 : ℝ) ^ k := by exact_mod_cast thirtytwo_pow_ge k
    have h2 : (32 : ℝ) ^ k ≤ R ^ k := pow_le_pow_left₀ (by norm_num) hR_ge32 k
    exact h1.trans h2
  have hUpos : 0 < U := by
    have : (32 : ℝ) ≤ U := hR_ge32.trans hU_geR
    linarith
  have hL2_le_U : (L : ℝ) ^ 2 ≤ U := by
    have h1 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
    have h2 : (L : ℝ) ^ 4 ≤ R := by rw [hR_eq]; nlinarith [pow_nonneg hL_pos.le 4]
    exact h1.trans (h2.trans hU_geR)
  have h10L_le_U : 10 * (L : ℝ) ≤ U := by
    have hL3 : (8 : ℝ) ≤ (L : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL_ge2 3
      norm_num at this; exact this
    have hR' : 2 * (L : ℝ) ^ 4 ≤ R := by rw [hR_eq]; nlinarith [pow_nonneg hL_pos.le 4]
    have h1 : 10 * (L : ℝ) ≤ 2 * (L : ℝ) ^ 4 := by nlinarith
    exact h1.trans (hR'.trans hU_geR)
  have hMU : (M (n + 2) : ℝ) ≤ U / 10 := by
    have hL4 : (16 : ℝ) ≤ (L : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL_ge2 4
      norm_num at this; exact this
    have h1 : 16 * (M (n + 2) : ℝ) ≤ R := by rw [hR_eq]; nlinarith
    linarith
  have hρ_le : 10 / U ≤ ρ := by
    have h1 : 10 / ρ ≤ U := hL_ρ.trans (by linarith)
    rw [div_le_iff₀ hUpos]
    have h2 := (div_le_iff₀ hρ_pos).mp h1
    linarith
  have hD_le : D ≤ U / 10 := by linarith
  have hRΩ_le : RΩ ≤ U / 10 := by dsimp only [D] at hD_le; linarith
  have h10U_c : 10 / U ≤ cΩ * (L : ℝ)⁻¹ := by
    have h2 : 20 ≤ cΩ * (L : ℝ) := by linarith [(div_le_iff₀ hcΩ_pos).mp hL_c]
    have h3 : 10 * (L : ℝ) ≤ cΩ * (L : ℝ) ^ 2 := by nlinarith
    have h4 : 10 * (L : ℝ) ≤ cΩ * U := h3.trans (mul_le_mul_of_nonneg_left hL2_le_U hcΩ_pos.le)
    rw [div_le_iff₀ hUpos]
    have h7 : 10 ≤ cΩ * U * (L : ℝ)⁻¹ := by rw [le_mul_inv_iff₀ hL_pos]; exact h4
    linarith [show cΩ * (L : ℝ)⁻¹ * U = cΩ * U * (L : ℝ)⁻¹ by ring]
  have h10U_L : 10 / U ≤ (L : ℝ)⁻¹ / 2 := by
    have h20L : 20 * (L : ℝ) ≤ U := by
      have hR' : 32 * (L : ℝ) ≤ R ^ 2 := by
        have hL4 : (L : ℝ) ≤ (L : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by decide)
        have hLR : (L : ℝ) ≤ R := by rw [hR_eq]; nlinarith [pow_nonneg hL_pos.le 4]
        nlinarith
      linarith
    rw [div_le_iff₀ hUpos]
    have h2 : 20 ≤ U * (L : ℝ)⁻¹ := by rw [le_mul_inv_iff₀ hL_pos]; exact h20L
    linarith [show (L : ℝ)⁻¹ / 2 * U = U * (L : ℝ)⁻¹ / 2 by ring]
  exact sector_goodReturn_at_U hΩ hM_mono hbd hcΩ_pos hsp hD hR hL1 hq1 hn hA hε hε1 hsmall
    h10k_le_U hMU hρ_le hD_le hRΩ_le h10U_c h10U_L

/-- Bounds at all eight periods with a shared grazing exception. -/
theorem eight_tubes {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {M : ℕ → ℕ} (hM : Majorants Ω M) {β : ℝ} (hβ : 0 < β) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ t : ℝ in atTop, ∀ L : ℕ,
      8 ≤ L → (L:ℝ)*t^(-β) < K →
        ∃ E : Set (State d), (liouville Ω).real E ≤ C/L ∧ ∀ q ∈ Icc 1 8,
          (liouville Ω).real (nearSection Ω L (t^(-β)) q \ E) ≤
            term M (Jet.index d q) (Jet.power d q) β t L := by
  have hd : 2 ≤ d := hΩ.1
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have hchart : ∀ p : Fin d × Bool,
      ∃ (L₀ : ℕ) (C₀ : ℝ), 2 ≤ L₀ ∧ 0 < C₀ ∧
        ∀ (L : ℕ), L₀ ≤ L → ∀ (ε : ℝ), 0 < ε → ε < 1 → C₀ * ε ≤ (L : ℝ)⁻¹ / 2 →
        ∀ q ∈ Icc 1 8,
          let n := Jet.index d q
          let A := sInf (Jet.exponents d q n)
          let k := 100 + d + q + n
          let D₁ := 10 * A + 10 * n + 100
          let U : ℝ := (base M n L : ℝ) ^ k
          liouville (axisPerm hd p.1 p.2 '' Ω)
            {z : State d | GoodReturn (axisPerm hd p.1 p.2 '' Ω) L ε q z ∧
              (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1,by omega⟩} ≤
            ENNReal.ofReal ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
              ε ^ ((n : ℝ)⁻¹)) := fun p =>
    sector_eight (domain_image_iso (axisPerm hd p.1 p.2) hΩ)
      (majorants_image_axisPerm hd p.1 p.2 hM)
  choose Lc Cc hLc2 hCcpos hchart_bd using hchart
  obtain ⟨Kcol,hKcol_ne,hcol_ev⟩ := Collar.collar_loss hΩ
  obtain ⟨a₀,ha₀_pos,hcol_a⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hcol_ev)
  let Lcol : ℕ := Nat.ceil (1 / a₀) + 2
  let L₀ : ℕ := max Lcol (Finset.univ.sup Lc)
  have hL₀2 : 2 ≤ L₀ := by
    have : 2 ≤ Lcol := by dsimp only [Lcol]; omega
    exact this.trans (le_max_left _ _)
  let C₀ : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0,by omega⟩,false)⟩) Cc
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (hCcpos (⟨0,by omega⟩,false)) (Finset.le_sup' Cc (Finset.mem_univ _))
  let C : ℝ := max 1 (max (3 * Kcol.toReal) ((L₀ : ℝ) * (liouville Ω).real univ))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C,(2 * C₀)⁻¹,hC_pos,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_neg_atTop hβ).eventually (gt_mem_nhds one_pos)] with t ht1 hε1
  intro L hL hlogε
  have htpos : 0 < t := by linarith
  have hL2 : 2 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hε_pos : 0 < t ^ (-β) := Real.rpow_pos_of_pos htpos _
  by_cases hLbig : L₀ ≤ L
  · let a : ℝ := (L : ℝ)⁻¹
    have ha_pos : 0 < a := inv_pos.mpr hL_pos
    have ha_lt : a < a₀ := by
      have h1 : (Nat.ceil (1 / a₀) + 2 : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _) hLbig)
      have h2 : 1 / a₀ < (L : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
      have h3 : 1 < (L : ℝ) * a₀ := (div_lt_iff₀ ha₀_pos).mp h2
      dsimp only [a]; rw [inv_lt_iff_one_lt_mul₀ hL_pos]; linarith
    have hcol := hcol_a (by simpa [Real.dist_eq,abs_of_pos ha_pos] using ha_lt) ha_pos
    let E : Set (State d) := {z | sd Ω z.1 ≤ a} ∪ Collar.visits Ω 0 L a
    refine ⟨E,?_,fun q hq => ?_⟩
    · have hE_le : liouville Ω E ≤ Kcol * ENNReal.ofReal a +
          Kcol * ENNReal.ofReal ((L : ℝ) + a - 0) * (ENNReal.ofReal a) ^ 2 :=
        (measure_union_le _ _).trans (add_le_add hcol.1 (hcol.2 0 L).2)
      have hLa : (L : ℝ) + a - 0 ≤ 2 * (L : ℝ) := by
        have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
        have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ hL1r
        linarith
      have hterm2 : Kcol * ENNReal.ofReal ((L : ℝ) + a - 0) * (ENNReal.ofReal a) ^ 2 ≤
          Kcol * ENNReal.ofReal (2 * a) := by
        have h1 : ENNReal.ofReal ((L : ℝ) + a - 0) * (ENNReal.ofReal a) ^ 2 ≤ ENNReal.ofReal (2 * a) := by
          rw [← ENNReal.ofReal_pow ha_pos.le,← ENNReal.ofReal_mul (by linarith)]
          apply ENNReal.ofReal_le_ofReal
          calc ((L : ℝ) + a - 0) * a ^ 2 ≤ (2 * (L : ℝ)) * a ^ 2 :=
                mul_le_mul_of_nonneg_right hLa (sq_nonneg a)
            _ = 2 * ((L : ℝ) * a) * a := by ring
            _ = 2 * a := by dsimp only [a]; rw [mul_inv_cancel₀ hL_pos.ne',mul_one]
        rw [mul_assoc]; exact mul_le_mul_right h1 _
      have hE_tot : liouville Ω E ≤ Kcol * ENNReal.ofReal (3 * a) := by
        refine hE_le.trans ((add_le_add le_rfl hterm2).trans ?_)
        rw [← mul_add,← ENNReal.ofReal_add ha_pos.le (by positivity)]
        exact le_of_eq (by ring_nf)
      have hreal : (liouville Ω).real E ≤ Kcol.toReal * (3 * a) := by
        rw [measureReal_def]
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hKcol_ne ENNReal.ofReal_ne_top) hE_tot
        rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h1
      have h3K : 3 * Kcol.toReal ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc (liouville Ω).real E ≤ (3 * Kcol.toReal) * a := by linarith
        _ ≤ C * a := mul_le_mul_of_nonneg_right h3K ha_pos.le
        _ = C / (L : ℝ) := by dsimp only [a]; rw [div_eq_mul_inv]
    · have hsmall_p : ∀ p : Fin d × Bool, Cc p * t ^ (-β) ≤ (L : ℝ)⁻¹ / 2 := by
        intro p
        have hCp : Cc p ≤ C₀ := Finset.le_sup' Cc (Finset.mem_univ p)
        have h1 : (L : ℝ) * t ^ (-β) < (2 * C₀)⁻¹ := hlogε
        have h2 : 2 * C₀ * ((L : ℝ) * t ^ (-β)) < 1 := by
          have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * C₀)
          rwa [mul_inv_cancel₀ (by positivity)] at this
        have h3 : C₀ * t ^ (-β) ≤ (L : ℝ)⁻¹ / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2),← mul_le_mul_iff_right₀ hL_pos,
            mul_inv_cancel₀ hL_pos.ne']
          linarith
        exact (mul_le_mul_of_nonneg_right hCp hε_pos.le).trans h3
      have hcov_all : nearSection Ω L (t ^ (-β)) q \ E ⊆
          ⋃ p : Fin d × Bool,
            isoState (axisPerm hd p.1 p.2) ⁻¹'
              {z : State d | GoodReturn (axisPerm hd p.1 p.2 '' Ω) L (t ^ (-β)) q z ∧
                (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1,by omega⟩} := by
        intro z hz
        have hzG : GoodReturn Ω L (t ^ (-β)) q z :=
          nearSection_diff_collar_subset_goodReturn hΩ L q (t ^ (-β)) hz
        obtain ⟨k,neg,hlast⟩ := exists_axisPerm_pos hd z.2
        exact mem_iUnion.mpr ⟨(k,neg),goodReturn_iso (axisPerm hd k neg) hzG,hlast⟩
      set n := Jet.index d q
      set A := sInf (Jet.exponents d q n)
      set k := 100 + d + q + n
      set D₁ := 10 * A + 10 * n + 100
      set U : ℝ := (base M n L : ℝ) ^ k
      have hterm_p : ∀ p : Fin d × Bool,
          liouville Ω (isoState (axisPerm hd p.1 p.2) ⁻¹'
            {z : State d | GoodReturn (axisPerm hd p.1 p.2 '' Ω) L (t ^ (-β)) q z ∧
              (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1,by omega⟩}) ≤
          ENNReal.ofReal ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
            (t ^ (-β)) ^ ((n : ℝ)⁻¹)) := by
        intro p
        let Q := axisPerm hd p.1 p.2
        have hmp := isoState_preserving Q Ω
        let S := {z : State d | GoodReturn (Q '' Ω) L (t ^ (-β)) q z ∧
          (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1,by omega⟩}
        have hpre : liouville Ω (isoState Q ⁻¹' S) ≤ liouville (Q '' Ω) S := by
          have hsub' : isoState Q ⁻¹' S ⊆ isoState Q ⁻¹' toMeasurable (liouville (Q '' Ω)) S :=
            preimage_mono (subset_toMeasurable _ _)
          refine (measure_mono hsub').trans ?_
          rw [hmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
            measure_toMeasurable]
        have hLp : Lc p ≤ L := ((Finset.le_sup (Finset.mem_univ p)).trans (le_max_right _ _)).trans hLbig
        exact hpre.trans (hchart_bd p L hLp (t ^ (-β)) hε_pos hε1 (hsmall_p p) q hq)
      have htot_enn : liouville Ω (nearSection Ω L (t ^ (-β)) q \ E) ≤
          ENNReal.ofReal ((2 * d : ℝ) * ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
            (t ^ (-β)) ^ ((n : ℝ)⁻¹))) := by
        have h1 := (measure_mono hcov_all).trans ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun p _ => hterm_p p))
        refine h1.trans ?_
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
          nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        push_cast; linarith
      have hR_ge32 : (32 : ℝ) ≤ (base M n L : ℝ) := by
        have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
        have hM_ge2 : (2 : ℝ) ≤ (M (n + 2) : ℝ) := by exact_mod_cast hM.2.1 (n + 2)
        have hL4 : (16 : ℝ) ≤ (L : ℝ) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL_ge2 4
          norm_num at this; exact this
        unfold base; push_cast; nlinarith
      have hU_ge1 : (1 : ℝ) ≤ U := one_le_pow₀ (by linarith)
      have h10k_U : (10 * k : ℝ) ≤ U := by
        have h1 : (10 * k : ℝ) ≤ (32 : ℝ) ^ k := by exact_mod_cast thirtytwo_pow_ge k
        exact h1.trans (pow_le_pow_left₀ (by norm_num) hR_ge32 k)
      have h2dd : (2 * d : ℝ) * (d : ℝ) ≤ U ^ 2 := by
        have h1 : (2 * d : ℝ) ≤ U :=
          le_trans (by exact_mod_cast (show 2 * d ≤ 10 * k by dsimp only [k]; omega)) h10k_U
        have h2 : (d : ℝ) ≤ U :=
          le_trans (by exact_mod_cast (show d ≤ 10 * k by dsimp only [k]; omega)) h10k_U
        rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg d) (by linarith)
      have hrpow_eq : (t ^ (-β)) ^ ((n : ℝ)⁻¹) = t ^ (-β / (n : ℝ)) := by
        rw [← Real.rpow_mul htpos.le,div_eq_mul_inv]
      have hpow_eq : U ^ ((D₁ + 5) * (2 * d - 1) + 25 * q + 3 * A + 10 * n + 100) =
          (base M n L : ℝ) ^ Jet.power d q := by
        dsimp only [U,Jet.power]
        rw [← pow_mul]
      have hreal : (liouville Ω).real (nearSection Ω L (t ^ (-β)) q \ E) ≤
          (2 * d : ℝ) * ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
            (t ^ (-β)) ^ ((n : ℝ)⁻¹)) := by
        rw [measureReal_def]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_enn
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1
      refine hreal.trans ?_
      unfold term
      rw [← hrpow_eq,← hpow_eq]
      have hrearr : (2 * d : ℝ) * ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
            (t ^ (-β)) ^ ((n : ℝ)⁻¹)) =
          ((2 * d : ℝ) * (d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4)) *
            (t ^ (-β)) ^ ((n : ℝ)⁻¹) := by ring
      rw [hrearr]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (2 * d : ℝ) * (d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4)
          ≤ U ^ 2 * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) :=
            mul_le_mul_of_nonneg_right h2dd (by positivity)
        _ = U ^ (2 + ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4)) := (pow_add _ _ _).symm
        _ ≤ U ^ ((D₁ + 5) * (2 * d - 1) + 25 * q + 3 * A + 10 * n + 100) := by
            apply pow_le_pow_right₀ hU_ge1
            have h2d : 1 ≤ 2 * d - 1 := by omega
            have hmul_le : (D₁ + 2) * (2 * d - 1) + 3 * (2 * d - 1) = (D₁ + 5) * (2 * d - 1) := by ring
            omega
  · have hLlt : (L : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (le_of_not_ge hLbig)
    refine ⟨Set.univ,?_,fun q _ => ?_⟩
    · have h1 : (L₀ : ℝ) * (liouville Ω).real univ ≤ C :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [le_div_iff₀ hL_pos,mul_comm]
      exact (mul_le_mul_of_nonneg_right hLlt (measureReal_nonneg (μ := liouville Ω) (s := univ))).trans h1
    · rw [sdiff_univ,measureReal_empty]
      unfold term; positivity

end Tubes
end Weyl
