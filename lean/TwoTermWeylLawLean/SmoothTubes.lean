module

public import TwoTermWeylLawLean.SublevelSlicing
public import TwoTermWeylLawLean.BranchContinuation

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Tubes

open Jet Slicing

/-! ## Elementary power and threshold inequalities -/

private theorem thirtytwo_pow_ge (k : ℕ) : 10 * k ≤ 32 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have h1 : 1 ≤ 32 ^ (m + 1) := Nat.one_le_pow (m + 1) 32 (by decide)
      rw [pow_succ]
      omega

private theorem tendsto_log_mul_rpow_neg {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t : ℝ => Real.log t * t ^ (-β)) atTop (𝓝 0) := by
  have h1 := isLittleO_log_rpow_atTop hβ
  have h2 := h1.tendsto_div_nhds_zero
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_neg ht.le,div_eq_mul_inv]

/-- Single signed-chart sector bound at explicit scale `U` (keeps `U, D₁, A, n` abstract for speed). -/
private theorem sector_goodReturn_at_U {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    {M : ℕ → ℕ} {ρ cΩ D RΩ : ℝ}
    (hM_mono : Monotone M)
    (hbd : ∀ x, |sd Ω x| ≤ ρ → ContDiffAt ℝ ∞ (sd Ω) x ∧ ∀ k, bounded (sd Ω) x k (M k))
    (hcΩ_pos : 0 < cΩ)
    (hsp : ∀ z o, Regular Ω z o → ∀ i : ℤ, o.t i + cΩ * Charge.alpha Ω o i ≤ o.t (i + 1))
    (hD : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D)
    (hR : ∀ x ∈ closure Ω, ‖x‖ ≤ RΩ)
    {L q n A : ℕ} (hL1 : 1 ≤ L) (hq1 : 1 ≤ q) (hn : 1 ≤ n) (hA : A ∈ Jet.exponents d q n)
    {ε U : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hsmall : (1 + D) * ε ≤ (L : ℝ)⁻¹ / 2)
    (h10k_le_U : (10 * (100 + d + q + n : ℕ) : ℝ) ≤ U)
    (hMU : (M (n + 2) : ℝ) ≤ U / 10)
    (hρ_le : 10 / U ≤ ρ)
    (hD_le : D ≤ U / 10)
    (hRΩ_le : RΩ ≤ U / 10)
    (h10U_c : 10 / U ≤ cΩ * (L : ℝ)⁻¹)
    (h10U_L : 10 / U ≤ (L : ℝ)⁻¹ / 2) :
    let D₁ := 10 * A + 10 * n + 100
    liouville Ω {z : State d | GoodReturn Ω L ε q z ∧
        (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1,by have := hΩ.1; omega⟩} ≤
      ENNReal.ofReal ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
        ε ^ ((n : ℝ)⁻¹)) := by
  dsimp only
  have hd : 2 ≤ d := hΩ.1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hU_ge_k : ((100 + d + q + n : ℕ) : ℝ) ≤ U := by
    have hnn : (0 : ℝ) ≤ ((100 + d + q + n : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hU100 : (100 : ℝ) ≤ U := le_trans (by exact_mod_cast (show 100 ≤ 100 + d + q + n by omega)) hU_ge_k
  have hU1 : (1 : ℝ) ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have h1D_le_U : 1 + D ≤ U := by linarith
  set D₁ : ℕ := 10 * A + 10 * n + 100
  set hc : ℝ := (U ^ D₁)⁻¹
  set hb : ℝ := (U ^ 20)⁻¹
  have hhc_pos : 0 < hc := by dsimp only [hc]; positivity
  have hhb_pos : 0 < hb := by dsimp only [hb]; positivity
  let Nc : ℕ := Nat.ceil (2 * U ^ (D₁ + 1)) + 1
  let Nb : ℕ := Nat.ceil (U ^ 21) + 1
  let CellIdx := (Fin (d + (d - 1)) → Fin Nc) × (Fin q → Fin Nb)
  let cubeA : (Fin (d + (d - 1)) → Fin Nc) → Fin (d + (d - 1)) → ℝ :=
    fun ic t => -U + (ic t : ℝ) * hc
  let cubeB : (Fin (d + (d - 1)) → Fin Nc) → Fin (d + (d - 1)) → ℝ :=
    fun ic t => -U + ((ic t : ℝ) + 1) * hc
  let CellSet : CellIdx → Set (Input d) := fun idx =>
    {w : Input d | (∀ t, w t ∈ Icc (cubeA idx.1 t) (cubeB idx.1 t)) ∧
      ‖Jet.slope d w‖ ≤ Real.sqrt d ∧
      ∃ o : Orbit d,
        GoodReturn Ω L ε q (stateChart hd w) ∧
        Regular Ω (stateChart hd w) o ∧
        (∀ i : Fin q,
          (if i.val = 0 then o.t 1 else o.t (i.val + 1) - o.t i.val) ∈
            Icc ((idx.2 i : ℝ) * hb) (((idx.2 i : ℝ) + 1) * hb))}
  have hcover : {z : State d | GoodReturn Ω L ε q z ∧
      (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1,by omega⟩} ⊆
      ⋃ idx : CellIdx, stateChart hd '' CellSet idx := by
    intro z ⟨hzG,hzlast⟩
    obtain ⟨_,o,ho,hl0_lo,hl0_hi,hl_mid,_,_,_,_⟩ :=
      goodReturn_orbit_bounds hΩ hcΩ_pos hsp hD hR hL1 hq1 hε hsmall hzG
    obtain ⟨ξ,hξ_norm,hξ_eq⟩ := exists_initial_of_last_pos hd (by simp : ‖z.2.val‖ = 1) hzlast
    let w : Input d := WithLp.toLp 2 fun t =>
      if h : t.val < d then z.1 ⟨t.val,h⟩ else ξ ⟨t.val - d,by omega⟩
    have hw_pos : position d w = z.1 := by
      ext j; simp [w,position,coord,show j.val < d + (d - 1) by omega]
    have hw_sl : Jet.slope d w = ξ := by
      ext j; simp [w,Jet.slope,coord]
    have hw_chart : stateChart hd w = z := by
      apply Prod.ext
      · exact hw_pos
      · apply Subtype.ext; change initial (d := d) (Jet.slope d w) = z.2.val
        rw [hw_sl,hξ_eq]
    have hw_box : ∀ t : Fin (d + (d - 1)), w t ∈ Icc (-U) U := by
      intro t
      have habs : |w t| ≤ U := by
        dsimp only [w]
        split_ifs with ht
        · have h1 : |z.1 ⟨t.val,ht⟩| ≤ ‖z.1‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 ⟨t.val,ht⟩
          exact h1.trans ((hR z.1 (subset_closure ho.1)).trans (by linarith))
        · have h1 : |ξ ⟨t.val - d,by omega⟩| ≤ ‖ξ‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ ⟨t.val - d,by omega⟩
          have h2 : Real.sqrt d ≤ U := by
            have hd' : (d : ℝ) ≤ U := le_trans (by exact_mod_cast (show d ≤ 100 + d + q + n by omega)) hU_ge_k
            exact Real.sqrt_le_iff.mpr ⟨hUpos.le,by nlinarith⟩
          exact h1.trans (hξ_norm.trans h2)
      exact abs_le.mp habs
    have hic_ex : ∀ t : Fin (d + (d - 1)), ∃ m : Fin Nc, w t ∈ Icc (-U + (m : ℝ) * hc) (-U + ((m : ℝ) + 1) * hc) := by
      intro t
      let m_nat : ℕ := Nat.floor ((w t + U) / hc)
      have hnn : 0 ≤ (w t + U) / hc := div_nonneg (by linarith [(hw_box t).1]) hhc_pos.le
      have hle_top : (w t + U) / hc ≤ 2 * U ^ (D₁ + 1) := by
        have h1 : w t + U ≤ 2 * U := by linarith [(hw_box t).2]
        calc (w t + U) / hc = (w t + U) * U ^ D₁ := by rw [div_inv_eq_mul]
          _ ≤ (2 * U) * U ^ D₁ := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * U ^ (D₁ + 1) := by rw [pow_succ']; ring
      have hm_lt : m_nat < Nc := by
        have h1 : m_nat ≤ Nat.ceil (2 * U ^ (D₁ + 1)) :=
          (Nat.floor_le_ceil _).trans (Nat.ceil_mono hle_top)
        dsimp only [Nc]; omega
      refine ⟨⟨m_nat,hm_lt⟩,?_,?_⟩
      · have hfl : (m_nat : ℝ) * hc ≤ w t + U := (le_div_iff₀ hhc_pos).mp (Nat.floor_le hnn)
        linarith
      · have hfl : w t + U < ((m_nat : ℝ) + 1) * hc := (div_lt_iff₀ hhc_pos).mp (Nat.lt_floor_add_one _)
        linarith
    choose ic hic using hic_ex
    have hib_ex : ∀ i : Fin q, ∃ m : Fin Nb,
        (if i.val = 0 then o.t 1 else o.t (i.val + 1) - o.t i.val) ∈
          Icc ((m : ℝ) * hb) (((m : ℝ) + 1) * hb) := by
      intro i
      let len : ℝ := if i.val = 0 then o.t 1 else o.t (i.val + 1) - o.t i.val
      have hlen_in : len ∈ Icc 0 U := by
        dsimp only [len]; split_ifs with hi0
        · exact ⟨by linarith [show (0 : ℝ) < (L : ℝ)⁻¹ by positivity],by linarith⟩
        · have hm := hl_mid i.val (by omega) i.isLt
          exact ⟨by linarith [show (0 : ℝ) < cΩ * (L : ℝ)⁻¹ by positivity],by linarith⟩
      let m_nat : ℕ := Nat.floor (len / hb)
      have hnn : 0 ≤ len / hb := div_nonneg hlen_in.1 hhb_pos.le
      have hle_top : len / hb ≤ U ^ 21 := by
        have heq : len / hb = len * U ^ 20 := by rw [div_inv_eq_mul]
        rw [heq,show (21 : ℕ) = 1 + 20 by decide,pow_add,pow_one]
        exact mul_le_mul_of_nonneg_right hlen_in.2 (by positivity)
      have hm_lt : m_nat < Nb := by
        have h1 : m_nat ≤ Nat.ceil (U ^ 21) := (Nat.floor_le_ceil _).trans (Nat.ceil_mono hle_top)
        dsimp only [Nb]; omega
      refine ⟨⟨m_nat,hm_lt⟩,?_,?_⟩
      · have hfl : (m_nat : ℝ) * hb ≤ len := (le_div_iff₀ hhb_pos).mp (Nat.floor_le hnn)
        linarith
      · have hfl : len < ((m_nat : ℝ) + 1) * hb := (div_lt_iff₀ hhb_pos).mp (Nat.lt_floor_add_one _)
        linarith
    choose ib hib using hib_ex
    exact mem_iUnion.mpr ⟨(ic,ib),w,⟨hic,hw_sl ▸ hξ_norm,o,hw_chart.symm ▸ hzG,hw_chart.symm ▸ ho,hib⟩,hw_chart⟩
  have horb_chain : ∀ (w : Input d) (o : Orbit d), Regular Ω (stateChart hd w) o →
      HitChain Ω q w (fun i => if i = 0 then o.t 1 else o.t (i + 1) - o.t i)
        (fun i => o.y i) (fun i => o.u i) := by
    intro w o ho
    refine ⟨by simpa [stateChart] using ho.2.2.2.2.1,fun i hi => ?_⟩
    have hsd0 : sd Ω (o.y i) = 0 := sd_boundary (ho.hit i)
    have hP_eq : (fun m : ℕ => o.y m) i = (if i = 1 then position d w else (fun m : ℕ => o.y m) (i - 1)) +
        (fun m : ℕ => if m = 0 then o.t 1 else o.t (m + 1) - o.t m) (i - 1) • (fun m : ℕ => o.u m) (i - 1) := by
      dsimp only
      split_ifs with hi1 hsub0 hsub0
      · subst hi1
        have h1 := ho.endpt 0; have h2 := ho.initialLine (o.t 1)
        rw [zero_add] at h1
        simpa [stateChart,ho.2.2.2.2.1] using h1.symm.trans h2
      · omega
      · have := hi.1; omega
      · have h1 := ho.endpt ((i - 1 : ℕ) : ℤ)
        have hcast1 : ((i - 1 : ℕ) : ℤ) + 1 = (i : ℤ) := by have := hi.1; omega
        rw [hcast1] at h1 ⊢
        exact h1.symm
    have hu_eq : o.u (i : ℤ) = reflect (normal Ω (o.y (i : ℤ))) (o.u ((i - 1 : ℕ) : ℤ)) := by
      have hcast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by have := hi.1; omega
      rw [hcast]; exact ho.turn i
    exact ⟨hsd0,hP_eq,hu_eq⟩
  have hcell_vol : ∀ idx : CellIdx,
      volume (CellSet idx) ≤ ENNReal.ofReal (U ^ (A + 4) * ε ^ ((n : ℝ)⁻¹)) := by
    intro idx
    by_cases hne : (CellSet idx).Nonempty
    · obtain ⟨z₀,hz₀_cube,hz₀_sl,o₀,hz₀_G,ho₀,hbin₀⟩ := hne
      obtain ⟨_,o₀',ho₀',hl0_lo,hl0_hi,hl_mid,hy_bd,hcl_lo,_,_⟩ :=
        goodReturn_orbit_bounds hΩ hcΩ_pos hsp hD hR hL1 hq1 hε hsmall hz₀_G
      let l₀ : ℕ → ℝ := fun i => if i = 0 then o₀'.t 1 else o₀'.t (i + 1) - o₀'.t i
      let P₀ : ℕ → V d := fun i => o₀'.y i
      let u₀ : ℕ → V d := fun i => o₀'.u i
      have hforw0 : ∀ m : ℕ, o₀'.atFlight m = o₀.atFlight m ∧ o₀'.u m = o₀.u m ∧
          o₀'.t (m + 1) = o₀.t (m + 1) ∧ o₀'.y (m + 1) = o₀.y (m + 1) :=
        fun m => ho₀'.forward ho₀ hΩ.2.2.1 m
      have hl₀_bin : ∀ i : Fin q, l₀ i.val ∈ Icc ((idx.2 i : ℝ) * hb) (((idx.2 i : ℝ) + 1) * hb) := by
        intro i
        have heq : l₀ i.val = (if i.val = 0 then o₀.t 1 else o₀.t (i.val + 1) - o₀.t i.val) := by
          dsimp only [l₀]; split_ifs with hi0
          · simpa using (hforw0 0).2.2.1
          · have h1 : o₀'.t (i.val + 1) = o₀.t (i.val + 1) := by simpa [Nat.cast_succ] using (hforw0 i.val).2.2.1
            obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
            have h2 : o₀'.t i.val = o₀.t i.val := by rw [hm]; simpa [Nat.cast_succ] using (hforw0 m).2.2.1
            rw [h1,h2]
        rw [heq]; exact hbin₀ i
      have hside : ∀ t, cubeB idx.1 t - cubeA idx.1 t ≤ (U ^ D₁)⁻¹ := fun t => by
        dsimp only [cubeA,cubeB]; change (-U + ((idx.1 t : ℝ) + 1) * hc) - (-U + (idx.1 t : ℝ) * hc) ≤ hc; linarith
      have hpos₀ : ‖position d z₀‖ ≤ U / 10 :=
        (hR (position d z₀) (subset_closure ho₀'.1)).trans hRΩ_le
      have hl₀_bd : ∀ i < q, 10 / U ≤ l₀ i ∧ l₀ i ≤ U / 10 := fun i hi => by
        dsimp only [l₀]; split_ifs with hi0
        · exact ⟨by linarith [show (0 : ℝ) < (L : ℝ)⁻¹ by positivity],by linarith⟩
        · have hm := hl_mid i (by omega) hi
          exact ⟨by linarith,by linarith⟩
      have htr₀ : ∀ i ∈ Icc 1 q, 10 / U ≤ |⟪u₀ (i - 1), gradient (sd Ω) (P₀ i)⟫| := fun i hi => by
        have h1 := (hy_bd i hi.1 hi.2).2.2
        have hcast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by have := hi.1; omega
        dsimp only [u₀,P₀]; rw [hcast]; linarith [show (0 : ℝ) < (L : ℝ)⁻¹ by positivity]
      obtain ⟨T,j,e,i,comp,hj_le,he_norm,hcont⟩ := cube_branch_continuation hΩ hq1 hn hA hM_mono hbd
        hU_ge_k hMU hρ_le hside hz₀_cube (horb_chain z₀ o₀' ho₀') hpos₀ hz₀_sl
        (fun m hm => (hy_bd m hm.1 hm.2).1.trans hRΩ_le) hl₀_bd htr₀ (by linarith)
      let g : Input d → ℝ := fun w => if comp then (T.defect q w).2 i else (T.defect q w).1 i
      have hsub : CellSet idx ⊆ {w : Input d | (∀ t, w t ∈ Icc (cubeA idx.1 t) (cubeB idx.1 t)) ∧ |g w| ≤ U * ε} := by
        intro w ⟨hw_cube,_,o₁,hw_G,ho₁,hbin₁⟩
        refine ⟨hw_cube,?_⟩
        obtain ⟨_,o₁',ho₁',_,_,_,_,_,hdef1,hdef2⟩ :=
          goodReturn_orbit_bounds hΩ hcΩ_pos hsp hD hR hL1 hq1 hε hsmall hw_G
        let l₁ : ℕ → ℝ := fun m => if m = 0 then o₁'.t 1 else o₁'.t (m + 1) - o₁'.t m
        have hforw1 : ∀ m : ℕ, o₁'.atFlight m = o₁.atFlight m ∧ o₁'.u m = o₁.u m ∧
            o₁'.t (m + 1) = o₁.t (m + 1) ∧ o₁'.y (m + 1) = o₁.y (m + 1) :=
          fun m => ho₁'.forward ho₁ hΩ.2.2.1 m
        have hl₁_close : ∀ m < q, |l₁ m - l₀ m| ≤ (U ^ 20)⁻¹ := by
          intro m hm
          have h1 : l₁ m ∈ Icc ((idx.2 ⟨m,hm⟩ : ℝ) * hb) (((idx.2 ⟨m,hm⟩ : ℝ) + 1) * hb) := by
            have heq : l₁ m = (if m = 0 then o₁.t 1 else o₁.t (m + 1) - o₁.t m) := by
              dsimp only [l₁]; split_ifs with hm0
              · simpa using (hforw1 0).2.2.1
              · have ha : o₁'.t (m + 1) = o₁.t (m + 1) := by simpa [Nat.cast_succ] using (hforw1 m).2.2.1
                obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hm0
                have hb' : o₁'.t m = o₁.t m := by rw [hr]; simpa [Nat.cast_succ] using (hforw1 r).2.2.1
                rw [ha,hb']
            rw [heq]; exact hbin₁ ⟨m,hm⟩
          have h2 := hl₀_bin ⟨m,hm⟩
          exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
        obtain ⟨_,eP,eu⟩ := (hcont w hw_cube).2.2 l₁ (fun m => o₁'.y m) (fun m => o₁'.u m)
          (horb_chain w o₁' ho₁') hl₁_close
        have hd1_eq : (T.defect q w).1 = o₁'.u q - o₁'.u 0 := by
          dsimp only [Branch.defect]; rw [← eu q le_rfl,← eu 0 (Nat.zero_le q)]; rfl
        have hd2_eq : (T.defect q w).2 = o₁'.y 1 - o₁'.y q - ⟪o₁'.y 1 - o₁'.y q, o₁'.u q⟫ • o₁'.u q := by
          dsimp only [Branch.defect,Branch.closing]
          rw [← eP 1 ⟨le_rfl,hq1⟩,← eP q ⟨hq1,le_rfl⟩,← eu q le_rfl]; rfl
        dsimp only [g]
        cases comp
        · simp only [Bool.false_eq_true,↓reduceIte,hd1_eq]
          have hcoord : |(o₁'.u q - o₁'.u 0) i| ≤ ‖o₁'.u q - o₁'.u 0‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (o₁'.u q - o₁'.u 0) i
          exact hcoord.trans (hdef1.trans (by nlinarith))
        · simp only [↓reduceIte,hd2_eq]
          have hcoord : |(o₁'.y 1 - o₁'.y q - ⟪o₁'.y 1 - o₁'.y q, o₁'.u q⟫ • o₁'.u q) i| ≤
              ‖o₁'.y 1 - o₁'.y q - ⟪o₁'.y 1 - o₁'.y q, o₁'.u q⟫ • o₁'.u q‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (o₁'.y 1 - o₁'.y q - ⟪o₁'.y 1 - o₁'.y q, o₁'.u q⟫ • o₁'.u q) i
          exact hcoord.trans (hdef2.trans (mul_le_mul_of_nonneg_right h1D_le_U hε.le))
      refine (measure_mono hsub).trans ?_
      by_cases hj0 : j = 0
      · subst hj0
        have hder0 : ∀ w ∈ {w : Input d | ∀ t, w t ∈ Icc (cubeA idx.1 t) (cubeB idx.1 t)},
            (U ^ A)⁻¹ / 2 ≤ |g w| := fun w hw => by
          simpa [iteratedFDeriv_zero_apply] using (hcont w hw).2.1
        have hhc1 : hc ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hU1)
        obtain ⟨hzero,hle1⟩ := cube_sublevel_zero hhc_pos.le hhc1 hside hder0
        by_cases hlt : U * ε < (U ^ A)⁻¹ / 2
        · rw [hzero hlt]; exact bot_le
        · have hge : (U ^ A)⁻¹ / 2 ≤ U * ε := not_lt.mp hlt
          have h1le : 1 ≤ 2 * U ^ (A + 1) * ε := by
            have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 * U ^ A)
            have hneA : U ^ A ≠ 0 := by positivity
            have hlhs : 2 * U ^ A * ((U ^ A)⁻¹ / 2) = 1 := by field_simp [hneA]
            have hrhs : 2 * U ^ A * (U * ε) = 2 * U ^ (A + 1) * ε := by rw [pow_succ]; ring
            linarith
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hrpow1 : (1 : ℝ) ≤ (2 * U ^ (A + 1) * ε) ^ ((n : ℝ)⁻¹) := by
            simpa using Real.rpow_le_rpow zero_le_one h1le (inv_nonneg.mpr hnpos.le)
          have h2U_ge1 : (1 : ℝ) ≤ 2 * U ^ (A + 1) := by
            have : (1 : ℝ) ≤ U ^ (A + 1) := one_le_pow₀ hU1; linarith
          have h2U_rpow : (2 * U ^ (A + 1)) ^ ((n : ℝ)⁻¹) ≤ 2 * U ^ (A + 1) := by
            calc (2 * U ^ (A + 1)) ^ ((n : ℝ)⁻¹)
                ≤ (2 * U ^ (A + 1)) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h2U_ge1 (inv_le_one_of_one_le₀ (by exact_mod_cast hn))
              _ = 2 * U ^ (A + 1) := Real.rpow_one _
          have h2U_le : 2 * U ^ (A + 1) ≤ U ^ (A + 4) := by
            have h2U3 : (2 : ℝ) ≤ U ^ 3 := le_trans (by linarith) (le_self_pow₀ hU1 (by decide))
            calc 2 * U ^ (A + 1) ≤ U ^ 3 * U ^ (A + 1) :=
                  mul_le_mul_of_nonneg_right h2U3 (by positivity)
              _ = U ^ (A + 4) := by rw [← pow_add]; congr 1; omega
          have hfin1 : (1 : ℝ) ≤ U ^ (A + 4) * ε ^ ((n : ℝ)⁻¹) := by
            rw [Real.mul_rpow (by positivity) hε.le] at hrpow1
            exact hrpow1.trans (mul_le_mul_of_nonneg_right (h2U_rpow.trans h2U_le) (by positivity))
          exact hle1.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hfin1)
      · have hj1 : 1 ≤ j := by omega
        have h9hc : 9 * hc ≤ 1 := by
          have h1 : (9 : ℝ) ≤ U ^ D₁ := le_trans (by linarith) (le_self_pow₀ hU1 (by dsimp only [D₁]; omega))
          exact (mul_inv_le_iff₀ (by positivity)).mpr (by linarith)
        have hslice := cube_sublevel_measure (by omega : 2 ≤ d + (d - 1)) hhc_pos hside h9hc
          he_norm hj1 (by positivity : 0 < (U ^ A)⁻¹ / 2) (by positivity : 0 ≤ U * ε)
          (fun w hw => (hcont w hw).1) (fun w hw => (hcont w hw).2.1)
        refine hslice.trans (ENNReal.ofReal_le_ofReal ?_)
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
        have hdiv_eq : 2 * (j.factorial : ℝ) * ((j : ℝ) + 1) * (U * ε) / ((U ^ A)⁻¹ / 2) =
            (4 * (j.factorial : ℝ) * ((j : ℝ) + 1) * U ^ (A + 1)) * ε := by
          have hneA : U ^ A ≠ 0 := by positivity
          rw [pow_succ]; field_simp [hneA]; ring
        rw [hdiv_eq,Real.mul_rpow (by positivity) hε.le]
        have h4j : 4 * ((j : ℝ) + 1) ≤ U := by
          have : 4 * (j + 1) ≤ 10 * (100 + d + q + n) := by omega
          exact (by exact_mod_cast this : 4 * ((j : ℝ) + 1) ≤ 10 * ((100 + d + q + n : ℕ) : ℝ)).trans h10k_le_U
        have h2j : 2 * ((j : ℝ) + 1) ≤ U := by linarith
        have hfac_le : (j.factorial : ℝ) ≤ U ^ j := by
          have h1 : j.factorial ≤ j ^ j := Nat.factorial_le_pow j
          have h2 : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast h1
          have hjU : (j : ℝ) ≤ U := le_trans (by exact_mod_cast (show j ≤ 100 + d + q + n by omega)) hU_ge_k
          exact h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg j) hjU j)
        have hbase_le : 4 * (j.factorial : ℝ) * ((j : ℝ) + 1) * U ^ (A + 1) ≤ U ^ (j * (A + 3)) := by
          have h1 : 4 * (j.factorial : ℝ) * ((j : ℝ) + 1) ≤ U * U ^ j := by
            have : 4 * (j.factorial : ℝ) * ((j : ℝ) + 1) = (4 * ((j : ℝ) + 1)) * (j.factorial : ℝ) := by ring
            rw [this]
            exact mul_le_mul h4j hfac_le (Nat.cast_nonneg _) hUpos.le
          calc 4 * (j.factorial : ℝ) * ((j : ℝ) + 1) * U ^ (A + 1)
              ≤ (U * U ^ j) * U ^ (A + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = U ^ (1 + j + (A + 1)) := by rw [← pow_succ',← pow_add]; congr 1; omega
            _ ≤ U ^ (j * (A + 3)) := by
                apply pow_le_pow_right₀ hU1
                have hA1' : A + 1 ≤ j * (A + 1) := Nat.le_mul_of_pos_left (A + 1) hj1
                have h2j' : 1 + j ≤ 2 * j := by omega
                have hsplit : j * (A + 3) = j * (A + 1) + 2 * j := by ring
                omega
        have hrpow_base : (4 * (j.factorial : ℝ) * ((j : ℝ) + 1) * U ^ (A + 1)) ^ ((j : ℝ)⁻¹) ≤ U ^ (A + 3) := by
          have h1 := Real.rpow_le_rpow (by positivity) hbase_le (inv_nonneg.mpr hjpos.le)
          have hrhs : (U ^ (j * (A + 3))) ^ ((j : ℝ)⁻¹) = U ^ (A + 3) := by
            rw [← Real.rpow_natCast,← Real.rpow_mul hUpos.le]
            have hexp : ((j * (A + 3) : ℕ) : ℝ) * (j : ℝ)⁻¹ = ((A + 3 : ℕ) : ℝ) := by
              push_cast; field_simp [hjpos.ne']
            rw [hexp,Real.rpow_natCast]
          exact h1.trans_eq hrhs
        have hrpow_eps : ε ^ ((j : ℝ)⁻¹) ≤ ε ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow_of_exponent_ge hε hε1.le
            (inv_anti₀ hjpos (by exact_mod_cast hj_le))
        calc 2 * ((j : ℝ) + 1) * ((4 * (j.factorial : ℝ) * ((j : ℝ) + 1) * U ^ (A + 1)) ^ ((j : ℝ)⁻¹) *
              ε ^ ((j : ℝ)⁻¹))
            ≤ U * (U ^ (A + 3) * ε ^ ((n : ℝ)⁻¹)) := by gcongr
          _ = U ^ (A + 4) * ε ^ ((n : ℝ)⁻¹) := by rw [← mul_assoc,← pow_succ']
    · rw [not_nonempty_iff_eq_empty.mp hne,measure_empty]; exact bot_le
  have hsum : liouville Ω {z : State d | GoodReturn Ω L ε q z ∧
      (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1,by omega⟩} ≤
      ∑ idx : CellIdx, (d : ℝ≥0∞) * volume (CellSet idx) := by
    refine (measure_mono hcover).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    exact Finset.sum_le_sum fun idx _ => liouville_stateChart_le hd Ω (CellSet idx)
  refine hsum.trans ?_
  have hcard_le : (Fintype.card CellIdx : ℝ) ≤ U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q) := by
    have hNc : (Nc : ℝ) ≤ U ^ (D₁ + 2) := by
      have h1 : (Nat.ceil (2 * U ^ (D₁ + 1)) : ℝ) < 2 * U ^ (D₁ + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (Nc : ℝ) ≤ 2 * U ^ (D₁ + 1) + 2 := by dsimp only [Nc]; push_cast; linarith
      have h3 : (2 : ℝ) ≤ 2 * U ^ (D₁ + 1) := by
        have : (1 : ℝ) ≤ U ^ (D₁ + 1) := one_le_pow₀ hU1; linarith
      have h4 : 4 * U ^ (D₁ + 1) ≤ U * U ^ (D₁ + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [pow_succ']; linarith
    have hNb : (Nb : ℝ) ≤ U ^ 22 := by
      have h1 : (Nat.ceil (U ^ 21) : ℝ) < U ^ 21 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (Nb : ℝ) ≤ U ^ 21 + 2 := by dsimp only [Nb]; push_cast; linarith
      have h3 : (2 : ℝ) ≤ 2 * U ^ 21 := by
        have : (1 : ℝ) ≤ U ^ 21 := one_le_pow₀ hU1; linarith
      have h4 : 3 * U ^ 21 ≤ U * U ^ 21 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [show (22 : ℕ) = 1 + 21 by decide,pow_add,pow_one]; linarith
    have hcard_eq : (Fintype.card CellIdx : ℝ) = (Nc : ℝ) ^ (2 * d - 1) * (Nb : ℝ) ^ q := by
      dsimp only [CellIdx]
      simp only [Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,Finset.prod_const,
        Finset.card_univ,Nat.cast_mul,Nat.cast_pow]
      have hdim : d + (d - 1) = 2 * d - 1 := by omega
      rw [hdim]
    rw [hcard_eq,pow_add,pow_mul,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hNc _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hNb _) (by positivity) (by positivity)
  calc ∑ idx : CellIdx, (d : ℝ≥0∞) * volume (CellSet idx)
      ≤ ∑ _idx : CellIdx, (d : ℝ≥0∞) * ENNReal.ofReal (U ^ (A + 4) * ε ^ ((n : ℝ)⁻¹)) :=
        Finset.sum_le_sum fun idx _ => mul_le_mul_right (hcell_vol idx) _
    _ = (Fintype.card CellIdx : ℝ≥0∞) * ((d : ℝ≥0∞) * ENNReal.ofReal (U ^ (A + 4) * ε ^ ((n : ℝ)⁻¹))) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ = ENNReal.ofReal ((Fintype.card CellIdx : ℝ) * (d : ℝ) * (U ^ (A + 4) * ε ^ ((n : ℝ)⁻¹))) := by
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        ac_rfl
    _ ≤ ENNReal.ofReal ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) * ε ^ ((n : ℝ)⁻¹)) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : (Fintype.card CellIdx : ℝ) * (d : ℝ) * (U ^ (A + 4) * ε ^ ((n : ℝ)⁻¹)) ≤
            U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q) * (d : ℝ) * (U ^ (A + 4) * ε ^ ((n : ℝ)⁻¹)) := by
          gcongr
        refine h1.trans_eq ?_
        rw [show (D₁ + 2) * (2 * d - 1) + 22 * q + A + 4 =
            ((D₁ + 2) * (2 * d - 1) + 22 * q) + (A + 4) by omega,pow_add]
        ring

/-- Single signed-chart sector bound for `GoodReturn` with last direction coordinate `≥ (√d)⁻¹`. -/
private theorem sector_goodReturn_bound {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (hj : Jet.Terminates d) {M : ℕ → ℕ} (hM : Majorants Ω M) :
    ∃ (L₀ : ℕ) (C₀ : ℝ), 2 ≤ L₀ ∧ 0 < C₀ ∧
      ∀ (L : ℕ), L₀ ≤ L → ∀ (ε : ℝ), 0 < ε → ε < 1 → C₀ * ε ≤ (L : ℝ)⁻¹ / 2 →
      ∀ q ∈ Icc 1 L,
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
  have hn : 1 ≤ n := Jet.index_positive (hj q hq1).1
  set A := sInf (Jet.exponents d q n)
  have hA : A ∈ Jet.exponents d q n := Nat.sInf_mem (hj q hq1).2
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

/-- Unconditional smooth return-tube bounds for Theorem D (Sections 14.3–14.6). -/
theorem smooth_tubes {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω) (hj : Jet.Terminates d)
    {M : ℕ → ℕ} (hM : Majorants Ω M) {β : ℝ} (hβ : 0 < β) :
    SmoothTubes Ω M β := by
  have hd : 2 ≤ d := hΩ.1
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have hchart : ∀ p : Fin d × Bool,
      ∃ (L₀ : ℕ) (C₀ : ℝ), 2 ≤ L₀ ∧ 0 < C₀ ∧
        ∀ (L : ℕ), L₀ ≤ L → ∀ (ε : ℝ), 0 < ε → ε < 1 → C₀ * ε ≤ (L : ℝ)⁻¹ / 2 →
        ∀ q ∈ Icc 1 L,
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
    sector_goodReturn_bound (domain_image_iso (axisPerm hd p.1 p.2) hΩ) hj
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
  refine ⟨C,hC_pos,?_⟩
  have htend := tendsto_log_mul_rpow_neg hβ
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_neg_atTop hβ).eventually (gt_mem_nhds one_pos),
    htend.eventually (gt_mem_nhds (show 0 < (2 * C₀)⁻¹ by positivity))] with t ht1 hε1 hlogε
  intro L hL
  have htpos : 0 < t := by linarith
  have hL2 : 2 ≤ L := hL.1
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
        have hLlog : (L : ℝ) ≤ Real.log t := hL.2
        have h1 : (L : ℝ) * t ^ (-β) < (2 * C₀)⁻¹ :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hLlog hε_pos.le) hlogε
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
      dsimp only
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

/-- Parameterized tube exponent power for any jet order `n` (matches `Jet.power d q` at `n = Jet.index d q`). -/
def _root_.Weyl.Jet.powerOf (d q n : ℕ) : ℕ :=
  let A := sInf (Jet.exponents d q n)
  let k := 100 + d + q + n
  let D₁ := 10 * A + 10 * n + 100
  k * ((D₁ + 5) * (2 * d - 1) + 25 * q + 3 * A + 10 * n + 100)

/-- Single signed-chart sector bound for `GoodReturn` with an arbitrary valid jet index `idx`. -/
private theorem sector_goodReturn_bound_of_index {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (idx : ℕ → ℕ) (hidx : ∀ q, 1 ≤ q → 1 ≤ idx q ∧ (Jet.exponents d q (idx q)).Nonempty)
    {M : ℕ → ℕ} (hM : Majorants Ω M) :
    ∃ (L₀ : ℕ) (C₀ : ℝ), 2 ≤ L₀ ∧ 0 < C₀ ∧
      ∀ (L : ℕ), L₀ ≤ L → ∀ (ε : ℝ), 0 < ε → ε < 1 → C₀ * ε ≤ (L : ℝ)⁻¹ / 2 →
      ∀ q ∈ Icc 1 L,
        let n := idx q
        let A := sInf (Jet.exponents d q n)
        let k := 100 + d + q + n
        let D₁ := 10 * A + 10 * n + 100
        let U : ℝ := (base M n L : ℝ) ^ k
        liouville Ω {z : State d | GoodReturn Ω L ε q z ∧
            (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1, by have := hΩ.1; omega⟩} ≤
          ENNReal.ofReal ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
            ε ^ ((n : ℝ)⁻¹)) := by
  obtain ⟨hM_mono, hM2, ρ, hρ_pos, hbd⟩ := hM
  obtain ⟨rCol, CCol, MCol, hbCol⟩ := Collar.uniform hΩ
  obtain ⟨cΩ, hcΩ_pos, _, hsp⟩ := Charge.spacing hΩ hbCol
  obtain ⟨RΩ0, hRΩ0⟩ := hΩ.2.2.2.1.subset_closedBall (0 : V d)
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
  refine ⟨L₀, 1 + D, le_max_left _ _, by positivity, fun L hL ε hε hε1 hsmall q hq => ?_⟩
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
  set n := idx q
  have hn : 1 ≤ n := (hidx q hq1).1
  set A := sInf (Jet.exponents d q n)
  have hA : A ∈ Jet.exponents d q n := Nat.sInf_mem (hidx q hq1).2
  set k := 100 + d + q + n
  set R : ℝ := (base M n L : ℝ)
  set U : ℝ := R ^ k
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hM_ge2 : (2 : ℝ) ≤ (M (n + 2) : ℝ) := by exact_mod_cast hM2 (n + 2)
  have hR_eq : R = (L : ℝ) ^ 4 * (M (n + 2) : ℝ) := by
    dsimp only [R, base]; push_cast; rfl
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

/-- Parameterized smooth return-tube bounds for any valid jet index `idx` (covers both
the sharp default `Jet.sharpIndex d` and the alternative `Jet.index d`). -/
theorem smooth_tubes_of_index {d : ℕ} {Ω : Set (V d)} (hΩ : Domain Ω)
    (idx : ℕ → ℕ) (hidx : ∀ q, 1 ≤ q → 1 ≤ idx q ∧ (Jet.exponents d q (idx q)).Nonempty)
    {M : ℕ → ℕ} (hM : Majorants Ω M) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ L ∈ admissibleTimes t,
      TubeBound Ω L (t ^ (-β)) (C / L)
        (fun q => term M (idx q) (Jet.powerOf d q (idx q)) β t L) := by
  have hd : 2 ≤ d := hΩ.1
  have : IsFiniteMeasure (liouville Ω) := finite_liouville hΩ.2.2.2.1
  have hchart : ∀ p : Fin d × Bool,
      ∃ (L₀ : ℕ) (C₀ : ℝ), 2 ≤ L₀ ∧ 0 < C₀ ∧
        ∀ (L : ℕ), L₀ ≤ L → ∀ (ε : ℝ), 0 < ε → ε < 1 → C₀ * ε ≤ (L : ℝ)⁻¹ / 2 →
        ∀ q ∈ Icc 1 L,
          let n := idx q
          let A := sInf (Jet.exponents d q n)
          let k := 100 + d + q + n
          let D₁ := 10 * A + 10 * n + 100
          let U : ℝ := (base M n L : ℝ) ^ k
          liouville (axisPerm hd p.1 p.2 '' Ω)
            {z : State d | GoodReturn (axisPerm hd p.1 p.2 '' Ω) L ε q z ∧
              (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1, by omega⟩} ≤
            ENNReal.ofReal ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
              ε ^ ((n : ℝ)⁻¹)) := fun p =>
    sector_goodReturn_bound_of_index (domain_image_iso (axisPerm hd p.1 p.2) hΩ) idx hidx
      (majorants_image_axisPerm hd p.1 p.2 hM)
  choose Lc Cc hLc2 hCcpos hchart_bd using hchart
  obtain ⟨Kcol, hKcol_ne, hcol_ev⟩ := Collar.collar_loss hΩ
  obtain ⟨a₀, ha₀_pos, hcol_a⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hcol_ev)
  let Lcol : ℕ := Nat.ceil (1 / a₀) + 2
  let L₀ : ℕ := max Lcol (Finset.univ.sup Lc)
  have hL₀2 : 2 ≤ L₀ := by
    have : 2 ≤ Lcol := by dsimp only [Lcol]; omega
    exact this.trans (le_max_left _ _)
  let C₀ : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, by omega⟩, false)⟩) Cc
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (hCcpos (⟨0, by omega⟩, false)) (Finset.le_sup' Cc (Finset.mem_univ _))
  let C : ℝ := max 1 (max (3 * Kcol.toReal) ((L₀ : ℝ) * (liouville Ω).real univ))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  have htend := tendsto_log_mul_rpow_neg hβ
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_neg_atTop hβ).eventually (gt_mem_nhds one_pos),
    htend.eventually (gt_mem_nhds (show 0 < (2 * C₀)⁻¹ by positivity))] with t ht1 hε1 hlogε
  intro L hL
  have htpos : 0 < t := by linarith
  have hL2 : 2 ≤ L := hL.1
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
    have hcol := hcol_a (by simpa [Real.dist_eq, abs_of_pos ha_pos] using ha_lt) ha_pos
    let E : Set (State d) := {z | sd Ω z.1 ≤ a} ∪ Collar.visits Ω 0 L a
    refine ⟨E, ?_, fun q hq => ?_⟩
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
          rw [← ENNReal.ofReal_pow ha_pos.le, ← ENNReal.ofReal_mul (by linarith)]
          apply ENNReal.ofReal_le_ofReal
          calc ((L : ℝ) + a - 0) * a ^ 2 ≤ (2 * (L : ℝ)) * a ^ 2 :=
                mul_le_mul_of_nonneg_right hLa (sq_nonneg a)
            _ = 2 * ((L : ℝ) * a) * a := by ring
            _ = 2 * a := by dsimp only [a]; rw [mul_inv_cancel₀ hL_pos.ne', mul_one]
        rw [mul_assoc]; exact mul_le_mul_right h1 _
      have hE_tot : liouville Ω E ≤ Kcol * ENNReal.ofReal (3 * a) := by
        refine hE_le.trans ((add_le_add le_rfl hterm2).trans ?_)
        rw [← mul_add, ← ENNReal.ofReal_add ha_pos.le (by positivity)]
        exact le_of_eq (by ring_nf)
      have hreal : (liouville Ω).real E ≤ Kcol.toReal * (3 * a) := by
        rw [measureReal_def]
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hKcol_ne ENNReal.ofReal_ne_top) hE_tot
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      have h3K : 3 * Kcol.toReal ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc (liouville Ω).real E ≤ (3 * Kcol.toReal) * a := by linarith
        _ ≤ C * a := mul_le_mul_of_nonneg_right h3K ha_pos.le
        _ = C / (L : ℝ) := by dsimp only [a]; rw [div_eq_mul_inv]
    · have hsmall_p : ∀ p : Fin d × Bool, Cc p * t ^ (-β) ≤ (L : ℝ)⁻¹ / 2 := by
        intro p
        have hCp : Cc p ≤ C₀ := Finset.le_sup' Cc (Finset.mem_univ p)
        have hLlog : (L : ℝ) ≤ Real.log t := hL.2
        have h1 : (L : ℝ) * t ^ (-β) < (2 * C₀)⁻¹ :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hLlog hε_pos.le) hlogε
        have h2 : 2 * C₀ * ((L : ℝ) * t ^ (-β)) < 1 := by
          have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * C₀)
          rwa [mul_inv_cancel₀ (by positivity)] at this
        have h3 : C₀ * t ^ (-β) ≤ (L : ℝ)⁻¹ / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← mul_le_mul_iff_right₀ hL_pos,
            mul_inv_cancel₀ hL_pos.ne']
          linarith
        exact (mul_le_mul_of_nonneg_right hCp hε_pos.le).trans h3
      have hcov_all : nearSection Ω L (t ^ (-β)) q \ E ⊆
          ⋃ p : Fin d × Bool,
            isoState (axisPerm hd p.1 p.2) ⁻¹'
              {z : State d | GoodReturn (axisPerm hd p.1 p.2 '' Ω) L (t ^ (-β)) q z ∧
                (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1, by omega⟩} := by
        intro z hz
        have hzG : GoodReturn Ω L (t ^ (-β)) q z :=
          nearSection_diff_collar_subset_goodReturn hΩ L q (t ^ (-β)) hz
        obtain ⟨k, neg, hlast⟩ := exists_axisPerm_pos hd z.2
        exact mem_iUnion.mpr ⟨(k, neg), goodReturn_iso (axisPerm hd k neg) hzG, hlast⟩
      set n := idx q
      set A := sInf (Jet.exponents d q n)
      set k := 100 + d + q + n
      set D₁ := 10 * A + 10 * n + 100
      set U : ℝ := (base M n L : ℝ) ^ k
      have hterm_p : ∀ p : Fin d × Bool,
          liouville Ω (isoState (axisPerm hd p.1 p.2) ⁻¹'
            {z : State d | GoodReturn (axisPerm hd p.1 p.2 '' Ω) L (t ^ (-β)) q z ∧
              (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1, by omega⟩}) ≤
          ENNReal.ofReal ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
            (t ^ (-β)) ^ ((n : ℝ)⁻¹)) := by
        intro p
        let Q := axisPerm hd p.1 p.2
        have hmp := isoState_preserving Q Ω
        let S := {z : State d | GoodReturn (Q '' Ω) L (t ^ (-β)) q z ∧
          (Real.sqrt d)⁻¹ ≤ z.2.val ⟨d - 1, by omega⟩}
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
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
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
        rw [← Real.rpow_mul htpos.le, div_eq_mul_inv]
      have hpow_eq : U ^ ((D₁ + 5) * (2 * d - 1) + 25 * q + 3 * A + 10 * n + 100) =
          (base M n L : ℝ) ^ Jet.powerOf d q n := by
        dsimp only [U, Jet.powerOf]
        rw [← pow_mul]
      have hreal : (liouville Ω).real (nearSection Ω L (t ^ (-β)) q \ E) ≤
          (2 * d : ℝ) * ((d : ℝ) * U ^ ((D₁ + 2) * (2 * d - 1) + 22 * q + A + 4) *
            (t ^ (-β)) ^ ((n : ℝ)⁻¹)) := by
        rw [measureReal_def]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_enn
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1
      refine hreal.trans ?_
      dsimp only
      unfold term
      rw [← hrpow_eq, ← hpow_eq]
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
    refine ⟨Set.univ, ?_, fun q _ => ?_⟩
    · have h1 : (L₀ : ℝ) * (liouville Ω).real univ ≤ C :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [le_div_iff₀ hL_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right hLlt (measureReal_nonneg (μ := liouville Ω) (s := univ))).trans h1
    · rw [sdiff_univ, measureReal_empty]
      unfold term; positivity

end Tubes
end Weyl
