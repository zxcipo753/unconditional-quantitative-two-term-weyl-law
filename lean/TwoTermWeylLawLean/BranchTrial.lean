module

public import TwoTermWeylLawLean.InputPlane
public import TwoTermWeylLawLean.FirstContactRank

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open Variation

variable {d q n : ℕ} {U : ℝ} {T : Branch d}

theorem graph_eq (hd : 1 ≤ d) (ξ : V (d-1)) :
    graph (d := d) ξ = horizontal d ξ + vertical hd := by
  ext i
  by_cases hi : i.val = d-1
  · simp [graph,horizontal_apply,vertical,axis,hi,coord,Fin.ext_iff]
  · simp [graph,horizontal_apply,vertical,axis,hi,coord,Fin.ext_iff]

theorem horizontal_norm_sq (hd : 1 ≤ d) (ξ : V (d-1)) :
    ‖horizontal d ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have he : ∑ i : Fin d, ‖horizontal d ξ i‖ ^ 2 =
      ∑ i : Fin (d-1), ‖horizontal d ξ ⟨i.val,by omega⟩‖ ^ 2 +
      ‖horizontal d ξ ⟨d-1,by omega⟩‖ ^ 2 := by
    have hs := Fin.sum_univ_castSucc (n := d-1)
      (fun i : Fin (d-1+1) => ‖horizontal d ξ ⟨i.val,by omega⟩‖ ^ 2)
    have heq : (∑ i : Fin d, ‖horizontal d ξ i‖ ^ 2) =
        ∑ i : Fin (d-1+1), ‖horizontal d ξ ⟨i.val,by omega⟩‖ ^ 2 := by
      refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i => ?_
      simp
    rw [heq,hs]
    rfl
  rw [he]
  have hz : horizontal d ξ ⟨d-1,by omega⟩ = 0 := by
    simp [horizontal_apply,coord]
  rw [hz,norm_zero,zero_pow two_ne_zero,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [horizontal_apply,coord,i.isLt]

theorem graph_norm_sq (hd : 1 ≤ d) (ξ : V (d-1)) :
    ‖graph (d := d) ξ‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
  rw [graph_eq hd,norm_add_sq_real,horizontal_norm_sq hd]
  have ho : ⟪horizontal d ξ,vertical hd⟫ = 0 := by
    rw [real_inner_comm,vertical_dot hd,rear_horizontal]
  have hv : ‖vertical hd‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,vertical_dot hd,rear_vertical]
  rw [ho,hv]
  ring

theorem initial_smooth (hd : 1 ≤ d) : ContDiff ℝ ∞ (initial (d := d)) := by
  have h1 : ContDiff ℝ ∞ (fun ξ : V (d-1) => 1 + ‖ξ‖ ^ 2) :=
    contDiff_const.add (contDiff_id.norm_sq ℝ)
  have hpos : ∀ ξ : V (d-1), 1 + ‖ξ‖ ^ 2 ≠ 0 := fun ξ => by positivity
  have hs : ContDiff ℝ ∞ (fun ξ : V (d-1) => (Real.sqrt (1 + ‖ξ‖ ^ 2))⁻¹) :=
    (h1.sqrt hpos).inv fun ξ => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg : ContDiff ℝ ∞ (graph (d := d)) := by
    have : graph (d := d) = fun ξ => horizontal d ξ + vertical hd := funext (graph_eq hd)
    rw [this]
    exact (horizontal d).contDiff.add contDiff_const
  exact hs.smul hg

theorem initial_unit (hd : 1 ≤ d) (ξ : V (d-1)) :
    ⟪initial (d := d) ξ,initial (d := d) ξ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,initial,norm_smul,mul_pow,Real.norm_eq_abs,abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (by positivity),graph_norm_sq hd]
  exact inv_mul_cancel₀ (by positivity)

theorem initial_rear (hd : 1 ≤ d) (ξ : V (d-1)) :
    last (initial (d := d) ξ) = (Real.sqrt (1 + ‖ξ‖ ^ 2))⁻¹ := by
  rw [← rear_apply,initial,map_smul,graph_eq hd,map_add,rear_horizontal,rear_vertical,
    zero_add,smul_eq_mul,mul_one]

theorem initial_front (hd : 1 ≤ d) (ξ : V (d-1)) :
    dropLast (initial (d := d) ξ) = last (initial (d := d) ξ) • ξ := by
  rw [initial_rear hd,← front_apply,initial,map_smul,graph_eq hd,map_add,front_horizontal,
    front_vertical,add_zero]

theorem reflect_unit {u g : V d} (hu : ⟪u,u⟫ = 1) (hg : g ≠ 0) :
    let v := u - (2 * ⟪u,g⟫ / ‖g‖ ^ 2) • g
    ⟪v,v⟫ = 1 := by
  intro v
  have hgn : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hgg : ⟪g,g⟫ = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
  simp only [v,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm g u,hu,hgg]
  field_simp [hgn]
  ring

theorem box.u_smooth (hd : 1 ≤ d) (hB : box T q n U) (i : ℕ) (hi : i ≤ q) :
    ContDiffAt ℝ ∞ (T.u i) T.z := by
  cases i with
  | zero =>
    have h0 : ContDiffAt ℝ ∞ (fun w => initial (d := d) (slope d w)) T.z := by
      have : (fun w => initial (d := d) (slope d w)) = fun w => initial (d := d) (slopeMap d w) :=
        funext fun w => by rw [slope_eq]
      rw [this]
      exact (initial_smooth hd).contDiffAt.comp T.z (slopeMap d).contDiff.contDiffAt
    exact h0.congr_of_eventuallyEq hB.2.2.1
  | succ i =>
    exact (hB.2.2.2 (i+1) ⟨Nat.succ_pos _,hi⟩).2.2.2.2.2.2.2.2.2.1

theorem box.u_unit (hd : 1 ≤ d) (hB : box T q n U) (i : ℕ) (hi : i ≤ q) :
    ∀ᶠ w in 𝓝 T.z, ⟪T.u i w,T.u i w⟫ = 1 := by
  induction i with
  | zero =>
    exact hB.2.2.1.mono fun w hw => by rw [hw]; exact initial_unit hd _
  | succ i ih =>
    have hstep := hB.2.2.2 (i+1) ⟨Nat.succ_pos _,hi⟩
    have hg0 : gradient (T.r (i+1)) (T.P (i+1) T.z) ≠ 0 := by
      intro h0
      have h1 := hstep.2.2.1
      rw [h0,norm_zero] at h1
      exact zero_ne_one h1
    have hgc : ContinuousAt (fun w => gradient (T.r (i+1)) (T.P (i+1) w)) T.z := by
      have hr : ContDiff ℝ ∞ (gradient (T.r (i+1))) :=
        ((InnerProductSpace.toDual ℝ (V d)).symm.contDiff).comp
          (hstep.1.smooth.fderiv_right (m := ∞) (by simp))
      exact hr.continuous.continuousAt.comp
        (hstep.2.2.2.2.2.2.2.2.1.continuousAt)
    have hgn : ∀ᶠ w in 𝓝 T.z, gradient (T.r (i+1)) (T.P (i+1) w) ≠ 0 :=
      hgc.eventually_ne hg0
    filter_upwards [ih (Nat.le_of_succ_le hi),hstep.2.2.2.2.2.2.2.2.2.2,hgn] with w hu hw hg
    rw [hw.2.2]
    exact reflect_unit hu hg

theorem box.closing_smooth (hd : 1 ≤ d) (hq : 1 ≤ q) (hB : box T q n U) :
    ContDiffAt ℝ ∞ (T.closing q) T.z := by
  have hP1 := (hB.2.2.2 1 ⟨le_rfl,hq⟩).2.2.2.2.2.2.2.2.1
  have hPq := (hB.2.2.2 q ⟨hq,le_rfl⟩).2.2.2.2.2.2.2.2.1
  have huq := hB.u_smooth hd q le_rfl
  exact (hP1.sub hPq).inner ℝ huq

theorem box.defect_smooth (hd : 1 ≤ d) (hq : 1 ≤ q) (hB : box T q n U) :
    ContDiffAt ℝ ∞ (T.defect q) T.z := by
  have hP1 := (hB.2.2.2 1 ⟨le_rfl,hq⟩).2.2.2.2.2.2.2.2.1
  have hPq := (hB.2.2.2 q ⟨hq,le_rfl⟩).2.2.2.2.2.2.2.2.1
  have hu0 := hB.u_smooth hd 0 (Nat.zero_le _)
  have huq := hB.u_smooth hd q le_rfl
  have hc := hB.closing_smooth hd hq
  exact (huq.sub hu0).prodMk ((hP1.sub hPq).sub (hc.smul huq))

def branchSlice (T : Branch d) (s : Lines d) : Input d := T.z + plane d s

theorem branchSlice_smooth (T : Branch d) : ContDiff ℝ ∞ (branchSlice T) :=
  contDiff_const.add (plane d).contDiff

theorem branchSlice_zero (T : Branch d) : branchSlice T 0 = T.z := by
  simp [branchSlice]

def branchTrial (T : Branch d) (q : ℕ) : Trial d where
  P i s := T.P i (branchSlice T s)
  u i s := T.u i (branchSlice T s)
  l i s := if i = q then T.closing q (branchSlice T s) else T.l i (branchSlice T s)
  a s := slope d (branchSlice T s)
  b s := dropLast (position d (branchSlice T s)) -
    last (position d T.z) • slope d (branchSlice T s)

theorem comp_branchSlice_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Input d → F} (hg : ContDiffAt ℝ ∞ g T.z) :
    ContDiffAt ℝ ∞ (fun s => g (branchSlice T s)) 0 := by
  have hg' : ContDiffAt ℝ ∞ g (branchSlice T 0) := by rw [branchSlice_zero]; exact hg
  exact hg'.comp 0 (branchSlice_smooth T).contDiffAt

theorem branchTrial_chart_bijective (T : Branch d) (q : ℕ) :
    Function.Bijective (fderiv ℝ (fun s => ((branchTrial T q).a s,(branchTrial T q).b s)) 0) := by
  let c := last (position d T.z)
  let L₁ : Lines d →L[ℝ] V (d-1) := angleDir d
  let L₂ : Lines d →L[ℝ] V (d-1) := interceptDir d - c • angleDir d
  have ha : (branchTrial T q).a = fun s => slopeMap d T.z + L₁ s := by
    funext s
    simp only [branchTrial,slope_eq,branchSlice,map_add,plane_slope,L₁]
  have hb : (branchTrial T q).b =
      fun s => (front d (posMap d T.z) - c • slopeMap d T.z) + L₂ s := by
    funext s
    have hL2 : L₂ s = interceptDir d s - c • angleDir d s := rfl
    rw [hL2]
    simp only [branchTrial,← front_apply,position_eq,slope_eq,branchSlice,map_add,
      plane_front,plane_slope,smul_add,c]
    abel
  have hd : HasFDerivAt (fun s => ((branchTrial T q).a s,(branchTrial T q).b s))
      (L₁.prod L₂) 0 := by
    rw [ha,hb]
    exact (L₁.hasFDerivAt.const_add _).prodMk (L₂.hasFDerivAt.const_add _)
  rw [hd.fderiv]
  have hinj : Function.Injective (L₁.prod L₂).toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have h1 : angleDir d x = 0 := congrArg Prod.fst hx
    have h2 : interceptDir d x - c • angleDir d x = 0 := congrArg Prod.snd hx
    rw [h1,smul_zero,sub_zero] at h2
    exact lines_inj (h1.trans (map_zero _).symm) (h2.trans (map_zero _).symm)
  have hdim : Module.finrank ℝ (Lines d) = Module.finrank ℝ (V (d-1) × V (d-1)) := by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,two_mul]
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

theorem branchTrial_normal_germ (hB : box T q n U)
    (i : ℕ) (hi : i ∈ Icc 1 q) (k : Fin (2*(d-1))) :
    let R := branchTrial T q
    (fun s => ⟪R.jump i s,fderiv ℝ (R.P i) s (axis k)⟫) =ᶠ[𝓝 0] fun _ => 0 := by
  intro R
  have hstep := hB.2.2.2 i hi
  have hslice : ContinuousAt (branchSlice T) 0 := (branchSlice_smooth T).continuous.continuousAt
  have hP : ContDiffAt ℝ ∞ (R.P i) 0 :=
    comp_branchSlice_smooth hstep.2.2.2.2.2.2.2.2.1
  have hP1 : ContDiffAt ℝ 1 (R.P i) 0 := hP.of_le (by simp)
  have hloc : ∀ᶠ s in 𝓝 0, T.r i (R.P i s) = 0 ∧
      T.u i (branchSlice T s) = T.u (i-1) (branchSlice T s) -
        (2 * ⟪T.u (i-1) (branchSlice T s),gradient (T.r i) (R.P i s)⟫ /
          ‖gradient (T.r i) (R.P i s)‖ ^ 2) • gradient (T.r i) (R.P i s) := by
    have hev := hslice.eventually (by rw [branchSlice_zero]; exact hstep.2.2.2.2.2.2.2.2.2.2)
    exact hev.mono fun s hs => ⟨hs.1,hs.2.2⟩
  have hrz : (T.r i ∘ R.P i) =ᶠ[𝓝 0] fun _ => 0 := hloc.mono fun s hs => hs.1
  filter_upwards [hloc,hP1.eventually (by simp),hrz.fderiv (𝕜 := ℝ)] with s hs hPd hfd
  have hcomp := (hstep.1.smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp s
    (hPd.differentiableAt one_ne_zero).hasFDerivAt
  rw [hcomp.fderiv,(hasFDerivAt_const (0 : ℝ) s).fderiv] at hfd
  have hgrad : ⟪gradient (T.r i) (R.P i s),fderiv ℝ (R.P i) s (axis k)⟫ = 0 := by
    have hv := DFunLike.congr_fun hfd (axis k)
    change fderiv ℝ (T.r i) (R.P i s) (fderiv ℝ (R.P i) s (axis k)) = 0 at hv
    simpa [gradient,InnerProductSpace.toDual_symm_apply] using hv
  have hjump : R.jump i s =
      (2 * ⟪T.u (i-1) (branchSlice T s),gradient (T.r i) (R.P i s)⟫ /
        ‖gradient (T.r i) (R.P i s)‖ ^ 2) • gradient (T.r i) (R.P i s) := by
    change T.u (i-1) (branchSlice T s) - T.u i (branchSlice T s) = _
    rw [hs.2,sub_sub_cancel]
  rw [hjump,real_inner_smul_left,hgrad,mul_zero]

theorem branchTrial_germs (hd : 2 ≤ d) (hq : 1 ≤ q) (hU : 0 < U) (hB : box T q n U)
    (hclose : U⁻¹ ≤ T.closing q T.z)
    (hflat : same n (fun s => T.defect q (branchSlice T s)) (fun _ => (0,0))) :
    Germs q n (branchTrial T q) := by
  have hd1 : 1 ≤ d := by omega
  let R := branchTrial T q
  have hslice_c : ContinuousAt (branchSlice T) 0 := (branchSlice_smooth T).continuous.continuousAt
  have ha_s : ContDiffAt ℝ ∞ R.a 0 := by
    have : R.a = fun s => slopeMap d (branchSlice T s) := funext fun s => slope_eq _
    rw [this]
    exact comp_branchSlice_smooth (slopeMap d).contDiff.contDiffAt
  have hb_s : ContDiffAt ℝ ∞ R.b 0 := by
    have : R.b = fun s => front d (posMap d (branchSlice T s)) -
        last (position d T.z) • slopeMap d (branchSlice T s) :=
      funext fun s => by simp [R,branchTrial,front_apply,position_eq,slope_eq]
    rw [this]
    have h1 : ContDiffAt ℝ ∞ (fun s => front d (posMap d (branchSlice T s))) 0 :=
      comp_branchSlice_smooth ((front d).contDiff.comp (posMap d).contDiff).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun s => slopeMap d (branchSlice T s)) 0 :=
      comp_branchSlice_smooth (slopeMap d).contDiff.contDiffAt
    exact h1.sub (h2.const_smul _)
  have hu_s : ∀ i ≤ q, ContDiffAt ℝ ∞ (R.u i) 0 := fun i hi =>
    comp_branchSlice_smooth (hB.u_smooth hd1 i hi)
  have hP_s : ∀ i ∈ Icc 1 q, ContDiffAt ℝ ∞ (R.P i) 0 := fun i hi =>
    comp_branchSlice_smooth (hB.2.2.2 i hi).2.2.2.2.2.2.2.2.1
  have hl_s : ∀ i ∈ Icc 1 q, ContDiffAt ℝ ∞ (R.l i) 0 := fun i hi => by
    unfold R branchTrial
    dsimp only
    split
    · exact comp_branchSlice_smooth (hB.closing_smooth hd1 hq)
    · rename_i hne
      have hi' : i + 1 ∈ Icc 1 q := ⟨by omega,by have := hi.2; omega⟩
      have hs := (hB.2.2.2 (i+1) hi').2.2.2.2.2.2.2.1
      rw [Nat.add_sub_cancel] at hs
      exact comp_branchSlice_smooth hs
  have hF_s : ContDiffAt ℝ ∞ (fun s => T.defect q (branchSlice T s)) 0 :=
    comp_branchSlice_smooth (hB.defect_smooth hd1 hq)
  have hF1 : same n (fun s => R.u q s - R.u 0 s) (fun _ => 0) :=
    (Match.mk hF_s contDiffAt_const hflat).map (A := Prod.fst) contDiffAt_fst |>.eqs
  have hF2 : same n (fun s => R.P 1 s - R.P q s - T.closing q (branchSlice T s) • R.u q s)
      (fun _ => 0) :=
    (Match.mk hF_s contDiffAt_const hflat).map (A := Prod.snd) contDiffAt_snd |>.eqs
  have hclose_eq : same n (R.u q) (R.u 0) := by
    have hm := (Match.mk ((hu_s q le_rfl).sub (hu_s 0 (Nat.zero_le _))) contDiffAt_const hF1).add
      (Match.refl (hu_s 0 (Nat.zero_le _)))
    simpa [sub_add_cancel,zero_add] using hm.eqs
  have hlast_pos : ∀ s, last (position d (branchSlice T s)) = last (position d T.z) := fun s => by
    rw [← rear_apply,position_eq,branchSlice,map_add,map_add,plane_rear,add_zero,← position_eq,
      rear_apply]
  have hu0_ev : ∀ᶠ s in 𝓝 0, R.u 0 s = initial (d := d) (R.a s) := by
    have hev := hslice_c.eventually (by rw [branchSlice_zero]; exact hB.2.2.1)
    exact hev
  have hP1_ev : ∀ᶠ s in 𝓝 0, R.P 1 s = position d (branchSlice T s) +
      T.l 0 (branchSlice T s) • R.u 0 s := by
    have h1 := (hB.2.2.2 1 ⟨le_rfl,hq⟩).2.2.2.2.2.2.2.2.2.2
    have hev := hslice_c.eventually (by rw [branchSlice_zero]; exact h1)
    exact hev.mono fun s hs => by simpa [R,branchTrial] using hs.2.1
  refine ⟨ha_s,hb_s,hu_s,hP_s,hl_s,?_,hclose_eq,?_,?_,?_,branchTrial_chart_bijective T q,
    ?_,?_,?_,?_⟩
  · intro i hi
    have hev := hslice_c.eventually (by rw [branchSlice_zero]; exact hB.u_unit hd1 i hi)
    exact (Match.germ ((hu_s i hi).inner ℝ (hu_s i hi)) hev).eqs
  · have hev : (fun s => dropLast (R.u 0 s)) =ᶠ[𝓝 0] fun s => last (R.u 0 s) • R.a s :=
      hu0_ev.mono fun s hs => by dsimp only; rw [hs]; exact initial_front hd1 _
    exact (Match.germ ((front d).contDiff.contDiffAt.comp 0 (hu_s 0 (Nat.zero_le _))) hev).eqs
  · have hev : (fun s => dropLast (R.P 1 s)) =ᶠ[𝓝 0]
        fun s => R.b s + last (R.P 1 s) • R.a s := by
      filter_upwards [hu0_ev,hP1_ev] with s hu hP
      have hdrop : dropLast (R.P 1 s) = dropLast (position d (branchSlice T s)) +
          T.l 0 (branchSlice T s) • dropLast (R.u 0 s) := by
        rw [← front_apply,hP,map_add,map_smul,front_apply,front_apply]
      have hlast : last (R.P 1 s) = last (position d T.z) +
          T.l 0 (branchSlice T s) * last (R.u 0 s) := by
        rw [← rear_apply,hP,map_add,map_smul,rear_apply,rear_apply,hlast_pos,smul_eq_mul]
      rw [hdrop,hu,initial_front hd1,← hu,hlast,add_smul,mul_smul]
      change dropLast (position d (branchSlice T s)) + _ =
        (dropLast (position d (branchSlice T s)) - last (position d T.z) • R.a s) + _
      abel
    exact (Match.germ ((front d).contDiff.contDiffAt.comp 0 (hP_s 1 ⟨le_rfl,hq⟩)) hev).eqs
  · have h0 : R.u 0 0 = initial (d := d) (R.a 0) := hu0_ev.self_of_nhds
    rw [h0,initial_rear hd1]
    exact inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  · intro i hi
    by_cases hiq : i = q
    · subst i
      simp only [ite_true]
      have hcl : R.l q = fun s => T.closing q (branchSlice T s) := by
        funext s; simp [R,branchTrial]
      rw [hcl]
      have hcs : ContDiffAt ℝ ∞ (fun s => T.closing q (branchSlice T s)) 0 :=
        comp_branchSlice_smooth (hB.closing_smooth hd1 hq)
      have hm := (Match.mk (((hP_s 1 ⟨le_rfl,hq⟩).sub (hP_s q ⟨hq,le_rfl⟩)).sub
        (hcs.smul (hu_s q le_rfl))) contDiffAt_const hF2).add
        (Match.refl (hcs.smul (hu_s q le_rfl)))
      simpa [sub_add_cancel,zero_add] using hm.eqs
    · simp only [hiq,ite_false]
      have hi1 : i + 1 ∈ Icc 1 q := ⟨by omega,by have := hi.2; omega⟩
      have hstep := (hB.2.2.2 (i+1) hi1).2.2.2.2.2.2.2.2.2.2
      have hev := hslice_c.eventually (by rw [branchSlice_zero]; exact hstep)
      have he : (fun s => R.P (i+1) s - R.P i s) =ᶠ[𝓝 0] fun s => R.l i s • R.u i s :=
        hev.mono fun s hs => by
          dsimp only
          have hne : i + 1 ≠ 1 := by have := hi.1; omega
          have hp := hs.2.1
          rw [ite_eq_right hne,Nat.add_sub_cancel] at hp
          have hli : R.l i s = T.l i (branchSlice T s) := by simp [R,branchTrial,hiq]
          rw [hli]
          change T.P (i+1) (branchSlice T s) - T.P i (branchSlice T s) = _
          rw [hp,add_sub_cancel_left]
          rfl
      exact (Match.germ ((hP_s (i+1) hi1).sub (hP_s i hi)) he).eqs
  · intro i hi k
    have hJ : ContDiffAt ℝ ∞ (R.jump i) 0 :=
      (hu_s (i-1) ((Nat.sub_le i 1).trans hi.2)).sub (hu_s i hi.2)
    have ht := (hP_s i hi).fderiv_right (m := ∞) (by simp)
    exact (Match.germ (hJ.inner ℝ (ht.clm_apply contDiffAt_const))
      (branchTrial_normal_germ hB i hi k)).eqs
  · intro i hi
    have hinv : 0 < U⁻¹ := inv_pos.mpr hU
    dsimp only [branchTrial]
    split
    · rw [branchSlice_zero]
      exact lt_of_lt_of_le hinv hclose
    · rename_i hne
      have hi1 : i + 1 ∈ Icc 1 q := ⟨by omega,by have := hi.2; omega⟩
      have hl := (hB.2.2.2 (i+1) hi1).2.2.2.2.1
      rw [Nat.add_sub_cancel] at hl
      rw [branchSlice_zero]
      exact lt_of_lt_of_le hinv hl
  · intro i hi
    have hstep := hB.2.2.2 i hi
    have h0 := hstep.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    have hj : R.jump i 0 =
        (2 * ⟪T.u (i-1) T.z,gradient (T.r i) (T.P i T.z)⟫) • gradient (T.r i) (T.P i T.z) := by
      change T.u (i-1) (branchSlice T 0) - T.u i (branchSlice T 0) = _
      rw [branchSlice_zero,h0.2.2,hstep.2.2.1,one_pow,div_one,sub_sub_cancel]
    rw [hj,norm_smul,hstep.2.2.1,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos two_pos]
    have hpos : 0 < |⟪T.u (i-1) T.z,gradient (T.r i) (T.P i T.z)⟫| :=
      lt_of_lt_of_le (inv_pos.mpr hU) hstep.2.2.2.2.2.2.1
    positivity

theorem branchTrial_feasible (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n) (hU : 0 < U)
    (hB : box T q n U) (hclose : U⁻¹ ≤ T.closing q T.z)
    (hflat : same n (fun s => T.defect q (branchSlice T s)) (fun _ => (0,0))) :
    feasible d q n := by
  have g := branchTrial_germs hd hq hU hB hclose hflat
  have hs : ∀ i ∈ Icc 1 q, ∀ k, same 1
      (fun s => ⟪(branchTrial T q).jump i s,fderiv ℝ ((branchTrial T q).P i) s (axis k)⟫)
      (fun _ => 0) := fun i hi k => by
    have hJ : ContDiffAt ℝ ∞ ((branchTrial T q).jump i) 0 :=
      (g.u (i-1) ((Nat.sub_le i 1).trans hi.2)).sub (g.u i hi.2)
    have ht := (g.P i hi).fderiv_right (m := ∞) (by simp)
    exact (Match.germ (hJ.inner ℝ (ht.clm_apply contDiffAt_const))
      (branchTrial_normal_germ hB i hi k)).eqs
  have hc := g.contacts_of_normal hq hn hs
  have hv : Valid q n (branchTrial T q) :=
    ⟨g.a,g.b,g.u,g.P,g.l,g.unit,g.close,g.angle,g.base,g.nz,g.invertible,g.edge,
      g.normal,g.pos,g.jump,hc.rank⟩
  exact hv.feasible hq hn

end Jet
end Weyl
