module

public import TwoTermWeylLawLean.BoxJetEncoding
public import TwoTermWeylLawLean.BranchUpper

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace Weyl
namespace Jet

open RealQE

/-! ## Local helpers for jet uniqueness and implicit bounce construction -/

private theorem shift_smooth' {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Input d → F} {z : Input d} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun h => f (z + h)) 0 := by
  have h0 : ContDiffAt ℝ ∞ f (z + 0) := by simpa using hf
  exact h0.comp 0 (contDiffAt_const.add contDiffAt_id)

private theorem norm_sq_sum' {k : ℕ} (x : V k) :
    ∑ j : Fin k, (x j) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs,sq_abs]

private theorem inner_eq_sum' {k : ℕ} (x y : V k) :
    ⟪x, y⟫ = ∑ j : Fin k, x j * y j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem match_cancel_unit {d n : ℕ} {f g : Input d → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (hg0 : g 0 ≠ 0)
    (hm : same n (fun h => f h * g h) (fun _ => 0)) :
    same n f (fun _ => 0) := by
  have h1 : Match n (fun h => f h * g h) (fun _ => 0) := ⟨hf.mul hg,contDiffAt_const,hm⟩
  have h2 : Match n (fun h => (g h)⁻¹) (fun h => (g h)⁻¹) := Match.refl (hg.inv hg0)
  have h3 : Match n (fun h => (f h * g h) * (g h)⁻¹) (fun _ => 0) := by
    simpa [smul_eq_mul,zero_mul] using h1.smul h2
  have hev : f =ᶠ[𝓝 0] fun h => (f h * g h) * (g h)⁻¹ :=
    (hg.continuousAt.eventually_ne hg0).mono fun h hne => by
      dsimp only; rw [mul_inv_cancel_right₀ hne]
  exact ((Match.germ (j := n) hf hev).trans h3).eqs

private theorem match_sum_jet' {d n : ℕ} {ι : Type} (s : Finset ι)
    (a : ι → Mon (dimIn d) n → ℝ) (f : ι → Input d → ℝ)
    (hm : ∀ t ∈ s, Match n (evalJet (a t)) (f t)) :
    Match n (evalJet fun α => ∑ t ∈ s, a t α) (fun h => ∑ t ∈ s, f t h) := by
  have heval : evalJet (fun α => ∑ t ∈ s, a t α) = fun h => ∑ t ∈ s, evalJet (a t) h := by
    funext h; unfold evalJet; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [heval]
  have haux : ∀ u : Finset ι, (∀ t ∈ u, Match n (evalJet (a t)) (f t)) →
      Match n (fun h => ∑ t ∈ u, evalJet (a t) h) (fun h => ∑ t ∈ u, f t h) := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty => intro _; simpa using Match.refl (j := n) (f := fun _ : Input d => (0 : ℝ)) contDiffAt_const
    | @insert x u hx ih =>
      intro hu
      have h1 := (hu x (Finset.mem_insert_self x u)).add (ih fun t ht => hu t (Finset.mem_insert_of_mem ht))
      have ha1 : (fun h => ∑ t ∈ insert x u, evalJet (a t) h) = fun h => evalJet (a x) h + ∑ t ∈ u, evalJet (a t) h :=
        funext fun h => Finset.sum_insert hx
      have ha2 : (fun h => ∑ t ∈ insert x u, f t h) = fun h => f x h + ∑ t ∈ u, f t h :=
        funext fun h => Finset.sum_insert hx
      rwa [ha1,ha2]
  exact haux s hm

private theorem match_mul_jet' {d n : ℕ} {a b : Mon (dimIn d) n → ℝ} {f g : Input d → ℝ}
    (ha : Match n (evalJet a) f) (hb : Match n (evalJet b) g) :
    Match n (evalJet (mulJet a b)) (fun h => f h * g h) :=
  ⟨(evalJet_smooth _).contDiffAt,ha.right.mul hb.right,
    (evalJet_mul_same a b).trans (ha.smul hb).eqs⟩

private theorem match_vec_jet' {d n : ℕ} {a : Fin d → Mon (dimIn d) n → ℝ} {f : Input d → V d}
    (hm : ∀ j : Fin d, Match n (evalJet (a j)) (fun h => f h j)) :
    Match n (fun h => WithLp.toLp 2 fun j => evalJet (a j) h) f := by
  have hL : ContDiff ℝ ∞ (fun g : Fin d → ℝ => (WithLp.toLp 2 g : V d)) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.contDiff
  have hmPi : Match n (fun h j => evalJet (a j) h) (fun h j => f h j) := by
    refine ⟨contDiffAt_pi.mpr fun j => (hm j).left,
      contDiffAt_pi.mpr fun j => (hm j).right,
      funext fun j => (hm j).eqs.1,fun r hr => ?_⟩
    ext v' j
    have hclm := (ContinuousLinearMap.proj (R := ℝ) j).iteratedFDeriv_comp_left
      ((contDiffAt_pi.mpr fun k => (hm k).left).of_le (m := (r : ℕ)) (by simp)) le_rfl
    have hclm' := (ContinuousLinearMap.proj (R := ℝ) j).iteratedFDeriv_comp_left
      ((contDiffAt_pi.mpr fun k => (hm k).right).of_le (m := (r : ℕ)) (by simp)) le_rfl
    have he1 := congrArg (fun D => D v') hclm
    have he2 := congrArg (fun D => D v') hclm'
    exact he1.symm.trans ((congrArg (fun D => D v') ((hm j).eqs.2 r hr)).trans he2)
  have heq : (fun h => WithLp.toLp 2 fun j => f h j) = f := funext fun h => by ext j; rfl
  simpa [heq] using hmPi.map hL.contDiffAt

/-- Construct a single smooth transverse bounce step via the Implicit Function Theorem. -/
private theorem implicit_bounce_step {d n : ℕ} {z : Input d} {y : V d}
    {c : Mon d (n + 2) → ℝ} {l0 : ℝ} {Q u : Input d → V d}
    (hQ : ContDiffAt ℝ ∞ Q z) (hu : ContDiffAt ℝ ∞ u z)
    (hy : y = Q z + l0 • u z)
    (hry : evalJet c 0 = 0)
    (hgn : ‖gradient (fun x => evalJet c (x - y)) y‖ = 1)
    (htr : ⟪u z, gradient (fun x => evalJet c (x - y)) y⟫ ≠ 0) :
    ∃ (l : Input d → ℝ) (P u' : Input d → V d),
      l z = l0 ∧ P z = y ∧
      ContDiffAt ℝ ∞ l z ∧ ContDiffAt ℝ ∞ P z ∧ ContDiffAt ℝ ∞ u' z ∧
      ∀ᶠ w in 𝓝 z,
        evalJet c (P w - y) = 0 ∧
        P w = Q w + l w • u w ∧
        u' w = u w - (2 * ⟪u w, gradient (fun x => evalJet c (x - y)) (P w)⟫ /
          ‖gradient (fun x => evalJet c (x - y)) (P w)‖ ^ 2) •
          gradient (fun x => evalJet c (x - y)) (P w) := by
  let r : V d → ℝ := fun x => evalJet c (x - y)
  have hr : ContDiff ℝ ∞ r := (evalJet_smooth c).comp (contDiff_id.sub contDiff_const)
  let F : Input d × ℝ → ℝ := fun p => r (Q p.1 + p.2 • u p.1)
  have hF : ContDiffAt ℝ ∞ F (z, l0) :=
    hr.contDiffAt.comp (z, l0)
      ((hQ.comp (z, l0) contDiffAt_fst).add (contDiffAt_snd.smul (hu.comp (z, l0) contDiffAt_fst)))
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1 : HasFDerivAt (fun t : ℝ => Q z + t • u z)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (u z)) l0 :=
    ((hasFDerivAt_id l0).smul_const (u z)).const_add (Q z)
  have h2 := (hr.differentiable (by simp) (Q z + l0 • u z)).hasFDerivAt.comp l0 h1
  have he := ((hF.differentiableAt hne).hasFDerivAt.comp l0
    (hasFDerivAt_prodMk_right z l0)).unique h2
  have hinv : (fderiv ℝ F (z, l0) ∘L ContinuousLinearMap.inr ℝ (Input d) ℝ).IsInvertible := by
    apply Variation.scalar_invertible
    change (fderiv ℝ F (z, l0) (0, 1)) ≠ 0
    have hcomp : fderiv ℝ F (z, l0) (0, 1) =
        (fderiv ℝ F (z, l0) ∘L ContinuousLinearMap.inr ℝ (Input d) ℝ) 1 := rfl
    rw [hcomp,he]
    have hev : ((fderiv ℝ r (Q z + l0 • u z)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (u z))) 1 =
        ⟪u z, gradient r y⟫ := by
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply,one_smul,← hy,real_inner_comm,gradient,
        InnerProductSpace.toDual_symm_apply]
    rw [hev]
    exact htr
  let l : Input d → ℝ := hF.implicitFunction hne hinv
  have hl_s : ContDiffAt ℝ ∞ l z := hF.contDiffAt_implicitFunction hne hinv
  have hl_z : l z = l0 := hF.implicitFunction_apply_self hne hinv
  let P : Input d → V d := fun w => Q w + l w • u w
  have hP_s : ContDiffAt ℝ ∞ P z := hQ.add (hl_s.smul hu)
  have hP_z : P z = y := by simp [P,hl_z,hy]
  have hg_s : ContDiff ℝ ∞ (gradient r) :=
    (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.comp (hr.fderiv_right (m := ∞) (by simp))
  have hgP_s : ContDiffAt ℝ ∞ (fun w => gradient r (P w)) z := hg_s.contDiffAt.comp z hP_s
  have hgn_ne : ‖gradient r (P z)‖ ^ 2 ≠ 0 := by rw [hP_z,hgn]; norm_num
  have hgn_s : ContDiffAt ℝ ∞ (fun w => ‖gradient r (P w)‖ ^ 2) z := hgP_s.norm_sq ℝ
  let u' : Input d → V d := fun w =>
    u w - (2 * ⟪u w, gradient r (P w)⟫ / ‖gradient r (P w)‖ ^ 2) • gradient r (P w)
  have hu'_s : ContDiffAt ℝ ∞ u' z :=
    hu.sub (((contDiffAt_const.mul (hu.inner ℝ hgP_s)).div hgn_s hgn_ne).smul hgP_s)
  refine ⟨l,P,u',hl_z,hP_z,hl_s,hP_s,hu'_s,?_⟩
  have hFz : F (z, l0) = 0 := by simp [F,r,← hy,hry]
  have htend : Tendsto (fun w => (w, l w)) (𝓝 z) (𝓝 (z, l0)) :=
    hl_z ▸ continuousAt_id.prodMk_nhds hl_s.continuousAt
  filter_upwards [htend.eventually (hF.eventually_apply_eq_iff_implicitFunction hne hinv)] with w hw
  rw [hFz] at hw
  exact ⟨hw.mpr rfl,rfl,rfl⟩

/-- Prove jet uniqueness for a single bounce step of `BoxPred`. -/
private theorem unique_bounce_step_jets {d q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    {U : ℝ} {v : BoxIdx d q n → ℝ} (hv : BoxPred hq hn U v) (i : Fin q)
    {Q u P u' : Input d → V d} {l : Input d → ℝ}
    (hu_s : ContDiffAt ℝ ∞ u (vz v))
    (hl_s : ContDiffAt ℝ ∞ l (vz v)) (hP_s : ContDiffAt ℝ ∞ P (vz v))
    (hl_z : l (vz v) = vl v i (zeroMon (dimIn d) n))
    (hmQ : ∀ j : Fin d, Match n (evalJet (prevP hn v i j)) (fun h => Q (vz v + h) j))
    (hmu : ∀ j : Fin d, Match n (evalJet (vu v i.castSucc j)) (fun h => u (vz v + h) j))
    (hloc : ∀ᶠ w in 𝓝 (vz v),
      evalJet (vr v i) (P w - WithLp.toLp 2 fun j => vP v i j (zeroMon (dimIn d) n)) = 0 ∧
      P w = Q w + l w • u w ∧
      u' w = u w - (2 * ⟪u w, gradient (fun x => evalJet (vr v i)
          (x - WithLp.toLp 2 fun j => vP v i j (zeroMon (dimIn d) n))) (P w)⟫ /
        ‖gradient (fun x => evalJet (vr v i)
          (x - WithLp.toLp 2 fun j => vP v i j (zeroMon (dimIn d) n))) (P w)‖ ^ 2) •
        gradient (fun x => evalJet (vr v i)
          (x - WithLp.toLp 2 fun j => vP v i j (zeroMon (dimIn d) n))) (P w)) :
    Match n (evalJet (vl v i)) (fun h => l (vz v + h)) ∧
    (∀ j : Fin d, Match n (evalJet (vP v i j)) (fun h => P (vz v + h) j)) ∧
    (∀ j : Fin d, Match n (evalJet (vG v i j))
      (fun h => gradient (fun x => evalJet (vr v i)
        (x - WithLp.toLp 2 fun t => vP v i t (zeroMon (dimIn d) n))) (P (vz v + h)) j)) ∧
    Match n (evalJet (vW v i))
      (fun h => (‖gradient (fun x => evalJet (vr v i)
        (x - WithLp.toLp 2 fun t => vP v i t (zeroMon (dimIn d) n))) (P (vz v + h))‖ ^ 2)⁻¹) ∧
    (∀ j : Fin d, Match n (evalJet (vu v i.succ j)) (fun h => u' (vz v + h) j)) := by
  set z := vz v
  let y : V d := WithLp.toLp 2 fun j => vP v i j (zeroMon (dimIn d) n)
  let r : V d → ℝ := fun x => evalJet (vr v i) (x - y)
  have hst := hv.2.2.2.2.2.1 i
  obtain ⟨_,hgn,_,_,htr,hPeq,hreq,hGeq,hWeq,hueq⟩ := hst
  have hloc0 : ∀ᶠ h in 𝓝 (0 : Input d),
      evalJet (vr v i) (P (z + h) - y) = 0 ∧
      P (z + h) = Q (z + h) + l (z + h) • u (z + h) ∧
      u' (z + h) = u (z + h) -
        (2 * ⟪u (z + h), gradient r (P (z + h))⟫ / ‖gradient r (P (z + h))‖ ^ 2) • gradient r (P (z + h)) := by
    have hc : ContinuousAt (fun h : Input d => z + h) 0 := continuousAt_const.add continuousAt_id
    have hnh := hloc; rw [← add_zero z] at hnh
    exact hc.eventually hnh
  -- Step 1: Match `vl v i` with `fun h => l (z + h)` using `evalJet_increment_factor`!
  have hml : Match n (evalJet (vl v i)) (fun h => l (z + h)) := by
    obtain ⟨R,hR_s,hR_fac,hR_zero⟩ := evalJet_increment_factor (vr v i)
    let ufn : Input d → V d := fun h => P (z + h) - y
    let vfn : Input d → V d := fun h => u (z + h)
    let tfn : Input d → ℝ := fun h => evalJet (vl v i) h - l (z + h)
    let ψ : Input d → ℝ := fun h => R (ufn h, vfn h, tfn h)
    have hufn_s : ContDiffAt ℝ ∞ ufn 0 := (shift_smooth' hP_s).sub contDiffAt_const
    have hvfn_s : ContDiffAt ℝ ∞ vfn 0 := shift_smooth' hu_s
    have htfn_s : ContDiffAt ℝ ∞ tfn 0 := (evalJet_smooth _).contDiffAt.sub (shift_smooth' hl_s)
    have hψ_s : ContDiffAt ℝ ∞ ψ 0 := hR_s.contDiffAt.comp 0 (hufn_s.prodMk (hvfn_s.prodMk htfn_s))
    -- Check `ufn 0 = 0`, `tfn 0 = 0`, `ψ 0 ≠ 0`
    have htfn0 : tfn 0 = 0 := by simp [tfn,evalJet_zero,hl_z]
    have hPz : P z = y := by
      have hlocz := hloc0.self_of_nhds
      rw [add_zero] at hlocz
      ext j
      have h1 := congrArg (fun w : V d => w j) hlocz.2.1
      have hQ0 : Q z j = prevP hn v i j (zeroMon (dimIn d) n) := by
        simpa [evalJet_zero] using (hmQ j).eqs.1.symm
      have hu0 : u z j = vu v i.castSucc j (zeroMon (dimIn d) n) := by
        simpa [evalJet_zero] using (hmu j).eqs.1.symm
      have hP0 := hPeq j (zeroMon (dimIn d) n)
      have hmul0 : mulJet (vl v i) (vu v i.castSucc j) (zeroMon (dimIn d) n) =
          vl v i (zeroMon (dimIn d) n) * vu v i.castSucc j (zeroMon (dimIn d) n) := by
        have hm := (evalJet_mul_same (vl v i) (vu v i.castSucc j)).1
        simpa [evalJet_zero] using hm
      rw [hmul0] at hP0
      simp only [y,h1,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hQ0,hu0,hl_z,hP0]
    have hufn0 : ufn 0 = 0 := by simp [ufn,hPz]
    have hG0_eq : ∀ j : Fin d, vG v i j (zeroMon (dimIn d) n) = gradient (evalJet (vr v i)) 0 j := by
      intro j
      have h1 := congrArg (fun a : Mon (dimIn d) n → ℝ => evalJet a 0) (funext (hGeq j))
      rw [evalJet_zero] at h1
      have h2 := (evalJet_compJet_same (derivJet j (vr v i)) (shiftP (vP v i))).1
      dsimp only at h2
      have hsh0 : (WithLp.toLp 2 fun t : Fin d => evalJet (shiftP (vP v i) t) 0) = 0 := by
        ext t; simp [shiftP,subJet,constJet,evalJet_zero]
      rw [h1,h2,hsh0,evalJet_derivJet]
    have hψ0 : ψ 0 ≠ 0 := by
      dsimp only [ψ]
      rw [hufn0,htfn0,hR_zero]
      have hu0 : ∀ j : Fin d, vfn 0 j = vu v i.castSucc j (zeroMon (dimIn d) n) := fun j => by
        simpa [vfn,evalJet_zero] using (hmu j).eqs.1.symm
      rw [inner_eq_sum']
      simp_rw [hu0,← hG0_eq]
      intro h0
      rw [h0,zero_pow two_ne_zero,mul_zero] at htr
      linarith
    -- Check `u + t • v` matches `shiftP (vP v i)` to order `n`!
    have hmShift_sum : ∀ j : Fin d, Match n (evalJet (shiftP (vP v i) j))
        (fun h => (ufn h + tfn h • vfn h) j) := by
      intro j
      have heq_s : evalJet (shiftP (vP v i) j) =
          fun h => evalJet (prevP hn v i j) h + evalJet (mulJet (vl v i) (vu v i.castSucc j)) h - y j := by
        funext h
        rw [shiftP,evalJet_sub,evalJet_const]
        have hPe : evalJet (vP v i j) h = evalJet (prevP hn v i j) h +
            evalJet (mulJet (vl v i) (vu v i.castSucc j)) h := by
          have : vP v i j = addJet (prevP hn v i j) (mulJet (vl v i) (vu v i.castSucc j)) :=
            funext (hPeq j)
          rw [this,evalJet_add]
        rw [hPe]
      rw [heq_s]
      have hm1 : Match n (fun h => evalJet (prevP hn v i j) h +
            evalJet (mulJet (vl v i) (vu v i.castSucc j)) h - y j)
          (fun h => Q (z + h) j + evalJet (vl v i) h * u (z + h) j - y j) :=
        ((hmQ j).add (match_mul_jet' (Match.refl (evalJet_smooth _).contDiffAt) (hmu j))).sub
          (Match.refl contDiffAt_const)
      have hev : (fun h => Q (z + h) j + evalJet (vl v i) h * u (z + h) j - y j) =ᶠ[𝓝 0]
          fun h => (ufn h + tfn h • vfn h) j :=
        hloc0.mono fun h hh => by
          dsimp only [ufn,vfn,tfn]
          have hc := congrArg (fun w : V d => w j) hh.2.1
          simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at hc ⊢
          rw [hc]; ring
      exact hm1.trans (Match.germ (j := n) hm1.right hev)
    have hmVec := match_vec_jet' hmShift_sum
    have hcomp := hmVec.map (evalJet_smooth (vr v i)).contDiffAt
    have hcomp0 : Match n (fun h => evalJet (vr v i) (ufn h + tfn h • vfn h)) (fun _ => 0) := by
      have h0 : evalJet (compJet (vr v i) (shiftP (vP v i))) = fun _ => (0 : ℝ) := by
        funext h; unfold evalJet; simp [hreq]
      have h1 : Match n (fun _ => (0 : ℝ)) (fun h => evalJet (vr v i) (ufn h + tfn h • vfn h)) :=
        ⟨contDiffAt_const,hcomp.right,(h0 ▸ evalJet_compJet_same (vr v i) (shiftP (vP v i))).trans hcomp.eqs⟩
      exact h1.symm
    have hufn_zero : Match n (fun h => evalJet (vr v i) (ufn h)) (fun _ => 0) :=
      Match.germ (j := n) ((evalJet_smooth _).contDiffAt.comp 0 hufn_s)
        (hloc0.mono fun h hh => hh.1)
    have hprod_zero : same n (fun h => tfn h * ψ h) (fun _ => 0) := by
      have hsub := (hcomp0.sub hufn_zero).eqs
      have heq_f : (fun h => evalJet (vr v i) (ufn h + tfn h • vfn h) - evalJet (vr v i) (ufn h)) =
          fun h => tfn h * ψ h := funext fun h => hR_fac (ufn h) (vfn h) (tfn h)
      simpa [heq_f] using hsub
    have ht0 : same n tfn (fun _ => 0) := match_cancel_unit htfn_s hψ_s hψ0 hprod_zero
    have hmt : Match n tfn (fun _ => 0) := ⟨htfn_s,contDiffAt_const,ht0⟩
    have hadd := hmt.add (Match.refl (j := n) (shift_smooth' hl_s))
    simpa [tfn] using hadd
  -- Step 2: Match `vP v i` with `fun h => P (z + h)`
  have hmP : ∀ j : Fin d, Match n (evalJet (vP v i j)) (fun h => P (z + h) j) := by
    intro j
    have heq : evalJet (vP v i j) =
        fun h => evalJet (prevP hn v i j) h + evalJet (mulJet (vl v i) (vu v i.castSucc j)) h := by
      have : vP v i j = addJet (prevP hn v i j) (mulJet (vl v i) (vu v i.castSucc j)) := funext (hPeq j)
      funext h; rw [this,evalJet_add]
    rw [heq]
    have h1 := (hmQ j).add (match_mul_jet' hml (hmu j))
    have hev : (fun h => Q (z + h) j + l (z + h) * u (z + h) j) =ᶠ[𝓝 0] fun h => P (z + h) j :=
      hloc0.mono fun h hh => by
        dsimp only; have hc := congrArg (fun w : V d => w j) hh.2.1; simpa using hc.symm
    exact h1.trans (Match.germ (j := n) h1.right hev)
  -- Step 3: Match `vG v i` with `fun h => gradient r (P (z + h))`
  have hmG : ∀ j : Fin d, Match n (evalJet (vG v i j)) (fun h => gradient r (P (z + h)) j) := by
    intro j
    have hmSh : ∀ t : Fin d, Match n (evalJet (shiftP (vP v i) t)) (fun h => (P (z + h) - y) t) := fun t => by
      have heq : evalJet (shiftP (vP v i) t) = fun h => evalJet (vP v i t) h - y t := by
        funext h; rw [shiftP,evalJet_sub,evalJet_const]
      rw [heq]
      exact (hmP t).sub (Match.refl contDiffAt_const)
    have hcomp := (match_vec_jet' hmSh).map (evalJet_smooth (derivJet j (vr v i))).contDiffAt
    have hgrad : ∀ h : Input d, evalJet (derivJet j (vr v i)) (P (z + h) - y) = gradient r (P (z + h)) j := by
      intro h
      rw [evalJet_derivJet,gradient_coord_eq,gradient_coord_eq]
      have hsh : fderiv ℝ (fun x => evalJet (vr v i) (x + (-y))) (P (z + h)) =
          fderiv ℝ (evalJet (vr v i)) (P (z + h) + (-y)) := fderiv_comp_add_right _
      have hfun : r = fun x => evalJet (vr v i) (x + (-y)) := funext fun x => by simp [r,sub_eq_add_neg]
      rw [hfun,hsh,← sub_eq_add_neg]
    simp_rw [hgrad] at hcomp
    have hGeq' : vG v i j = compJet (derivJet j (vr v i)) (shiftP (vP v i)) := funext (hGeq j)
    rw [hGeq']
    exact ⟨(evalJet_smooth _).contDiffAt,hcomp.right,(evalJet_compJet_same _ _).trans hcomp.eqs⟩
  -- Step 4: Match `vW v i` with `fun h => (‖gradient r (P (z + h))‖ ^ 2)⁻¹`
  have hmW : Match n (evalJet (vW v i)) (fun h => (‖gradient r (P (z + h))‖ ^ 2)⁻¹) := by
    let gn2 : Input d → ℝ := fun h => ‖gradient r (P (z + h))‖ ^ 2
    have hgn2_eq : gn2 = fun h => ∑ j : Fin d, gradient r (P (z + h)) j * gradient r (P (z + h)) j := by
      funext h; dsimp only [gn2]; rw [← norm_sq_sum']
      exact Finset.sum_congr rfl fun j _ => sq _
    have hgn2_s : ContDiffAt ℝ ∞ gn2 0 := by
      rw [hgn2_eq]; exact ContDiffAt.sum fun j _ => (hmG j).right.mul (hmG j).right
    have hgn2_0 : gn2 0 = 1 := by
      rw [hgn2_eq]
      have hG0 : ∀ j : Fin d, gradient r (P (z + 0)) j = vG v i j (zeroMon (dimIn d) n) := fun j => by
        simpa [evalJet_zero] using (hmG j).eqs.1.symm
      simp_rw [hG0,← sq]
      exact hgn
    have hgn2_ne : gn2 0 ≠ 0 := by rw [hgn2_0]; norm_num
    have hgn_m : Match n (evalJet fun β => ∑ j : Fin d, mulJet (vG v i j) (vG v i j) β) gn2 := by
      rw [hgn2_eq]
      exact match_sum_jet' Finset.univ (fun j => mulJet (vG v i j) (vG v i j))
        (fun j h => gradient r (P (z + h)) j * gradient r (P (z + h)) j)
        (fun j _ => match_mul_jet' (hmG j) (hmG j))
    have hprod_m := match_mul_jet' (Match.refl (j := n) (evalJet_smooth (vW v i)).contDiffAt) hgn_m
    have hconst1 : evalJet (mulJet (vW v i) (fun β => ∑ j : Fin d, mulJet (vG v i j) (vG v i j) β)) =
        fun _ => (1 : ℝ) := by
      have : mulJet (vW v i) (fun β => ∑ j : Fin d, mulJet (vG v i j) (vG v i j) β) = constJet 1 :=
        funext hWeq
      funext h; rw [this,evalJet_const]
    rw [hconst1] at hprod_m
    have hinv_m : Match n (fun h => (gn2 h)⁻¹ * gn2 h) (fun _ => 1) :=
      Match.germ (j := n) ((hgn2_s.inv hgn2_ne).mul hgn2_s)
        ((hgn2_s.continuousAt.eventually_ne hgn2_ne).mono fun h hne => by dsimp only; exact inv_mul_cancel₀ hne)
    have hdiff_m := hprod_m.symm.sub hinv_m
    have hprod0 : same n (fun h => (evalJet (vW v i) h - (gn2 h)⁻¹) * gn2 h) (fun _ => 0) := by
      have heq : (fun h => evalJet (vW v i) h * gn2 h - (gn2 h)⁻¹ * gn2 h) =
          fun h => (evalJet (vW v i) h - (gn2 h)⁻¹) * gn2 h := funext fun h => by ring
      simpa [heq] using hdiff_m.eqs
    have h0 := match_cancel_unit ((evalJet_smooth _).contDiffAt.sub (hgn2_s.inv hgn2_ne)) hgn2_s hgn2_ne hprod0
    have hm0 : Match n (fun h => evalJet (vW v i) h - (gn2 h)⁻¹) (fun _ => 0) :=
      ⟨(evalJet_smooth _).contDiffAt.sub (hgn2_s.inv hgn2_ne),contDiffAt_const,h0⟩
    simpa [gn2] using hm0.add (Match.refl (j := n) (hgn2_s.inv hgn2_ne))
  -- Step 5: Match `vu v i.succ` with `fun h => u' (z + h)`
  have hmu' : ∀ j : Fin d, Match n (evalJet (vu v i.succ j)) (fun h => u' (z + h) j) := by
    intro j
    have hdot_m := match_sum_jet' Finset.univ (fun t => mulJet (vu v i.castSucc t) (vG v i t))
      (fun t h => u (z + h) t * gradient r (P (z + h)) t)
      (fun t _ => match_mul_jet' (hmu t) (hmG t))
    have hterm := match_mul_jet' (match_mul_jet' hmW hdot_m) (hmG j)
    have h2term := (Match.refl (f := fun _ : Input d => (2 : ℝ)) contDiffAt_const).smul hterm
    have hsub_m := (hmu j).sub h2term
    have heq_l : evalJet (vu v i.succ j) =
        fun h => evalJet (vu v i.castSucc j) h -
          2 * evalJet (mulJet (mulJet (vW v i) (fun γ => ∑ t : Fin d, mulJet (vu v i.castSucc t) (vG v i t) γ)) (vG v i j)) h := by
      have : vu v i.succ j = subJet (vu v i.castSucc j) (smulJet 2
          (mulJet (mulJet (vW v i) (fun γ => ∑ t : Fin d, mulJet (vu v i.castSucc t) (vG v i t) γ)) (vG v i j))) :=
        funext (hueq j)
      funext h; rw [this,evalJet_sub,evalJet_smul]
    rw [heq_l]
    have hev : (fun h => u (z + h) j -
        2 * (((‖gradient r (P (z + h))‖ ^ 2)⁻¹ *
          ∑ t : Fin d, u (z + h) t * gradient r (P (z + h)) t) * gradient r (P (z + h)) j)) =ᶠ[𝓝 0]
        fun h => u' (z + h) j :=
      hloc0.mono fun h hh => by
        dsimp only
        have hc := congrArg (fun w : V d => w j) hh.2.2
        simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,inner_eq_sum'] at hc
        rw [hc]; ring
    exact hsub_m.trans (Match.germ (j := n) hsub_m.right hev)
  exact ⟨hml,hmP,hmG,hmW,hmu'⟩

/-! ## Backward realization: from `BoxPred U v` to a smooth `Branch d` with matching jets -/

/-- Every solution `v` of `BoxPred hq hn U v` realizes an actual smooth `Branch d`
in `box T q n U` with `U⁻¹ ≤ T.closing q T.z` whose Taylor jets through order `n`
equal the jet coordinates of `v`. -/
theorem branch_of_boxPred {d q n : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n)
    {U : ℝ} (hU : 0 < U) {v : BoxIdx d q n → ℝ} (hv : BoxPred hq hn U v) :
    ∃ T : Branch d,
      T.z = vz v ∧
      box T q n U ∧
      U⁻¹ ≤ T.closing q T.z ∧
      (vs0 v = taylorJet n (fun h => (Real.sqrt (1 + ‖slope d (T.z + h)‖ ^ 2))⁻¹)) ∧
      (∀ i : Fin q, vl v i = taylorJet n (fun h => T.l i.val (T.z + h))) ∧
      (∀ i : Fin q, ∀ j : Fin d, vP v i j = taylorJet n (fun h => T.P (i.val + 1) (T.z + h) j)) ∧
      (∀ i : Fin (q + 1), ∀ j : Fin d, vu v i j = taylorJet n (fun h => T.u i.val (T.z + h) j)) ∧
      (∀ i : Fin q, ∀ j : Fin d, vG v i j =
        taylorJet n (fun h => gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h)) j)) ∧
      (∀ i : Fin q, vW v i =
        taylorJet n (fun h => (‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) (T.z + h))‖ ^ 2)⁻¹)) ∧
      (vcl v = taylorJet n (fun h => T.closing q (T.z + h))) ∧
      (∀ j : Fin d, vdef1 v j = taylorJet n (fun h => (T.defect q (T.z + h)).1 j)) ∧
      (∀ j : Fin d, vdef2 v j = taylorJet n (fun h => (T.defect q (T.z + h)).2 j)) := by
  let z := vz v
  let s0f : Input d → ℝ := fun h => (Real.sqrt (1 + ‖slope d (z + h)‖ ^ 2))⁻¹
  have hsl_s : ContDiff ℝ ∞ (fun h : Input d => slope d (z + h)) := by
    have : (fun h : Input d => slope d (z + h)) = fun h => slopeMap d (z + h) :=
      funext fun h => by rw [slope_eq]
    rw [this]; exact (slopeMap d).contDiff.comp (contDiff_const.add contDiff_id)
  have hqs_s : ContDiff ℝ ∞ (fun h : Input d => 1 + ‖slope d (z + h)‖ ^ 2) :=
    contDiff_const.add (hsl_s.norm_sq ℝ)
  have hs0_s : ContDiffAt ℝ ∞ s0f 0 :=
    ((hqs_s.sqrt fun h => by positivity).inv fun h =>
      (Real.sqrt_pos.mpr (by positivity)).ne').contDiffAt
  -- Match `vs0 v` with `s0f`
  have hms0 : Match n (evalJet (vs0 v)) s0f := by
    have hq_m : Match n (evalJet (quadSlopeJet hn z)) (fun h => 1 + ‖slope d (z + h)‖ ^ 2) :=
      ⟨(evalJet_smooth _).contDiffAt,hqs_s.contDiffAt,evalJet_quadSlopeJet_same hn z⟩
    have hm1 := match_mul_jet'
      (match_mul_jet' (Match.refl (j := n) (evalJet_smooth (vs0 v)).contDiffAt)
        (Match.refl (j := n) (evalJet_smooth (vs0 v)).contDiffAt)) hq_m
    have h1 : evalJet (mulJet (mulJet (vs0 v) (vs0 v)) (quadSlopeJet hn z)) = fun _ => (1 : ℝ) := by
      have : mulJet (mulJet (vs0 v) (vs0 v)) (quadSlopeJet hn z) = constJet 1 := funext hv.2.2.2.1
      funext h; rw [this,evalJet_const]
    rw [h1] at hm1
    have htrue : (fun h => s0f h * s0f h * (1 + ‖slope d (z + h)‖ ^ 2)) = fun _ => (1 : ℝ) := by
      funext h; dsimp only [s0f]
      have hpos : (0 : ℝ) < 1 + ‖slope d (z + h)‖ ^ 2 := by positivity
      rw [← mul_inv,← sq,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
    have hdiff := hm1.symm.sub (Match.refl (j := n) (f := fun _ : Input d => (1 : ℝ)) contDiffAt_const)
    have hfac : same n (fun h => (evalJet (vs0 v) h - s0f h) *
        ((evalJet (vs0 v) h + s0f h) * (1 + ‖slope d (z + h)‖ ^ 2))) (fun _ => 0) := by
      have heq : (fun h => evalJet (vs0 v) h * evalJet (vs0 v) h * (1 + ‖slope d (z + h)‖ ^ 2) - 1) =
          fun h => (evalJet (vs0 v) h - s0f h) * ((evalJet (vs0 v) h + s0f h) * (1 + ‖slope d (z + h)‖ ^ 2)) := by
        funext h
        have htr := congrFun htrue h
        nlinarith
      simpa [heq] using hdiff.eqs
    have hg0 : (evalJet (vs0 v) 0 + s0f 0) * (1 + ‖slope d (z + 0)‖ ^ 2) ≠ 0 := by
      rw [evalJet_zero]
      have h1' : 0 ≤ vs0 v (zeroMon (dimIn d) n) := hv.2.2.1
      have h2' : 0 < s0f 0 := by dsimp only [s0f]; positivity
      have h3' : 0 < 1 + ‖slope d (z + 0)‖ ^ 2 := by positivity
      positivity
    have h0 := match_cancel_unit ((evalJet_smooth _).contDiffAt.sub hs0_s)
      (((evalJet_smooth _).contDiffAt.add hs0_s).mul hqs_s.contDiffAt) hg0 hfac
    have hm0 : Match n (fun h => evalJet (vs0 v) h - s0f h) (fun _ => 0) :=
      ⟨(evalJet_smooth _).contDiffAt.sub hs0_s,contDiffAt_const,h0⟩
    simpa using hm0.add (Match.refl (j := n) hs0_s)
  -- Match `vu v 0` with `initial (slope d (z + h))`
  let u0f : Input d → V d := fun w => initial (d := d) (slope d w)
  have hu0_s : ContDiffAt ℝ ∞ u0f z := by
    have : u0f = fun w => initial (d := d) (slopeMap d w) := funext fun w => by simp [u0f,slope_eq]
    rw [this]; exact (initial_smooth (by omega)).contDiffAt.comp z (slopeMap d).contDiff.contDiffAt
  have hmu0 : ∀ j : Fin d, Match n (evalJet (vu v 0 j)) (fun h => u0f (z + h) j) := by
    intro j
    have heq_g : evalJet (graphJet hn z j) = fun h => graph (d := d) (slope d (z + h)) j :=
      funext fun h => evalJet_graphJet hd hn z h j
    have hg_m : Match n (evalJet (graphJet hn z j)) (fun h => graph (d := d) (slope d (z + h)) j) := by
      rw [← heq_g]; exact Match.refl (evalJet_smooth _).contDiffAt
    have hm := match_mul_jet' hms0 hg_m
    have heq_u : vu v 0 j = mulJet (vs0 v) (graphJet hn z j) := funext (hv.2.2.2.2.1 j)
    rw [heq_u]
    simpa [u0f,initial,s0f] using hm
  -- Build bounces inductively for `k = 0 .. q`!
  have hbuild : ∀ k (hk : k ≤ q),
      ∃ (P : ℕ → Input d → V d) (u : ℕ → Input d → V d) (l : ℕ → Input d → ℝ),
        u 0 = u0f ∧
        (∀ m (hm : m ≤ k), ContDiffAt ℝ ∞ (u m) z ∧
          ∀ j : Fin d, Match n (evalJet (vu v ⟨m,by omega⟩ j)) (fun h => u m (z + h) j)) ∧
        (∀ m (hm1 : 1 ≤ m) (hmk : m ≤ k),
          let i : Fin q := ⟨m - 1,by omega⟩
          let y : V d := WithLp.toLp 2 fun j => vP v i j (zeroMon (dimIn d) n)
          let r : V d → ℝ := fun x => evalJet (vr v i) (x - y)
          l (m - 1) z = vl v i (zeroMon (dimIn d) n) ∧
          P m z = y ∧
          ContDiffAt ℝ ∞ (l (m - 1)) z ∧ ContDiffAt ℝ ∞ (P m) z ∧
          (∀ᶠ w in 𝓝 z, r (P m w) = 0 ∧
            P m w = (if m = 1 then position d w else P (m - 1) w) + l (m - 1) w • u (m - 1) w ∧
            u m w = u (m - 1) w - (2 * ⟪u (m - 1) w, gradient r (P m w)⟫ /
              ‖gradient r (P m w)‖ ^ 2) • gradient r (P m w)) ∧
          Match n (evalJet (vl v i)) (fun h => l (m - 1) (z + h)) ∧
          (∀ j : Fin d, Match n (evalJet (vP v i j)) (fun h => P m (z + h) j)) ∧
          (∀ j : Fin d, Match n (evalJet (vG v i j)) (fun h => gradient r (P m (z + h)) j)) ∧
          Match n (evalJet (vW v i)) (fun h => (‖gradient r (P m (z + h))‖ ^ 2)⁻¹)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ _ => 0,fun _ => u0f,fun _ _ => 0,rfl,fun m hm => ?_,fun m hm1 hmk => by omega⟩
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      exact ⟨hu0_s,hmu0⟩
    | succ k ih =>
      intro hkq
      obtain ⟨Pprev,uprev,lprev,hu0_eq,hu_prev,hstep_prev⟩ := ih (Nat.le_of_succ_le hkq)
      let i : Fin q := ⟨k,by omega⟩
      let y : V d := WithLp.toLp 2 fun j => vP v i j (zeroMon (dimIn d) n)
      let r : V d → ℝ := fun x => evalJet (vr v i) (x - y)
      let Q : Input d → V d := if k = 0 then position d else Pprev k
      have hQ_s : ContDiffAt ℝ ∞ Q z := by
        dsimp only [Q]; split_ifs with hk0
        · have : position d = posMap d := funext position_eq
          rw [this]; exact (posMap d).contDiff.contDiffAt
        · exact (hstep_prev k (by omega) le_rfl).2.2.2.1
      have hmQ : ∀ j : Fin d, Match n (evalJet (prevP hn v i j)) (fun h => Q (z + h) j) := by
        intro j
        unfold prevP; dsimp only [Q,i]
        split_ifs with hk0
        · have heq : evalJet (posJet hn z j) = fun h => position d (z + h) j :=
            funext fun h => evalJet_posJet hn z h j
          rw [← heq]; exact Match.refl (evalJet_smooth _).contDiffAt
        · exact (hstep_prev k (by omega) le_rfl).2.2.2.2.2.2.1 j
      have hu_k_s : ContDiffAt ℝ ∞ (uprev k) z := (hu_prev k le_rfl).1
      have hmu_k : ∀ j : Fin d, Match n (evalJet (vu v i.castSucc j)) (fun h => uprev k (z + h) j) :=
        (hu_prev k le_rfl).2
      have hst := hv.2.2.2.2.2.1 i
      obtain ⟨_,hgn,_,_,htr,hPeq,hreq,hGeq,_,_⟩ := hst
      -- Check `y = Q z + l0 • uprev k z`, `evalJet (vr v i) 0 = 0`, `‖gradient r y‖ = 1`, `⟪u, g⟫ ≠ 0`
      have hy_eq : y = Q z + vl v i (zeroMon (dimIn d) n) • uprev k z := by
        ext j
        have hQ0 : Q z j = prevP hn v i j (zeroMon (dimIn d) n) := by
          simpa [evalJet_zero] using (hmQ j).eqs.1.symm
        have hu0 : uprev k z j = vu v i.castSucc j (zeroMon (dimIn d) n) := by
          simpa [evalJet_zero] using (hmu_k j).eqs.1.symm
        have hmul0 : mulJet (vl v i) (vu v i.castSucc j) (zeroMon (dimIn d) n) =
            vl v i (zeroMon (dimIn d) n) * vu v i.castSucc j (zeroMon (dimIn d) n) := by
          simpa [evalJet_zero] using (evalJet_mul_same (vl v i) (vu v i.castSucc j)).1
        have hP0 := hPeq j (zeroMon (dimIn d) n)
        rw [hmul0] at hP0
        simp only [y,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hQ0,hu0,hP0]
      have hry0 : evalJet (vr v i) 0 = 0 := by
        have h1 := congrArg (fun a : Mon (dimIn d) n → ℝ => evalJet a 0) (funext hreq)
        have h2 := (evalJet_compJet_same (vr v i) (shiftP (vP v i))).1
        dsimp only at h2
        have hsh0 : (WithLp.toLp 2 fun t : Fin d => evalJet (shiftP (vP v i) t) 0) = 0 := by
          ext t; simp [shiftP,subJet,constJet,evalJet_zero]
        have hz0 : evalJet (fun _ : Mon (dimIn d) n => (0 : ℝ)) 0 = 0 := by simp [evalJet]
        rw [hz0] at h1
        rw [← hsh0,← h2,h1]
      have hg_eq : ∀ j : Fin d, gradient r y j = vG v i j (zeroMon (dimIn d) n) := by
        intro j
        have h1 := congrArg (fun a : Mon (dimIn d) n → ℝ => evalJet a 0) (funext (hGeq j))
        rw [evalJet_zero] at h1
        have h2 := (evalJet_compJet_same (derivJet j (vr v i)) (shiftP (vP v i))).1
        dsimp only at h2
        have hsh0 : (WithLp.toLp 2 fun t : Fin d => evalJet (shiftP (vP v i) t) 0) = 0 := by
          ext t; simp [shiftP,subJet,constJet,evalJet_zero]
        rw [h1,h2,hsh0,evalJet_derivJet,gradient_coord_eq,gradient_coord_eq]
        have hfun : r = fun x => evalJet (vr v i) (x + (-y)) := funext fun x => by simp [r,sub_eq_add_neg]
        have hsh : fderiv ℝ (fun x => evalJet (vr v i) (x + (-y))) y = fderiv ℝ (evalJet (vr v i)) (y + (-y)) :=
          fderiv_comp_add_right _
        rw [hfun,hsh,add_neg_cancel]
      have hgn1 : ‖gradient r y‖ = 1 := by
        have hsq : ‖gradient r y‖ ^ 2 = 1 := by
          rw [← norm_sq_sum']; simp_rw [hg_eq]; exact hgn
        nlinarith [norm_nonneg (gradient r y)]
      have htr_ne : ⟪uprev k z, gradient r y⟫ ≠ 0 := by
        have hu0 : ∀ j : Fin d, uprev k z j = vu v i.castSucc j (zeroMon (dimIn d) n) := fun j => by
          simpa [evalJet_zero] using (hmu_k j).eqs.1.symm
        rw [inner_eq_sum']
        simp_rw [hu0,hg_eq]
        intro h0
        rw [h0,zero_pow two_ne_zero,mul_zero] at htr
        linarith
      obtain ⟨lnew,Pnew,unew,hlz,hPz,hl_s,hP_s,hu'_s,hloc⟩ :=
        implicit_bounce_step hQ_s hu_k_s hy_eq hry0 hgn1 htr_ne
      obtain ⟨hml_new,hmP_new,hmG_new,hmW_new,hmu_new⟩ :=
        unique_bounce_step_jets hq hn hv i hu_k_s hl_s hP_s hlz hmQ hmu_k hloc
      let P' : ℕ → Input d → V d := fun m => if m = k + 1 then Pnew else Pprev m
      let u' : ℕ → Input d → V d := fun m => if m = k + 1 then unew else uprev m
      let l' : ℕ → Input d → ℝ := fun m => if m = k then lnew else lprev m
      refine ⟨P',u',l',by simp [u',hu0_eq],fun m hm => ?_,fun m hm1 hmk => ?_⟩
      · by_cases hmk' : m = k + 1
        · subst hmk'; simpa [u',i] using ⟨hu'_s,hmu_new⟩
        · have hle : m ≤ k := by omega
          simpa [u',hmk'] using hu_prev m hle
      · by_cases hmk' : m = k + 1
        · subst hmk'
          have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          have hQ_eq : ∀ w, (if k + 1 = 1 then position d w else P' k w) = Q w := fun w => by
            dsimp only [Q,P']
            by_cases hk0 : k = 0
            · subst hk0; simp
            · simp [hk0]
          simp only [P',u',l',hsub,↓reduceIte]
          refine ⟨hlz,hPz,hl_s,hP_s,hloc.mono fun w hw => ?_,hml_new,hmP_new,hmG_new,hmW_new⟩
          have hQ' := hQ_eq w
          simp only [P',show k ≠ k + 1 by omega,↓reduceIte] at hQ' ⊢
          rw [hQ']
          exact hw
        · have hle : m ≤ k := by omega
          have hm1' : m - 1 ≠ k := by omega
          have hm2' : m - 1 ≠ k + 1 := by omega
          have hprev := hstep_prev m hm1 hle
          simp only [P',u',l',hmk',hm1',↓reduceIte]
          refine ⟨hprev.1,hprev.2.1,hprev.2.2.1,hprev.2.2.2.1,hprev.2.2.2.2.1.mono fun w hw => ?_,
            hprev.2.2.2.2.2⟩
          simp only [hm2',↓reduceIte]
          exact hw
  obtain ⟨P,u,l,hu0_eq,hu_all,hstep_all⟩ := hbuild q le_rfl
  let rFn : ℕ → V d → ℝ := fun m x =>
    if h : 1 ≤ m ∧ m ≤ q then
      evalJet (vr v ⟨m - 1,by omega⟩)
        (x - WithLp.toLp 2 fun j => vP v ⟨m - 1,by omega⟩ j (zeroMon (dimIn d) n))
    else 0
  let T : Branch d := ⟨z,rFn,P,u,l⟩
  have hT_z : T.z = vz v := rfl
  -- Verify `box T q n U`
  have hbox : box T q n U := by
    refine ⟨?_,?_,Eventually.of_forall fun w => by simp [T,hu0_eq,u0f],fun m hm => ?_⟩
    · have h1 := hv.1; rw [norm_sq_sum'] at h1; nlinarith [norm_nonneg (position d z)]
    · have h1 := hv.2.1; rw [norm_sq_sum'] at h1
      have h2 : (2 * Real.sqrt d) ^ 2 = 4 * (d : ℝ) := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]; ring
      nlinarith [norm_nonneg (slope d z),Real.sqrt_nonneg d]
    · have hm1 : 1 ≤ m := hm.1
      have hmq : m ≤ q := hm.2
      let i : Fin q := ⟨m - 1,by omega⟩
      have hst := hv.2.2.2.2.2.1 i
      have hsp := hstep_all m hm1 hmq
      have hPz : P m z = WithLp.toLp 2 fun j => vP v i j (zeroMon (dimIn d) n) := hsp.2.1
      have hr_eq : T.r m = fun x => evalJet (vr v i) (x - T.P m z) := by
        funext x; dsimp only [T,rFn]; rw [dite_eq_left ⟨hm1,hmq⟩,hPz]
      have hpoly : poly (n + 2) (T.r m) := by
        rw [hr_eq]
        obtain ⟨Q,hQdeg,hQe⟩ := evalJet_poly (vr v i)
        let Qs : MvPolynomial (Fin d) ℝ :=
          MvPolynomial.aeval (fun j : Fin d => MvPolynomial.X j - MvPolynomial.C (T.P m z j)) Q
        refine ⟨Qs,?_,?_⟩
        · have h1 : ∀ p : MvPolynomial (Fin d) ℝ,
              (MvPolynomial.aeval (fun j : Fin d => MvPolynomial.X j - MvPolynomial.C (T.P m z j)) p).totalDegree ≤
              p.totalDegree := by
            intro p
            rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq']
            apply (MvPolynomial.totalDegree_finsetSum _ _).trans
            apply Finset.sup_le; intro s hs
            apply (MvPolynomial.totalDegree_mul _ _).trans
            rw [MvPolynomial.algebraMap_eq,MvPolynomial.totalDegree_C,zero_add]
            apply (MvPolynomial.totalDegree_finsetProd _ _).trans
            have hterm : ∀ j : Fin d,
                ((MvPolynomial.X j - MvPolynomial.C (T.P m z j) : MvPolynomial (Fin d) ℝ) ^ s j).totalDegree ≤ s j := by
              intro j
              have hlin : (MvPolynomial.X j - MvPolynomial.C (T.P m z j) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
                apply (MvPolynomial.totalDegree_sub _ _).trans
                simp [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X]
              exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s j) hlin)
            have hsum_le : (∑ j : Fin d,
                ((MvPolynomial.X j - MvPolynomial.C (T.P m z j) : MvPolynomial (Fin d) ℝ) ^ s j).totalDegree) ≤
                s.sum fun _ e => e := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
              exact Finset.sum_le_sum fun j _ => hterm j
            exact hsum_le.trans (Finset.le_sup (f := fun s : Fin d →₀ ℕ => s.sum fun _ e => e) hs)
          exact (h1 Q).trans hQdeg
        · intro x
          dsimp only
          rw [hQe (x - T.P m z)]
          have heval : ∀ p : MvPolynomial (Fin d) ℝ,
              MvPolynomial.eval (fun j => x j - T.P m z j) p =
                MvPolynomial.eval (fun j => x j)
                  (MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (T.P m z j)) p) := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C a => simp
            | add p1 p2 ih1 ih2 => simp [ih1,ih2]
            | mul_X p1 j ih1 => simp [ih1]
          exact heval Q
      have hG0 : ∀ j : Fin d, gradient (T.r m) (T.P m T.z) j = vG v i j (zeroMon (dimIn d) n) := fun j => by
        have h1 := (hsp.2.2.2.2.2.2.2.1 j).eqs.1
        dsimp only at h1; rw [evalJet_zero,add_zero] at h1
        rw [hr_eq]; dsimp only [T]; simpa [hPz] using h1.symm
      have hu0' : ∀ j : Fin d, T.u (m - 1) T.z j = vu v i.castSucc j (zeroMon (dimIn d) n) := fun j => by
        have h1 := ((hu_all (m - 1) (by omega)).2 j).eqs.1
        dsimp only at h1; rw [evalJet_zero,add_zero] at h1
        exact h1.symm
      refine ⟨hpoly,?_,?_,?_,?_,?_,?_,hsp.2.2.1,hsp.2.2.2.1,(hu_all m hmq).1,?_⟩
      · rw [hr_eq,bounded_evalJet_centered_iff]
        exact fun α => abs_le.mpr (hst.1 α)
      · have hsq : ‖gradient (T.r m) (T.P m T.z)‖ ^ 2 = 1 := by
          rw [← norm_sq_sum']; simp_rw [hG0]; exact hst.2.1
        nlinarith [norm_nonneg (gradient (T.r m) (T.P m T.z))]
      · have hsq : ‖T.P m z‖ ^ 2 ≤ U ^ 2 := by
          rw [← norm_sq_sum']; dsimp only [T]; rw [hPz]; simpa using hst.2.2.1
        nlinarith [norm_nonneg (T.P m z)]
      · have h1 := hst.2.2.2.1.1
        rw [← hsp.1] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hU.le)
        rwa [mul_one,← mul_assoc,inv_mul_cancel₀ hU.ne',one_mul] at h2
      · rw [show T.l (m - 1) z = vl v i (zeroMon (dimIn d) n) from hsp.1]; exact hst.2.2.2.1.2
      · have h1 := hst.2.2.2.2.1
        rw [inner_eq_sum']; simp_rw [hu0',hG0]
        have h2 : (U⁻¹) ^ 2 ≤ |∑ j : Fin d, vu v i.castSucc j (zeroMon (dimIn d) n) *
            vG v i j (zeroMon (dimIn d) n)| ^ 2 := by
          rw [sq_abs,inv_pow]
          have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hU.le 2))
          rwa [mul_one,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hU.ne'),one_mul] at h3
        nlinarith [abs_nonneg (∑ j : Fin d, vu v i.castSucc j (zeroMon (dimIn d) n) *
          vG v i j (zeroMon (dimIn d) n)),inv_nonneg.mpr hU.le]
      · exact hsp.2.2.2.2.1.mono fun w hw => by
          rw [hr_eq]; dsimp only [T]; rw [hPz]; exact hw
  -- Verify `vcl, vdef1, vdef2` match `T` and `U⁻¹ ≤ T.closing q T.z`
  have hjet_eq : ∀ {a : Mon (dimIn d) n → ℝ} {f : Input d → ℝ},
      Match n (evalJet a) f → a = taylorJet n f := fun hm =>
    evalJet_inj (hm.eqs.trans (Match.symm ⟨(evalJet_smooth _).contDiffAt,hm.right,(evalJet_taylorJet hm.right).2⟩).eqs)
  have hcl_m : Match n (evalJet (vcl v)) (fun h => T.closing q (z + h)) := by
    have hP1 := (hstep_all 1 le_rfl hq).2.2.2.2.2.2.1
    have hPq := (hstep_all q hq le_rfl).2.2.2.2.2.2.1
    have huq := (hu_all q le_rfl).2
    have hsub_m : ∀ j : Fin d, Match n (evalJet (subJet (vP v ⟨0,hq⟩ j) (vP v ⟨q - 1,by omega⟩ j)))
        (fun h => T.P 1 (z + h) j - T.P q (z + h) j) := fun j => by
      have heq : evalJet (subJet (vP v ⟨0,hq⟩ j) (vP v ⟨q - 1,by omega⟩ j)) =
          fun h => evalJet (vP v ⟨0,hq⟩ j) h - evalJet (vP v ⟨q - 1,by omega⟩ j) h :=
        funext fun h => evalJet_sub _ _ h
      rw [heq]; exact (hP1 j).sub (hPq j)
    have hsum := match_sum_jet' Finset.univ
      (fun j => mulJet (subJet (vP v ⟨0,hq⟩ j) (vP v ⟨q - 1,by omega⟩ j)) (vu v (Fin.last q) j))
      (fun j h => (T.P 1 (z + h) j - T.P q (z + h) j) * T.u q (z + h) j)
      (fun j _ => match_mul_jet' (hsub_m j) (huq j))
    have hcl_eq : vcl v = fun α => ∑ j : Fin d,
        mulJet (subJet (vP v ⟨0,hq⟩ j) (vP v ⟨q - 1,by omega⟩ j)) (vu v (Fin.last q) j) α :=
      funext hv.2.2.2.2.2.2.1
    have hcl_fun : (fun h => T.closing q (z + h)) =
        fun h => ∑ j : Fin d, (T.P 1 (z + h) j - T.P q (z + h) j) * T.u q (z + h) j := by
      funext h; unfold Branch.closing; rw [inner_eq_sum']; rfl
    rw [hcl_eq,hcl_fun]; exact hsum
  have hclose : U⁻¹ ≤ T.closing q T.z := by
    have hcl0 : T.closing q z = vcl v (zeroMon (dimIn d) n) := by
      simpa [evalJet_zero] using hcl_m.eqs.1.symm
    have h1 := hv.2.2.2.2.2.2.2.1
    rw [← hcl0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hU.le)
    rwa [mul_one,← mul_assoc,inv_mul_cancel₀ hU.ne',one_mul] at h2
  have hd1_m : ∀ j : Fin d, Match n (evalJet (vdef1 v j)) (fun h => (T.defect q (z + h)).1 j) := fun j => by
    have heq : evalJet (vdef1 v j) = fun h => evalJet (vu v (Fin.last q) j) h - evalJet (vu v 0 j) h := by
      have : vdef1 v j = subJet (vu v (Fin.last q) j) (vu v 0 j) := funext (hv.2.2.2.2.2.2.2.2.1 j)
      funext h; rw [this,evalJet_sub]
    rw [heq]; exact ((hu_all q le_rfl).2 j).sub ((hu_all 0 (Nat.zero_le q)).2 j)
  have hd2_m : ∀ j : Fin d, Match n (evalJet (vdef2 v j)) (fun h => (T.defect q (z + h)).2 j) := fun j => by
    have heq : evalJet (vdef2 v j) =
        fun h => evalJet (vP v ⟨0,hq⟩ j) h - evalJet (vP v ⟨q - 1,by omega⟩ j) h -
          evalJet (mulJet (vcl v) (vu v (Fin.last q) j)) h := by
      have : vdef2 v j = subJet (subJet (vP v ⟨0,hq⟩ j) (vP v ⟨q - 1,by omega⟩ j))
          (mulJet (vcl v) (vu v (Fin.last q) j)) := funext (hv.2.2.2.2.2.2.2.2.2 j)
      funext h; rw [this,evalJet_sub,evalJet_sub]
    rw [heq]
    have hP1 := (hstep_all 1 le_rfl hq).2.2.2.2.2.2.1 j
    have hPq := (hstep_all q hq le_rfl).2.2.2.2.2.2.1 j
    have huq := (hu_all q le_rfl).2 j
    exact (hP1.sub hPq).sub (match_mul_jet' hcl_m huq)
  refine ⟨T,hT_z,hbox,hclose,hjet_eq hms0,fun i => ?_,fun i j => ?_,fun i j => ?_,
    fun i j => ?_,fun i => ?_,hjet_eq hcl_m,fun j => hjet_eq (hd1_m j),fun j => hjet_eq (hd2_m j)⟩
  · have hsp := hstep_all (i.val + 1) (Nat.succ_pos _) i.isLt
    simpa [Nat.add_sub_cancel] using hjet_eq hsp.2.2.2.2.2.1
  · have hsp := hstep_all (i.val + 1) (Nat.succ_pos _) i.isLt
    simpa [Nat.add_sub_cancel] using hjet_eq (hsp.2.2.2.2.2.2.1 j)
  · exact hjet_eq ((hu_all i.val (Nat.lt_succ_iff.mp i.isLt)).2 j)
  · have hsp := hstep_all (i.val + 1) (Nat.succ_pos _) i.isLt
    have h1 := hsp.2.2.2.2.2.2.2.1 j
    have hr_eq : T.r (i.val + 1) = fun x => evalJet (vr v i)
        (x - WithLp.toLp 2 fun t => vP v i t (zeroMon (dimIn d) n)) := by
      funext x; simp [T,rFn,i.isLt]
    rw [hr_eq]; exact hjet_eq (by simpa [Nat.add_sub_cancel] using h1)
  · have hsp := hstep_all (i.val + 1) (Nat.succ_pos _) i.isLt
    have h1 := hsp.2.2.2.2.2.2.2.2
    have hr_eq : T.r (i.val + 1) = fun x => evalJet (vr v i)
        (x - WithLp.toLp 2 fun t => vP v i t (zeroMon (dimIn d) n)) := by
      funext x; simp [T,rFn,i.isLt]
    rw [hr_eq]; exact hjet_eq (by simpa [Nat.add_sub_cancel] using h1)

/-! ## Compactness of the fixed-`U` jet box and final exponent theorem -/

private theorem abs_taylorJet_le_of_bounded {d n : ℕ} {f : Input d → ℝ} {z : Input d} {B : ℝ}
    (hb : bounded f z n B) (α : Mon (dimIn d) n) :
    |taylorJet n (fun h => f (z + h)) α| ≤ B := by
  unfold taylorJet
  let I := (exists_seq_freq (fun t => (α.1 t).val)).choose
  have hfac_nat : 1 ≤ ∏ t : Fin (dimIn d), (α.1 t).val.factorial :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t _ => Nat.factorial_ne_zero _)
  have hfac_ge1 : (1 : ℝ) ≤ ∏ t : Fin (dimIn d), ((α.1 t).val.factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hfac_pos : (0 : ℝ) < ∏ t : Fin (dimIn d), ((α.1 t).val.factorial : ℝ) := by linarith
  have hshift : partialAt (fun h => f (z + h)) 0 (deg α) I = partialAt f z (deg α) I := by
    unfold partialAt; rw [iteratedFDeriv_comp_add_left,add_zero]
  rw [abs_mul,abs_inv,abs_of_pos hfac_pos,hshift]
  have hpb : |partialAt f z (deg α) I| ≤ B := hb (deg α) α.2 I
  have hinv_le : (∏ t : Fin (dimIn d), ((α.1 t).val.factorial : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hfac_ge1
  calc (∏ t : Fin (dimIn d), ((α.1 t).val.factorial : ℝ))⁻¹ * |partialAt f z (deg α) I|
      ≤ 1 * |partialAt f z (deg α) I| := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
    _ = |partialAt f z (deg α) I| := one_mul _
    _ ≤ B := hpb

theorem boxPred_isCompact {d q n : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n)
    {U : ℝ} (hU : ((100 + d + q + n : ℕ) : ℝ) ≤ U) :
    IsCompact {v : BoxIdx d q n → ℝ | BoxPred hq hn U v} := by
  have hU1 : 1 ≤ U := le_trans (by exact_mod_cast (show 1 ≤ 100 + d + q + n by omega)) hU
  have hUpos : 0 < U := by linarith
  obtain ⟨Aup,hAup,hupper⟩ := box_upper_exponent hd hq n
  let BU : ℝ := U ^ Aup
  have hBU1 : 1 ≤ BU := one_le_pow₀ hU1
  let BG : ℝ := compBound d n U BU
  have hBG0 : 0 ≤ BG := le_trans (by positivity) (compBound_ge (by omega) hUpos.le hBU1 n)
  let BG2 : ℝ := (d : ℝ) * (2 ^ n * BG * BG)
  let BW : ℝ := invBound n 1 BG2
  let R : ℝ := max U (max BU (max BG BW))
  have hR_U : U ≤ R := le_max_left _ _
  have hR_BU : BU ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_BG : BG ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hR_BW : BW ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : BoxIdx d q n => isCompact_Icc (a := -R) (b := R))
    (boxPred_isClosed hq hn U) ?_
  intro v hv
  simp only [Set.mem_pi,Set.mem_univ,Set.mem_Icc,true_implies]
  obtain ⟨T,hTz,hB,_,hs0,hl,hP,hu,hG,hW,hcl,hd1,hd2⟩ := branch_of_boxPred hd hq hn hUpos hv
  have hout := hupper U hU T hB
  have hbd_out : ∀ f ∈ outputs T q, bounded f T.z n BU := fun f hf =>
    bounded_le_order (Nat.le_succ n) (hout f hf)
  intro idx
  apply abs_le.mp
  rcases idx with t | (⟨i,α⟩ | (α | (⟨i,α⟩ | (⟨i,j,α⟩ | (⟨i,j,α⟩ | (⟨i,j,α⟩ | (⟨i,α⟩ | (α | (⟨j,α⟩ | ⟨j,α⟩)))))))))
  · -- z
    have ht : |v (Sum.inl t)| ≤ U := by
      have hzt : v (Sum.inl t) = T.z t := by rw [hTz]
      rw [hzt]
      by_cases htd : t.val < d
      · have hp : T.z t = position d T.z ⟨t.val,htd⟩ := by simp [position,coord,t.isLt]
        rw [hp]
        have hna : |position d T.z ⟨t.val,htd⟩| ≤ ‖position d T.z‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (position d T.z) ⟨t.val,htd⟩
        exact hna.trans hB.1
      · have hdim : t.val - d < d - 1 := by
          have htlt := t.isLt; unfold dimIn at htlt; omega
        have hs : T.z t = slope d T.z ⟨t.val - d,hdim⟩ := by
          have hadd : d + (t.val - d) = t.val := by omega
          simp [slope,coord,hadd]
        rw [hs]
        have h2d : 2 * Real.sqrt d ≤ U := by
          have h1 := two_sqrt_le_add_one d
          have h2 : (d : ℝ) + 1 ≤ ((100 + d + q + n : ℕ) : ℝ) := by push_cast; linarith
          linarith
        have hna : |slope d T.z ⟨t.val - d,hdim⟩| ≤ ‖slope d T.z‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (slope d T.z) ⟨t.val - d,hdim⟩
        exact (hna.trans hB.2.1).trans h2d
    exact ht.trans hR_U
  · -- vr
    have hbr := abs_le.mpr ((hv.2.2.2.2.2.1 i).1 α)
    have hfac_nat : 1 ≤ ∏ t : Fin d, (α.1 t).val.factorial :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t _ => Nat.factorial_ne_zero _)
    have hfac1 : (1 : ℝ) ≤ ∏ t : Fin d, ((α.1 t).val.factorial : ℝ) := by
      exact_mod_cast hfac_nat
    rw [abs_mul,abs_of_nonneg (by linarith)] at hbr
    have hle : |vr v i α| ≤ U := by nlinarith [abs_nonneg (vr v i α)]
    exact hle.trans hR_U
  · -- vs0: equals `vu v 0 ⟨d - 1, _⟩` since `s0f h = last (T.u 0 (T.z + h))`!
    have hsame : vs0 v α = vu v 0 ⟨d - 1,by omega⟩ α := by
      rw [hs0,hu 0 ⟨d - 1,by omega⟩]
      simp only [Fin.val_zero]
      have hev : (fun h => (Real.sqrt (1 + ‖slope d (T.z + h)‖ ^ 2))⁻¹) =ᶠ[𝓝 0]
          fun h => T.u 0 (T.z + h) ⟨d - 1,by omega⟩ := by
        have hc : ContinuousAt (fun h : Input d => T.z + h) 0 := continuousAt_const.add continuousAt_id
        have hnh := hB.2.2.1; rw [← add_zero T.z] at hnh
        exact (hc.eventually hnh).mono fun h hh => by
          dsimp only
          have hr := initial_rear (d := d) (by omega) (slope d (T.z + h))
          rw [← hh] at hr
          simpa [last,coord,show d - 1 < d by omega] using hr.symm
      unfold taylorJet
      unfold partialAt
      rw [(hev.iteratedFDeriv (𝕜 := ℝ) (deg α)).eq_of_nhds]
    change |vs0 v α| ≤ R
    rw [hsame,hu 0 ⟨d - 1,by omega⟩]
    exact (abs_taylorJet_le_of_bounded
      (hbd_out _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨0,Nat.zero_le q,⟨d - 1,by omega⟩,rfl⟩))))) α).trans hR_BU
  · -- vl
    change |vl v i α| ≤ R
    rw [hl i]
    exact (abs_taylorJet_le_of_bounded (hbd_out _ (Or.inl ⟨i.val,i.isLt,rfl⟩)) α).trans hR_BU
  · -- vP
    change |vP v i j α| ≤ R
    rw [hP i j]
    exact (abs_taylorJet_le_of_bounded
      (hbd_out _ (Or.inr (Or.inr (Or.inl ⟨i.val + 1,⟨Nat.succ_pos _,i.isLt⟩,j,rfl⟩)))) α).trans hR_BU
  · -- vu
    change |vu v i j α| ≤ R
    rw [hu i j]
    exact (abs_taylorJet_le_of_bounded
      (hbd_out _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i.val,Nat.lt_succ_iff.mp i.isLt,j,rfl⟩))))) α).trans hR_BU
  · -- vG
    change |vG v i j α| ≤ R
    rw [hG i j]
    have hst := hB.2.2.2 (i.val + 1) ⟨Nat.succ_pos _,i.isLt⟩
    have hr_s : ContDiff ℝ ∞ (T.r (i.val + 1)) := hst.1.smooth
    have hg_bd : bounded (fun y => gradient (T.r (i.val + 1)) y j) (T.P (i.val + 1) T.z) n U := by
      have heq : (fun y => gradient (T.r (i.val + 1)) y j) = fun y => fderiv ℝ (T.r (i.val + 1)) y (axis j) :=
        funext fun y => gradient_coord_eq j
      rw [heq]
      have h1 := bounded_le_order (show n + 1 ≤ n + 2 by omega) hst.2.1
      exact ((bounded_succ_iff hr_s.contDiffAt).mp h1).2 j
    have hg_s : ContDiffAt ℝ ∞ (fun y => gradient (T.r (i.val + 1)) y j) (T.P (i.val + 1) T.z) := by
      have heq : (fun y => gradient (T.r (i.val + 1)) y j) = fun y => fderiv ℝ (T.r (i.val + 1)) y (axis j) :=
        funext fun y => gradient_coord_eq j
      rw [heq]; exact (hr_s.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hP_bd : ∀ t : Fin d, bounded (fun w => T.P (i.val + 1) w t) T.z n BU := fun t =>
      hbd_out _ (Or.inr (Or.inr (Or.inl ⟨i.val + 1,⟨Nat.succ_pos _,i.isLt⟩,t,rfl⟩)))
    have hcomp := bounded_comp (by omega) hg_s hst.2.2.2.2.2.2.2.2.1 hUpos.le hBU1 hg_bd hP_bd
    exact (abs_taylorJet_le_of_bounded hcomp α).trans hR_BG
  · -- vW
    change |vW v i α| ≤ R
    rw [hW i]
    have hst := hB.2.2.2 (i.val + 1) ⟨Nat.succ_pos _,i.isLt⟩
    have hr_s : ContDiff ℝ ∞ (T.r (i.val + 1)) := hst.1.smooth
    have hGj_s : ∀ j : Fin d, ContDiffAt ℝ ∞ (fun w => gradient (T.r (i.val + 1)) (T.P (i.val + 1) w) j) T.z := fun j => by
      have hg_s : ContDiff ℝ ∞ (gradient (T.r (i.val + 1))) :=
        (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.comp (hr_s.fderiv_right (m := ∞) (by simp))
      exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hg_s).contDiffAt.comp T.z hst.2.2.2.2.2.2.2.2.1
    have hGj_bd : ∀ j : Fin d, bounded (fun w => gradient (T.r (i.val + 1)) (T.P (i.val + 1) w) j) T.z n BG := fun j => by
      have heq : (fun y => gradient (T.r (i.val + 1)) y j) = fun y => fderiv ℝ (T.r (i.val + 1)) y (axis j) :=
        funext fun y => gradient_coord_eq j
      have hg_bd : bounded (fun y => gradient (T.r (i.val + 1)) y j) (T.P (i.val + 1) T.z) n U := by
        rw [heq]; exact ((bounded_succ_iff hr_s.contDiffAt).mp (bounded_le_order (by omega) hst.2.1)).2 j
      have hg_s : ContDiffAt ℝ ∞ (fun y => gradient (T.r (i.val + 1)) y j) (T.P (i.val + 1) T.z) := by
        rw [heq]; exact (hr_s.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      exact bounded_comp (by omega) hg_s hst.2.2.2.2.2.2.2.2.1 hUpos.le hBU1 hg_bd
        fun t => hbd_out _ (Or.inr (Or.inr (Or.inl ⟨i.val + 1,⟨Nat.succ_pos _,i.isLt⟩,t,rfl⟩)))
    have hD_eq : (fun w => ‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) w)‖ ^ 2) =
        fun w => ∑ j : Fin d, gradient (T.r (i.val + 1)) (T.P (i.val + 1) w) j *
          gradient (T.r (i.val + 1)) (T.P (i.val + 1) w) j := by
      funext w; rw [← norm_sq_sum']; exact Finset.sum_congr rfl fun j _ => sq _
    have hD_s : ContDiffAt ℝ ∞ (fun w => ‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) w)‖ ^ 2) T.z := by
      rw [hD_eq]; exact ContDiffAt.sum fun j _ => (hGj_s j).mul (hGj_s j)
    have hD_bd : bounded (fun w => ‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) w)‖ ^ 2) T.z n BG2 := by
      rw [hD_eq]
      have hs := bounded_sum Finset.univ
        (fun j w => gradient (T.r (i.val + 1)) (T.P (i.val + 1) w) j *
          gradient (T.r (i.val + 1)) (T.P (i.val + 1) w) j)
        (fun _ => 2 ^ n * BG * BG)
        (fun j _ => (hGj_s j).mul (hGj_s j))
        (fun j _ => bounded_mul (hGj_s j) (hGj_s j) (hGj_bd j) (hGj_bd j))
      simpa [BG2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hs
    have hD_lo : (1 : ℝ)⁻¹ ≤ |‖gradient (T.r (i.val + 1)) (T.P (i.val + 1) T.z)‖ ^ 2| := by
      rw [hst.2.2.1]; norm_num
    have hBG2_ge1 : 1 ≤ BG2 := by
      have hBG1 : 1 ≤ BG := hU1.trans (compBound_ge (d := d) (by omega) hUpos.le hBU1 n)
      have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hBGsq : 1 ≤ BG * BG := by nlinarith
      have h2BG : 1 ≤ 2 ^ n * BG * BG := by nlinarith
      dsimp only [BG2]; nlinarith
    have hinv := bounded_inv hD_s le_rfl hBG2_ge1 hD_lo hD_bd
    exact (abs_taylorJet_le_of_bounded hinv α).trans hR_BW
  · -- vcl
    change |vcl v α| ≤ R
    rw [hcl]
    exact (abs_taylorJet_le_of_bounded (hbd_out _ (Or.inr (Or.inl rfl))) α).trans hR_BU
  · -- vdef1
    change |vdef1 v j α| ≤ R
    rw [hd1 j]
    exact (abs_taylorJet_le_of_bounded
      (hbd_out _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,rfl⟩)))))) α).trans hR_BU
  · -- vdef2
    change |vdef2 v j α| ≤ R
    rw [hd2 j]
    exact (abs_taylorJet_le_of_bounded
      (hbd_out _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,rfl⟩)))))) α).trans hR_BU

/-- Main box-exponent theorem: whenever the finite polynomial test `feasible d q n`
fails, `Jet.exponents d q n` is nonempty! -/
theorem exponents_nonempty_of_failure {d q n : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hfail : ¬ feasible d q n) : (exponents d q n).Nonempty := by
  let U₀ : ℝ := ((100 + d + q + n : ℕ) : ℝ)
  have hU₀ : 2 ≤ U₀ := by dsimp only [U₀]; exact_mod_cast (show 2 ≤ 100 + d + q + n by omega)
  let S : Set (Fin 2 → ℝ) :=
    {p | U₀ ≤ p 0 ∧ ∃ v : BoxIdx d q n → ℝ, BoxPred hq hn (p 0) v ∧ p 1 = defectMax hd hn v}
  have hS : IsSemialg S := boxPred_semialg hd hq hn U₀
  have hmono : ∀ U₁ U₂ y, U₀ ≤ U₁ → U₁ ≤ U₂ → ![U₁, y] ∈ S → ![U₂, y] ∈ S := by
    intro U₁ U₂ y h1 h12 ⟨_,v,hv,hy⟩
    exact ⟨h1.trans h12,v,boxPred_mono (by linarith) h12 hv,hy⟩
  have hpos : ∀ U ≥ U₀, ∃ δ > 0, ∀ y, ![U, y] ∈ S → δ ≤ y := by
    intro U hU
    let K : Set (BoxIdx d q n → ℝ) := {v | BoxPred hq hn U v}
    by_cases hne : K.Nonempty
    · have hK : IsCompact K := boxPred_isCompact hd hq hn hU
      obtain ⟨v₀,hv₀K,hmin⟩ := hK.exists_isMinOn hne (defectMax_continuous hd hn).continuousOn
      have hpos0 : 0 < defectMax hd hn v₀ := by
        obtain ⟨T,hTz,hB,hclose,_,_,_,_,_,_,_,hd1,hd2⟩ := branch_of_boxPred hd hq hn (by linarith) hv₀K
        obtain ⟨r,hrn,w,hwg,i,hD⟩ := box_nonvanish hd hq hn (by linarith) hfail hB hclose
        obtain ⟨a,ha⟩ := grid_exists_vec hwg
        have hdef_s : ContDiffAt ℝ ∞ (T.defect q) T.z := hB.defect_smooth (by omega) hq
        let unitW : Input d := ‖gridToInput a‖⁻¹ • gridToInput a
        obtain ⟨hc1,hc2⟩ := defect_iteratedFDeriv_coord hdef_s r unitW i
        have hd1_s : ContDiffAt ℝ ∞ (fun h => (T.defect q (T.z + h)).1 i) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp 0 (shift_smooth' hdef_s).fst
        have hd2_s : ContDiffAt ℝ ∞ (fun h => (T.defect q (T.z + h)).2 i) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp 0 (shift_smooth' hdef_s).snd
        rw [← ha] at hD
        rcases hD with h1 | h2
        · let idx : GridIdx d n := (⟨r,Nat.lt_succ_of_le hrn⟩,a,i,false)
          have hent : defectEntry v₀ idx = (iteratedFDeriv ℝ r (T.defect q) T.z (fun _ => unitW)).1 i := by
            dsimp only [defectEntry,idx]
            simp only [Bool.false_eq_true,↓reduceIte]
            rw [hc1,← iteratedFDeriv_evalJet_diag (vdef1 v₀ i) hrn unitW,hd1 i]
            exact congrArg (fun D => D (fun _ => unitW)) ((evalJet_taylorJet hd1_s).2.2 r hrn)
          have hle : |defectEntry v₀ idx| ≤ defectMax hd hn v₀ :=
            Finset.le_sup' (f := fun j => |defectEntry v₀ j|) (Finset.mem_univ idx)
          rw [hent] at hle
          exact lt_of_lt_of_le (abs_pos.mpr h1) hle
        · let idx : GridIdx d n := (⟨r,Nat.lt_succ_of_le hrn⟩,a,i,true)
          have hent : defectEntry v₀ idx = (iteratedFDeriv ℝ r (T.defect q) T.z (fun _ => unitW)).2 i := by
            dsimp only [defectEntry,idx]
            simp only [↓reduceIte]
            rw [hc2,← iteratedFDeriv_evalJet_diag (vdef2 v₀ i) hrn unitW,hd2 i]
            exact congrArg (fun D => D (fun _ => unitW)) ((evalJet_taylorJet hd2_s).2.2 r hrn)
          have hle : |defectEntry v₀ idx| ≤ defectMax hd hn v₀ :=
            Finset.le_sup' (f := fun j => |defectEntry v₀ j|) (Finset.mem_univ idx)
          rw [hent] at hle
          exact lt_of_lt_of_le (abs_pos.mpr h2) hle
      exact ⟨defectMax hd hn v₀,hpos0,fun y ⟨_,v,hv,hy⟩ => by
        simp only [Matrix.cons_val_one,Matrix.cons_val_fin_one] at hy
        exact hy.symm ▸ hmin hv⟩
    · refine ⟨1,zero_lt_one,fun y ⟨_,v,hv,_⟩ => (hne ⟨v,hv⟩).elim⟩
  obtain ⟨Alo,hAlo,hlower⟩ := semialg_poly_lower hS hU₀ hmono hpos
  obtain ⟨Aup,hAup,hupper⟩ := box_upper_exponent hd hq n
  let A := max Aup Alo
  refine ⟨A,le_trans hAup (le_max_left _ _),fun U hU T hB => ⟨fun f hf => ?_,fun hclose => ?_⟩⟩
  · have hU1 : 1 ≤ U := le_trans (by linarith : (1 : ℝ) ≤ U₀) hU
    exact bounded_mono (pow_le_pow_right₀ hU1 (le_max_left _ _)) (hupper U hU T hB f hf)
  · have hU1 : 1 ≤ U := le_trans (by linarith : (1 : ℝ) ≤ U₀) hU
    obtain ⟨v,hv,hent⟩ := boxPred_of_branch hd hq hn (by linarith) hB hclose
    have hmem : ![U, defectMax hd hn v] ∈ S := ⟨hU,v,hv,rfl⟩
    have hlb : (U ^ Alo)⁻¹ ≤ defectMax hd hn v := hlower U hU (defectMax hd hn v) hmem
    have hlbA : (U ^ A)⁻¹ ≤ defectMax hd hn v :=
      le_trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hU1 (le_max_right _ _))) hlb
    obtain ⟨idx,_,hmax⟩ := Finset.exists_mem_eq_sup' (gridIdx_nonempty hd hn) (fun j => |defectEntry v j|)
    unfold defectMax at hlbA
    rw [hmax] at hlbA
    rcases idx with ⟨⟨r,hr⟩,a,i,b⟩
    have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
    refine ⟨r,hrn,gridToInput a,gridToInput_grid hd a,i,?_⟩
    have he := hent (⟨r,hr⟩,a,i,b)
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte] at he
      left; rwa [← he]
    · simp only [↓reduceIte] at he
      right; rwa [← he]

/-- Corollary: `Jet.failures d q` nonempty automatically implies `Jet.exponents d q (index d q)`
is nonempty! -/
theorem exponents_nonempty_of_failures {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hf : (failures d q).Nonempty) : (exponents d q (index d q)).Nonempty := by
  have hmem : index d q ∈ failures d q := Nat.sInf_mem hf
  exact exponents_nonempty_of_failure hd hq hmem.1 hmem.2

end Jet
end Weyl
