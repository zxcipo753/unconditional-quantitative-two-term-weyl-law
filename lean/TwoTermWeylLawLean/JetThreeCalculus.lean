module

public import TwoTermWeylLawLean.JetThreeAlgebra

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Tri

open Variation TrivSqZeroExt

variable {d k : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : V k → E} {u w P : V k → V d} {l : V k → ℝ}

def der (f : V k → E) (y : V k) (s : V k) := fderiv ℝ f s y

def val (x : V k) (f : V k → E) := (f 0, der f x 0)

/-- The direction has first variation z when the base moves along x. -/
def changeD (x : V k) (f : V k → E) (Y : Z k) :=
  (der f Y.1 0, der (der f Y.1) x 0 + der f Y.2 0)

def scalar (x : V k) (l : V k → ℝ) : R := val x l
def delta (x : V k) (l : V k → ℝ) (Y : Z k) : R := changeD x l Y

theorem smooth_der (hf : ContDiff ℝ ∞ f) (y : V k) : ContDiff ℝ ∞ (der f y) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem der_eq {s : V k} {b : E} {x : V k} (h : TestD f s x b) : der f x s = b := by
  obtain ⟨D,hD,hx⟩ := h
  rw [der,hD.fderiv,hx]

theorem eval_der (hf : ContDiff ℝ ∞ f) (x y s : V k) :
    der (der f y) x s = fderiv ℝ (fderiv ℝ f) s x y := by
  have ht := TestD.of_diff ((hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).differentiable
    (by simp) s) x
  have h := ht.apply_map (TestD.const s x y)
  rw [map_zero,zero_add] at h
  exact der_eq h

theorem der_symm (hf : ContDiff ℝ ∞ f) (x y : V k) :
    der (der f y) x = der (der f x) y := by
  ext s
  rw [eval_der hf,eval_der hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq x y

theorem val_same (x : V k) (h : same 1 f g) : val x f = val x g := by
  simp only [val,der,h.1,h.fst le_rfl]

theorem change_same (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : same 2 f g) (x : V k) (Y : Z k) : changeD x f Y = changeD x g Y := by
  have h' := (Match.derivative (show Match 2 f g from
    ⟨hf.contDiffAt,hg.contDiffAt,h⟩) (by decide)).eqs.fst (by decide)
  simp only [changeD,eval_der hf,eval_der hg]
  simp only [der,h.fst (by decide),h']

theorem change_sub_dir (x : V k) (Y Z' : Z k) (hf : ContDiff ℝ ∞ f) :
    changeD x f (Y-Z') = changeD x f Y - changeD x f Z' := by
  simp only [changeD,eval_der hf]
  simp only [der,Prod.fst_sub,Prod.snd_sub,map_sub]
  apply Prod.ext
  · rfl
  · simp only [Prod.snd_sub]; abel

theorem val_sub (x : V k) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    val x (fun t => f t - g t) = val x f - val x g :=
  Prod.ext rfl (der_eq ((first_test hf x).sub (first_test hg x)))

theorem val_add (x : V k) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    val x (fun t => f t + g t) = val x f + val x g :=
  Prod.ext rfl (der_eq ((first_test hf x).add (first_test hg x)))

theorem val_mul (x : V k) (hl : ContDiff ℝ ∞ l) (hu : ContDiff ℝ ∞ u) :
    val x (fun t => l t • u t) = mul (scalar x l) (val x u) :=
  Prod.ext rfl (der_eq ((first_test hl x).smul (first_test hu x)))

theorem val_dot (x : V k) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    scalar x (fun t => ⟪u t,w t⟫) = dot (val x u) (val x w) :=
  TrivSqZeroExt.ext rfl (der_eq ((first_test hu x).dot (first_test hw x)))

theorem change_sub (x : V k) (Y : Z k) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    changeD x (fun t => f t - g t) Y = changeD x f Y - changeD x g Y := by
  have he (y) : der (fun t => f t - g t) y = fun t => der f y t - der g y t := by
    exact funext fun t => der_eq ((TestD.of_diff (hf.differentiable (by simp) t) y).sub
      (TestD.of_diff (hg.differentiable (by simp) t) y))
  have h := der_eq ((first_test (smooth_der hf Y.1) x).sub (first_test (smooth_der hg Y.1) x))
  simp only [changeD,he,h]
  unfold der
  apply Prod.ext
  · rfl
  · simp only [Prod.snd_sub]; abel

theorem change_mul (x : V k) (Y : Z k) (hl : ContDiff ℝ ∞ l) (hu : ContDiff ℝ ∞ u) :
    changeD x (fun t => l t • u t) Y =
      mul (scalar x l) (changeD x u Y) + mul (delta x l Y) (val x u) := by
  have he (y) : der (fun t => l t • u t) y =
      fun t => l t • der u y t + der l y t • u t :=
    funext fun t => der_eq ((TestD.of_diff (hl.differentiable (by simp) t) y).smul
      (TestD.of_diff (hu.differentiable (by simp) t) y))
  have h := der_eq (((first_test hl x).smul (first_test (smooth_der hu Y.1) x)).add
    ((first_test (smooth_der hl Y.1) x).smul (first_test hu x)))
  simp only [changeD,he,h]
  apply Prod.ext
  · rfl
  · simp only [Prod.snd_add,mul,scalar,delta,val,changeD,fst_mk,snd_mk,der]
    module

theorem dot_shift (x : V k) (Y : Z k) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    delta x (fun t => ⟪u t,w t⟫) Y =
      dot (val x u) (changeD x w Y) + dot (changeD x u Y) (val x w) := by
  have he (y) : der (fun t => ⟪u t,w t⟫) y =
      fun t => ⟪u t,der w y t⟫ + ⟪der u y t,w t⟫ :=
    funext fun t => der_eq ((TestD.of_diff (hu.differentiable (by simp) t) y).dot
      (TestD.of_diff (hw.differentiable (by simp) t) y))
  have h := der_eq (((first_test hu x).dot (first_test (smooth_der hw Y.1) x)).add
    ((first_test (smooth_der hu Y.1) x).dot (first_test hw x)))
  unfold delta changeD
  simp only [he,h]
  apply TrivSqZeroExt.ext
  · rfl
  · rw [snd_add]
    simp only [dot,val,snd_mk,inner_add_right,inner_add_left,der]
    ring

theorem unit_eq (hu : ContDiff ℝ ∞ u)
    (he : same 2 (fun t => ⟪u t,u t⟫) (fun _ => 1)) (x : V k) (Y : Z k) :
    dot (val x u) (val x u) = 1 ∧ dot (changeD x u Y) (val x u) = 0 := by
  constructor
  · rw [← val_dot x hu hu,scalar,val_same x (he.lower (by decide))]
    simp [val,der]
    rfl
  · have h := dot_shift x Y hu hu
    unfold delta at h
    rw [change_same (hu.inner ℝ hu) contDiff_const he,dot_comm (val x u)] at h
    apply twice_cancel
    rw [← h]
    have hh : der (fun _ : V k => (1 : ℝ)) Y.1 = fun _ => 0 := by ext; simp [der]
    rw [changeD,hh]
    simp [der]
    rfl

end Weyl.Jet.Tri
