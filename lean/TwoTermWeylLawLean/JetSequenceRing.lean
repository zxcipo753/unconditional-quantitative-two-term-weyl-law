module

public import TwoTermWeylLawLean.JetDifferentialCore

@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Infinite

variable {k : ℕ}

def smooth (k : ℕ) : Subalgebra ℚ (ℕ → V k → ℝ) where
  carrier := {f | ∀ n, ContDiff ℝ ∞ (f n)}
  mul_mem' := fun hf hg n => (hf n).mul (hg n)
  add_mem' := fun hf hg n => (hf n).add (hg n)
  algebraMap_mem' _ := fun _ => contDiff_const

def center (k : ℕ) : smooth k →+* ℝ* where
  toFun f := Hyperreal.ofSeq fun n => f.val n 0
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem reg (f : smooth k) (n : ℕ) : ContDiff ℝ ∞ (f.val n) := f.property n

def partialAdd (i : Fin k) : smooth k →+ smooth k where
  toFun f := ⟨fun n x => fderiv ℝ (f.val n) x (axis i), fun n =>
    ((reg f n).fderiv_right (by simp)).clm_apply contDiff_const⟩
  map_zero' := by
    apply Subtype.ext
    funext n x
    change fderiv ℝ (fun _ : V k => (0:ℝ)) x (axis i) = 0
    simp
  map_add' f g := by
    apply Subtype.ext
    funext n x
    change fderiv ℝ (f.val n + g.val n) x (axis i) =
      fderiv ℝ (f.val n) x (axis i) + fderiv ℝ (g.val n) x (axis i)
    rw [fderiv_add ((reg f n).differentiable (by simp) x)
      ((reg g n).differentiable (by simp) x)]
    rfl

def delta (i : Fin k) : Derivation ℚ (smooth k) (smooth k) :=
  Derivation.mk' (partialAdd i).toRatLinearMap (by
    intro f g
    apply Subtype.ext
    funext n x
    change fderiv ℝ (f.val n * g.val n) x (axis i) =
      f.val n x * fderiv ℝ (g.val n) x (axis i) + g.val n x * fderiv ℝ (f.val n) x (axis i)
    rw [fderiv_mul ((reg f n).differentiable (by simp) x)
      ((reg g n).differentiable (by simp) x)]
    rfl)

theorem commute (i j : Fin k) (f : smooth k) :
    delta i (delta j f) = delta j (delta i f) := by
  apply Subtype.ext
  funext n x
  have hd := ((reg f n).fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp) x
  change fderiv ℝ (fun y => fderiv ℝ (f.val n) y (axis j)) x (axis i) =
    fderiv ℝ (fun y => fderiv ℝ (f.val n) y (axis i)) x (axis j)
  have he (a : Fin k) : fderiv ℝ (fun y => fderiv ℝ (f.val n) y (axis a)) x =
      (fderiv ℝ (f.val n) x).comp (0 : V k →L[ℝ] V k) +
        (fderiv ℝ (fderiv ℝ (f.val n)) x).flip (axis a) :=
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (axis a) x)).fderiv
  rw [he,he]
  change fderiv ℝ (f.val n) x 0 + fderiv ℝ (fderiv ℝ (f.val n)) x (axis i) (axis j) =
    fderiv ℝ (f.val n) x 0 + fderiv ℝ (fderiv ℝ (f.val n)) x (axis j) (axis i)
  apply congrArg (_ + ·)
  exact ((reg f n).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

abbrev Series (k : ℕ) := Core delta (center k)

def coeff (k : ℕ) := eval delta (center k)
def seriesD (i : Fin k) := diff delta (center k) i
def series (k : ℕ) := proj delta (center k)

theorem series_commute (i j : Fin k) (x : Series k) :
    seriesD i (seriesD j x) = seriesD j (seriesD i x) := by
  obtain ⟨f,rfl⟩ := onto delta (center k) x
  simp only [seriesD,diff_proj,commute i j]

theorem flat_of_match (f g : smooth k)
    (h : ∀ j, ∀ᶠ n in atTop, Match j (f.val n) (g.val n)) : series k f = series k g := by
  rw [← sub_eq_zero,← map_sub]
  apply (proj_zero delta (center k) _).mpr
  intro l
  induction l generalizing f g with
  | nil =>
    rw [word,map_sub,sub_eq_zero]
    exact Germ.coe_eq.mpr ((h 0).mono (fun _ hn => hn.eqs.1) |>.filter_mono Nat.hyperfilter_le_atTop)
  | cons i l ih =>
    rw [word,map_sub]
    apply ih
    intro j
    filter_upwards [h (j+1)] with n hn
    exact (hn.axis_deriv (by omega) i).lower (by omega)

end Weyl.Jet.Infinite
