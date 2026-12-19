module
public import TwoTermWeylLawLean.R9Ivrii.BoundedCycle
public import Mathlib.Analysis.Real.Hyperreal

/-! # Coefficientwise transfer of arbitrary jets to a single formal series -/
@[expose] public section
noncomputable section
open MvPowerSeries Filter
namespace Ivrii.AppendixA.Transfer
open Formal

variable {σ τ : Type}
abbrev Seq := ℕ → ℝ
def ev (k : ℕ) : Seq →+* ℝ := Pi.evalRingHom (fun _ : ℕ => ℝ) k
def val : Seq →+* ℝ* := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
theorem val_ne {f : Seq} (h : ∀ k, f k ≠ 0) : val f ≠ 0 := by
  intro he
  have ha : f =ᶠ[hyperfilter ℕ] (fun _ => (0 : ℝ)) := Germ.coe_eq.mp he
  obtain ⟨k,hk⟩ := ha.exists
  exact h k hk

theorem val_pos {f : Seq} (h : ∀ k, 0 < f k) : 0 < val f :=
  Hyperreal.ofSeq_lt_ofSeq (f := fun _ => 0) (g := f) |>.mpr (Eventually.of_forall h)

def pack (f : ℕ → MvPowerSeries σ ℝ) : MvPowerSeries σ Seq := fun i k => coeff i (f k)
def up (f : ℕ → MvPowerSeries σ ℝ) : MvPowerSeries σ ℝ* := MvPowerSeries.map val (pack f)

@[simp] theorem eval_pack (k : ℕ) (f : ℕ → MvPowerSeries σ ℝ) :
    MvPowerSeries.map (ev k) (pack f) = f k := by
  ext i
  rw [coeff_map]
  rfl

theorem pack_ext {f : ℕ → MvPowerSeries σ ℝ} {g : MvPowerSeries σ Seq}
    (h : ∀ k, f k = MvPowerSeries.map (ev k) g) : pack f = g := by
  ext i k
  change coeff i (f k) = _
  rw [h k,coeff_map]
  rfl

theorem up_subst [Finite σ] (f : ℕ → MvPowerSeries σ ℝ)
    (a : σ → ℕ → MvPowerSeries τ ℝ) (ha : ∀ i k, constantCoeff (a i k) = 0) :
    up (fun k => subst (fun i => a i k) (f k)) = subst (fun i => up (a i)) (up f) := by
  have hs : HasSubst (fun i => pack (a i)) := hasSubst_of_constantCoeff_zero (by
    intro i
    ext k
    exact ha i k)
  unfold up
  rw [← map_subst hs]
  congr 1
  apply pack_ext
  intro k
  rw [map_subst hs]
  simp only [eval_pack]

theorem up_partial (f : ℕ → MvPowerSeries σ ℝ) (i : σ) :
    up (fun k => pderiv i (f k)) = pderiv i (up f) := by
  have hp : pack (fun k => pderiv i (f k)) = pderiv i (pack f) := by
    ext j k
    change coeff j (pderiv i (f k)) = _
    rw [coeff_pderiv,coeff_pderiv]
    simp only [Pi.mul_apply,Pi.natCast_apply,Pi.add_apply,Pi.one_apply]
    rfl
  unfold up
  rw [hp]
  ext j
  rw [coeff_map,coeff_pderiv,coeff_pderiv,coeff_map,map_mul,map_add,map_natCast,map_one]

theorem up_constant (f : ℕ → MvPowerSeries σ ℝ) :
    constantCoeff (up f) = val (fun k => constantCoeff (f k)) := by
  rw [up,constantCoeff_map]
  rfl

theorem up_jet {n : ℕ} {f g : ℕ → R n} (h : ∀ k, jet k (f k) = jet k (g k)) :
    up f = up g := by
  ext i
  rw [up,up,coeff_map,coeff_map]
  apply Germ.coe_eq.mpr
  apply Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [eventually_ge_atTop i.degree] with k hk
  exact jet_eq_iff.mp (h k) i hk


theorem up_C (x : Seq) :
    up (σ := σ) (fun k => C (x k)) = C (val x) := by
  unfold up
  rw [← MvPowerSeries.map_C]
  congr 1
  apply pack_ext
  intro k
  rw [MvPowerSeries.map_C]
  rfl

theorem up_zero  :
    up (σ := σ) (fun _ => 0) = 0 := by
  have h : pack (σ := σ) (fun _ => 0) = 0 := by
    apply pack_ext
    intro k
    simp only [map_zero]
  unfold up
  rw [h,map_zero]

theorem up_one  :
    up (σ := σ) (fun _ => 1) = 1 := by
  have h : pack (σ := σ) (fun _ => 1) = 1 := by
    apply pack_ext
    intro k
    simp only [map_one]
  unfold up
  rw [h,map_one]

theorem up_two  :
    up (σ := σ) (fun _ => 2) = 2 := by
  have h : pack (σ := σ) (fun _ => 2) = 2 := by
    apply pack_ext
    intro k
    simp only [map_ofNat]
  unfold up
  rw [h,map_ofNat]

theorem up_mul (f g : ℕ → MvPowerSeries σ ℝ) :
    up (σ := σ) (fun k => f k * g k) = up f * up g := by
  have h : pack (σ := σ) (fun k => f k * g k) = pack f * pack g := by
    apply pack_ext
    intro k
    simp only [map_mul,eval_pack]
  unfold up
  rw [h,map_mul]

theorem up_add (f g : ℕ → MvPowerSeries σ ℝ) :
    up (σ := σ) (fun k => f k + g k) = up f + up g := by
  have h : pack (σ := σ) (fun k => f k + g k) = pack f + pack g := by
    apply pack_ext
    intro k
    simp only [map_add,eval_pack]
  unfold up
  rw [h,map_add]

theorem up_sub (f g : ℕ → MvPowerSeries σ ℝ) :
    up (σ := σ) (fun k => f k - g k) = up f - up g := by
  have h : pack (σ := σ) (fun k => f k - g k) = pack f - pack g := by
    apply pack_ext
    intro k
    simp only [map_sub,eval_pack]
  unfold up
  rw [h,map_sub]

theorem up_neg (f : ℕ → MvPowerSeries σ ℝ) :
    up (σ := σ) (fun k => -(f k)) = -(up f) := by
  have h : pack (σ := σ) (fun k => -(f k)) = -(pack f) := by
    apply pack_ext
    intro k
    simp only [map_neg,eval_pack]
  unfold up
  rw [h,map_neg]

end Ivrii.AppendixA.Transfer
