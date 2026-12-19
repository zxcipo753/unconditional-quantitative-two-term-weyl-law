module
public import TwoTermWeylLawLean.StrainPatch

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

def symm (w : Fin d → bulk Ω) (i j : Fin d) : Space Ω :=
  (w i).val (some j) + (w j).val (some i)

def combine {X : Type} [AddCommGroup X] [Module ℂ X] (w : Fin d → X)
    (i j : Fin d) (c b : ℝ) := (c:ℂ) • w i + (b:ℂ) • w j

theorem quadratic (w : Fin d → bulk Ω) (i j : Fin d) (c b : ℝ) {B : ℝ}
    (h : ∀ i j, ‖symm w i j‖ ≤ B) :
    let a := combine w i j c b
    ‖(c:ℂ) • a.val (some i) + (b:ℂ) • a.val (some j)‖ ≤ (|c|+|b|)^2 * B := by
  intro a
  have hd (k : Fin d) : ‖(w k).val (some k)‖ ≤ B := by
    have hh := h k k
    rw [symm,← two_smul ℂ,norm_smul,Complex.norm_ofNat] at hh
    linarith [norm_nonneg ((w k).val (some k))]
  have he : (c:ℂ) • a.val (some i) + (b:ℂ) • a.val (some j) =
      (c:ℂ)^2 • (w i).val (some i) + ((c:ℂ)*b) • symm w i j +
      (b:ℂ)^2 • (w j).val (some j) := by
    simp only [a,combine,Submodule.coe_add,Submodule.coe_smul_of_tower,
      PiLp.add_apply,PiLp.smul_apply,symm]
    module
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have hp : 0 ≤ B := (norm_nonneg _).trans (hd i)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hd i) (by positivity))
    (mul_le_mul_of_nonneg_left (h i j) (by positivity)))
    (mul_le_mul_of_nonneg_left (hd j) (by positivity))).trans ?_
  linarith only [show 0 ≤ |c| * |b| * B by positivity]

theorem combined_bound (w : Fin d → bulk Ω) (v : Fin d → Space Ω)
    (hΩ : Domain Ω) (ho : IsOpen U) (hs : U ⊆ Ω) (i j : Fin d) (c b : ℝ)
    {A B t : ℝ} (ht : 0 < t)
    (hin : ∀ s ∈ Ioc 0 t, ∀ x ∈ closure U, x + s • (c • axis i + b • axis j) ∈ Ω)
    (hv : ∀ k, ∀ᵐ x ∂dx Ω, x ∈ (fun z => z + t • (c • axis i + b • axis j)) '' closure U →
      v k x = inc Ω (w k) x)
    (ha : ∀ k, ‖v k‖ ≤ A) (hb : ∀ k l, ‖symm w k l‖ ≤ B) :
    (∫ x in U, ‖(c:ℂ) * inc Ω (w i) x + (b:ℂ) * inc Ω (w j) x‖^2) ≤
      ((|c|+|b|)*A + (|c|+|b|)^2*B*t)^2 := by
  let a := combine w i j c b
  let z := combine v i j c b
  have comb (f : Fin d → Space Ω) : ∀ᵐ x ∂dx Ω, combine f i j c b x =
      (c:ℂ) * f i x + (b:ℂ) * f j x := by
    filter_upwards [Lp.coeFn_add ((c:ℂ) • f i) ((b:ℂ) • f j),
      Lp.coeFn_smul (c:ℂ) (f i),Lp.coeFn_smul (b:ℂ) (f j)] with x hx hc hb'
    simp only [combine,hx,Pi.add_apply,hc,hb',Pi.smul_apply,smul_eq_mul]
  have hh : ∀ᵐ x ∂dx Ω, inc Ω a x =
      (c:ℂ) * inc Ω (w i) x + (b:ℂ) * inc Ω (w j) x := by
    unfold a combine
    rw [map_add,map_smul,map_smul]
    exact comb (fun k => inc Ω (w k))
  have h := line_bound hΩ a ho hs ht hin (v := z) (by
    filter_upwards [hh,comb v,hv i,hv j] with x hx hz hi hj h
    exact hz.trans (by rw [hi h,hj h,hx]))
  have hz : ‖z‖ ≤ (|c|+|b|)*A := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,add_mul]
    gcongr <;> apply ha
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.trans ?_)
  · filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hh] with x hx
    rw [hx]
  · exact pow_le_pow_left₀ (by positivity) (add_le_add hz
      (mul_le_mul_of_nonneg_right (quadratic w i j c b hb) ht.le)) 2

end Weyl.Strain
