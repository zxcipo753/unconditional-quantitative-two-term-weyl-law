module
public import TwoTermWeylLawLean.WindowSystems

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Windows
open Upgrade58.NonlocalRobinTraceNorm
variable {d : ℕ} {N : ℝ → ℝ} {A B : ℝ}
variable {Ω D : Set (V d)} {σ : V d → ℝ} {S R : Spectrum d}

/-- The positive coclosed one-form spectrum is the transverse reference.
The degree-zero spectrum contributes the longitudinal branch. -/
def formCount {p : ℕ} (Ω : Set (V d)) (w : Wall) (co : Bool) (t : ℝ) : ℝ :=
  (sSup (modeDims (hodgeMode (p:=p) Ω w co) (formPair Ω) .closed (t^2)) : ℕ)

def transverse (Ω : Set (V d)) (w : Wall) := formCount (p:=1) Ω w true

def longitudinal (Ω : Set (V d)) (w : Wall) := formCount (p:=0) Ω w false

def branches (Ω : Set (V d)) (w : Wall) (l t : ℝ) :=
  transverse Ω w t + longitudinal Ω w (t / Real.sqrt (l+2))

theorem form_order {p : ℕ} {w : Wall} {co : Bool}
    (h : PositiveLaw Ω (hodgeMode (p:=p) Ω w co) (formPair Ω) 1 A B) :
    MonotoneOn (formCount (p:=p) Ω w co) (Ioi 0) := by
  intro x hx y _ he
  apply Nat.cast_le.mpr
  apply csSup_le_csSup' ((h .closed).1 _)
  rintro n ⟨u,s,hs,ho⟩
  exact ⟨u,s,fun i => ⟨(hs i).1,le_trans (hs i).2.1 (pow_le_pow_left₀
    (le_of_lt hx) he _),(hs i).2.2⟩,ho⟩

theorem transverse_law (hΩ : Domain Ω) (hf : FormMeans Ω) (w : Wall) :
    MonotoneOn (transverse Ω w) (Ioi 0) ∧
    Law Ω (transverse Ω w) (((d:ℝ)-1)*a d) (w.sign*((d:ℝ)-3)*b d) := by
  have hd := hΩ.1
  have h := ((form_means hΩ).mp hf).2 1 one_pos (by omega) w
  refine ⟨form_order h,?_⟩
  simpa only [transverse,formCount,Nat.choose_one_right,Nat.cast_sub
    (show 1 ≤ d by omega),Nat.cast_one,degree_one_surface hd,div_one] using! (h .closed).2

theorem branch_law (hΩ : Domain Ω) (hf : FormMeans Ω) (w : Wall) {l : ℝ} (hl : 0 < d*l+2) :
    MonotoneOn (branches Ω w l) (Ioi 0) ∧
    Law Ω (branches Ω w l)
      (a d * (((d:ℝ)-1) + speedFactor d (Real.sqrt (l+2))))
      (w.sign*b d * (((d:ℝ)-3) + speedFactor (d-1) (Real.sqrt (l+2)))) := by
  have hd : (2:ℝ) ≤ d := by exact_mod_cast hΩ.1
  have hc : 0 < Real.sqrt (l+2) := Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨hm,ht⟩ := transverse_law hΩ hf w
  have h := ((form_means hΩ).mp hf).1 0 (Nat.zero_le _) w
  have hu : Law Ω (longitudinal Ω w) (a d) (w.sign*b d) := by
    simpa only [longitudinal,formCount,Nat.choose_zero_right,Nat.cast_one,diffChoose_zero,
      mul_one,one_mul,div_one] using! (h .closed).2
  constructor
  · intro x hx y hy hxy
    exact add_le_add (hm hx hy hxy) (form_order h (div_pos hx hc) (div_pos hy hc)
      (div_le_div_of_nonneg_right hxy hc.le))
  convert ht.add (hu.rescale hc) using 1
  · rfl
  · simp only [speedFactor,div_eq_mul_inv]; ring
  · simp only [speedFactor,div_eq_mul_inv]; ring

def trialCount (Ω : Set (V d)) (P : VectorField d → Prop) (Q : VectorField d → ℝ)
    (t : ℝ) : ℝ := (sSup (dimensions P (velocityMass Ω) Q .closed (t^2)) : ℕ)

theorem trial_order {P : VectorField d → Prop} {Q : VectorField d → ℝ}
    (hg : Strain.Growth Ω P Q) : MonotoneOn (trialCount Ω P Q) (Ioi 0) := by
  intro x hx y _ he
  apply Nat.cast_le.mpr
  apply csSup_le_csSup' (hg.1 .closed _)
  rintro n ⟨u,hu⟩
  refine ⟨u,fun z hz => ?_⟩
  obtain ⟨hp,hm,hq⟩ := hu z hz
  exact ⟨hp,hm,le_trans hq (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_of_lt hx) he _) hm.le)⟩


end Weyl.Windows
