module
public import TwoTermWeylLawLean.StrainDetect
public import TwoTermWeylLawLean.Upgrade58.NaturalGrowth

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Strain
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω U : Set (V d)} {u : VectorField d}

variable {S : Spectrum d}

def allFields (Ω : Set (V d)) (u : VectorField d) := ∀ i, H1 Ω (u.entry i)

theorem compare (hΩ : Domain Ω) (hs : BasisFor Ω (frontier Ω) 0 S) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ r : ℝ in atTop, ∀ n ∈
      dimensions (allFields Ω) (velocityMass Ω) (strain Ω) .closed (r^2),
      n ≤ d * (below S .closed (F*r)).ncard := by
  classical
  obtain ⟨F,hF,h⟩ := detection hΩ hs
  refine ⟨F,hF,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨k,hk,hk'⟩ := hr
  rintro n ⟨w,hw⟩
  let f := fun (i : Fin d) (v : VectorField d) => (scaleField k (v.entry i)).f
  have hm (i : Fin d) (j : Fin n) : MemLp (f i (w j)) 2 (dx Ω) := by
    have hh := (hw (Pi.single j 1) (by intro he; simpa using congrFun he j)).1 i
    have he : ∑ l, (Pi.single j (1:ℂ) : Fin n → ℂ) l • w l = w j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Pi.single_eq_of_ne hl]
      · simp
    rw [he] at hh
    exact scale_mem hh.1 hk.continuous hΩ
      ((ae_restrict_mem hΩ.2.2.1.measurableSet).mono fun _ hx => subset_closure hx)
  have he (i : Fin d) (z : Fin n → ℂ) :
      f i (∑ j, z j • w j) = ∑ j, z j • f i (w j) := by
    funext x
    simp only [f,scaleField,VectorField.entry,Finset.sum_apply,Pi.smul_apply,
      Prod.fst_sum,Prod.smul_fst,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  let T := Fin d × ↥(below S .closed (F*r))
  let v := fun j (a : T) => pair Ω (f a.1 (w j)) (S.φ a.2).f
  have hl : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz j
    by_contra hne
    obtain ⟨ha,hp,hc⟩ := hw z (fun h => hne (congrFun h j))
    obtain ⟨i,l,hl,hl'⟩ := hk' _ ha hp hc
    apply hl'
    change pair Ω (f i _) (S.φ l).f = _
    rw [he,Clamped.pair_sum (hs.1 l).1.1.1 _ (hm i)]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] using
      congrFun hz (⟨i,⟨l,hl⟩⟩ : T)
  let := (finite_below hs .closed (F*r)).fintype
  simpa only [Module.finrank_pi,T,Fintype.card_prod,Set.fintypeCard_eq_ncard,
    Fintype.card_fin] using hl.fintype_card_le_finrank

theorem polynomial (hΩ : Domain Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℝ in atTop, ∀ n ∈
      dimensions (allFields Ω) (velocityMass Ω) (strain Ω) .closed (r^2),
      (n:ℝ) ≤ B*r^d := by
  obtain ⟨S,hs⟩ := Dirichlet.basis hΩ
  obtain ⟨F,hF,h⟩ := compare hΩ hs
  have hd := isClosed_frontier (s := Ω) |>.measurableSet
  obtain ⟨A,hA,ha⟩ := natural_growth hΩ hd ((constantOp_iff hd 0).mpr hs)
  refine ⟨d*A*F^d+1,by positivity,?_⟩
  filter_upwards [h,(tendsto_id.const_mul_atTop hF).eventually ha,eventually_gt_atTop 0]
    with r hr hr' hp
  intro n hn
  calc
    (n:ℝ) ≤ d * count S.μ .closed 1 (F*r) := by
      simpa [count,below] using (Nat.cast_le (α := ℝ)).mpr (hr n hn)
    _ ≤ d * (A*(F*r)^d) := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_pow]; linarith only [show 0 ≤ r^d by positivity]

end Weyl.Strain
