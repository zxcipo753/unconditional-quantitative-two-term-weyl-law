module
public import TwoTermWeylLawLean.WindowSystems
public import TwoTermWeylLawLean.Upgrade58.InteriorBound

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped ContDiff Topology ENNReal

namespace Weyl.Plate
open Dirichlet Boundary Upgrade58.NonlocalRobinTraceNorm
open scoped ComplexConjugate
variable {d : ℕ} {Ω : Set (V d)} {f : Func d} {S : Spectrum d}
def WeakInterior (Ω U : Set (V d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (u : weak Ω) (v : Space Ω),
    (∀ᵐ x ∂dx Ω, t ≤ sd Ω x → v x = value Ω u x) →
    (∫ x in U, ‖value Ω u x‖^2 ∂dx Ω) ≤ C * (‖v‖^2 + t^2*‖u‖^2)

theorem weak_interior (hΩ : Domain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (u : weak Ω) (v : Space Ω),
      (∀ᵐ x ∂dx Ω, t ≤ sd Ω x → v x = value Ω u x) →
      ‖value Ω u‖^2 ≤ C * (‖v‖^2 + t^2*‖u‖^2) := by
  have main : WeakInterior Ω (closure Ω) := by
    refine hΩ.2.2.2.1.isCompact_closure.induction_on (p := WeakInterior Ω) ?_ ?_ ?_ ?_
    · refine ⟨1,one_pos,Eventually.of_forall fun t u v _ => ?_⟩
      rw [setIntegral_empty]; positivity
    · rintro S T hs ⟨C,hC,h⟩
      refine ⟨C,hC,?_⟩
      filter_upwards [h] with t ht
      intro u v hv
      exact (integral_mono_measure (Measure.restrict_mono hs le_rfl)
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Lp.memLp (value Ω u)).norm.integrable_sq.restrict).trans (ht u v hv)
    · rintro S T ⟨C,hC,h⟩ ⟨B,hB,h'⟩
      refine ⟨C+B,by positivity,?_⟩
      filter_upwards [h,h'] with t ht ht'
      intro u v hv
      have hi := (Lp.memLp (value Ω u)).norm.integrable_sq
      rw [add_mul]
      refine le_trans ?_ (add_le_add (ht u v hv) (ht' u v hv))
      rw [← integral_add_measure hi.restrict hi.restrict]
      exact integral_mono_measure (Measure.restrict_union_le _ _)
        (Eventually.of_forall fun _ => sq_nonneg _) (hi.restrict.add_measure hi.restrict)
    · intro y hy
      obtain ⟨i,c,r,b,U,ho,hs,hu,hr,hb,hd⟩ := shift_depth hΩ hy
      obtain ⟨W,hw,hw'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
      refine ⟨W,mem_nhdsWithin_of_mem_nhds hw,2*(1+(‖c‖/b)^2),by positivity,?_⟩
      filter_upwards [self_mem_nhdsWithin,
        (gt_mem_nhds (mul_pos hr hb)).filter_mono
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with t ht htr
      intro u v hv
      have ht' : 0 < t := ht
      have h₁ : t/b ≤ r := (div_le_iff₀ hb).mpr htr.le
      have h₂ := div_pos ht' hb
      have hin (s) (h : s ∈ Ioc 0 (t/b)) (x) (hx : x ∈ closure U) : x+s • c • axis i ∈ Ω :=
        (sd_positive hΩ.2.2.1 (Collar.exterior_nonempty hΩ)).mp
          ((mul_pos hb h.1).trans_le (hd s ⟨h.1,h.2.trans h₁⟩ x hx))
      have hv' : ∀ᵐ x ∂dx Ω, x ∈ (fun z => z+(t/b) • c • axis i) '' closure U →
          v x = value Ω u x := by
        filter_upwards [hv] with x hx
        rintro ⟨z,hz,rfl⟩
        apply hx
        simpa only [mul_div_cancel₀ _ hb.ne'] using hd _ ⟨h₂,h₁⟩ z hz
      unfold dx
      rw [Measure.restrict_restrict' hΩ.2.2.1.measurableSet]
      refine (integral_mono_measure (Measure.restrict_mono hw' le_rfl)
        (Eventually.of_forall fun _ => sq_nonneg _)
        ((Lp.memLp (value Ω u)).norm.integrable_sq.mono_measure
          (Measure.restrict_mono hs le_rfl))).trans
        ((weak_patch_bound hΩ u ho hs h₂ hin hv').trans ?_)
      rw [show ‖c‖ * ‖u‖ * (t/b) = (‖c‖/b)*(t*‖u‖) by ring]
      have alg (a b c t : ℝ) : (a+c*(t*b))^2 ≤ 2*(1+c^2)*(a^2+t^2*b^2) := by
        linarith only [sq_nonneg (a-c*(t*b)),sq_nonneg (t*b),sq_nonneg (c*a)]
      exact alg ‖v‖ ‖u‖ (‖c‖/b) t
  have he : (dx Ω).restrict (closure Ω) = dx Ω := by
    unfold dx
    rw [Measure.restrict_restrict' hΩ.2.2.1.measurableSet,inter_eq_right.mpr subset_closure]
  simpa only [WeakInterior,he,L2_sq] using main



end Weyl.Plate
