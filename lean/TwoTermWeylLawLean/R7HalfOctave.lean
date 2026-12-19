module
public import TwoTermWeylLawLean.R5Gate

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ ψ : Func d}

open Windows

/-- The selected horizon can be used uniformly from half the octave
base onwards, by sacrificing a factor of two in the observation time. -/
theorem half_octave (ho : Octaves) (hΩ : Domain Ω) (w : Wall) {β : ℚ}
    (hb : 0 < (β:ℝ)) (hb' : (β:ℝ) < 1/2) :
    ∃ S, ∃ _h : BasisFor Ω (w.D Ω) 0 S,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ u : ℝ, s ≤ 2*u →
        normalized d (err Ω w S .closed) u ≤ C * (1/(horizon Ω β s:ℝ)) := by
  obtain ⟨γ,hg,hg'⟩ := exists_rat_btwn hb'
  obtain ⟨S,hS,hr⟩ := (sparse_iff_closed.mp (mesh_iff.mp (octaves_iff.mp ho)))
    d Ω hΩ w γ (hb.trans hg) hg'
  obtain ⟨A,hA,ha⟩ := extend_observation hΩ (fun _ _ _ => measurable_W hΩ.2.2.1 _ _) hr
  obtain ⟨B,_,_,hB,_,hbnd⟩ := hr
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ha.and hbnd)
  refine ⟨S,hS,5*A+3*B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*M),eventually_ge_atTop 1,horizon_range hb hg] with
    s hs hs' hnear
  intro u hu
  obtain ⟨ha',hb'⟩ := hM u (by linarith)
  let k := horizon Ω β s
  have hk : 0 < k := horizon_pos _ _ _
  have hk' : 0 < (k:ℝ) := by positivity
  change _ ≤ _ * (1/(k:ℝ))
  by_cases hl : k < 4
  · refine hb'.1.trans ?_
    rw [mul_one_div,le_div_iff₀ hk']
    have hx : (k:ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
    nlinarith
  obtain ⟨hrange,hsmall⟩ := hnear u hu
  have hmem : k ∈ times Ω β s := Nat.sSup_mem ⟨1,Or.inl rfl⟩ (times_bdd _ _ _)
  rcases hmem with he|⟨hm,hc⟩
  · change k = 1 at he
    omega
  let L := k/2
  have hL : 2 ≤ L := by unfold L; omega
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlo : (k:ℝ) ≤ 3*L := by exact_mod_cast (show k ≤ 3*L by unfold L; omega)
  have hhi : 2*(L:ℝ) ≤ k := by exact_mod_cast (show 2*L ≤ k by unfold L; omega)
  have ht : L ∈ admissibleTimes u := ⟨hL,by linarith [hm.2]⟩
  have hx : BddBelow (dynamicCost Ω γ u '' admissibleTimes u) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,_,rfl⟩
    exact add_nonneg (by positivity) (integral_nonneg fun _ => W_nonneg)
  have hy : dynamicCost Ω γ u L ≤ 5/(k:ℝ) := by
    have hi := integral_mono_of_nonneg (Eventually.of_forall fun _ => W_nonneg)
      (W_integrable hΩ (measurable_W hΩ.2.2.1 k (s^(-(β:ℝ)))))
      (Eventually.of_forall fun _ => W_mono (show L ≤ k by unfold L; omega) hsmall)
    have hh : 1/(L:ℝ) ≤ 3/(k:ℝ) := (div_le_div_iff₀ hL' hk').mpr (by linarith)
    unfold dynamicCost at hc ⊢
    rw [show 5/(k:ℝ) = 3/k+2/k by ring]
    exact add_le_add hh (hi.trans ((le_add_of_nonneg_left (by positivity)).trans hc))
  refine ha'.trans ((mul_le_mul_of_nonneg_left
    ((csInf_le hx (mem_image_of_mem _ ht)).trans hy) hA.le).trans ?_)
  rw [show A*(5/(k:ℝ)) = 5*A*(1/(k:ℝ)) by ring]
  gcongr
  linarith

end Weyl.Packets
