module
public import TwoTermWeylLawLean.R8ProbeRank
public import TwoTermWeylLawLean.R8GradientProbe

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm Windows Module

variable {d n : ℕ} {Ω : Set (V d)} {S : Spectrum d} {f g k : Func d}

variable {α δ p η : ℝ}

theorem plate_space (hΩ : Domain Ω) (hS : BasisFor Ω (frontier Ω) 0 S)
    (ha : -1 / ((d:ℝ)-1) < α) (hb : α < 1)
    (hd : 0 < δ) (hp : 1 < p) (he : 0 < η) :
    ∀ᶠ t : ℝ in atTop, ∀ {n : ℕ} (u : Fin n → Func d), (∀ i, ContDiff ℝ ∞ (u i)) →
      (∀ z, z ≠ 0 → 0 < mass Ω (synth u z) ∧
        plateEnergy Ω α (synth u z) ≤ t^4 * mass Ω (synth u z)) →
      (n:ℝ) ≤ count S.μ .closed 1 (p*t) + d*count S.μ .closed 1 (δ*t) + η*t^d := by
  obtain ⟨A,hA,hg⟩ := gradient_trap hΩ hS ha hb hd
  obtain ⟨ε,hε,hm⟩ := interior_miss (A:=A) hΩ hS ha hb hp
  obtain ⟨B,hB,hr⟩ := wall_rank hΩ hA hε
  obtain ⟨k,w,hk,hn,hi,hw,hs,hw',h⟩ := wall_split hΩ (div_pos he hB)
  filter_upwards [hg,hm k w hw hs hw' h,hr k hk hn,eventually_gt_atTop 0] with t hgt hmt hrt ht
  intro n u hu he'
  obtain ⟨g,hg',hg''⟩ := hgt
  obtain ⟨X,hX,hx⟩ := probe_rank hΩ hS hu hw hg' (δ*t) (p*t)
  refine hX.trans (add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_right
    (show B*mass Ω k ≤ η by linarith [(lt_div_iff₀ hB).mp hi]) (by positivity))))
  refine hrt ((synth u).comp X.subtype) (fun _ => synth_smooth hu _) ?_
  intro z hz
  have hf := synth_smooth hu z.val
  obtain ⟨hl,he₁⟩ := he' _ (show z.val ≠ 0 from fun h => hz (Subtype.ext h))
  obtain ⟨hm₁,hm₂⟩ := hx _ z.property
  have hv := hg'' _ hf he₁ hm₂
  exact ⟨hl,hv,hmt _ hf hl hv he₁ hm₁⟩

end Weyl.Packets
