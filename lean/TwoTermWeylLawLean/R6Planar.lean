module
public import TwoTermWeylLawLean.R6Modes
public import TwoTermWeylLawLean.R6Combine
public import TwoTermWeylLawLean.R6Family

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Asymptotics
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Packets
open Boundary Dirichlet Upgrade58.NonlocalRobinTraceNorm

variable {d : ℕ} {Ω D : Set (V d)} {σ : V d → ℝ} {S : Spectrum d} {φ : Func d}

open Windows
variable {U : Set (V 2)} {f g : Func 2}


variable {l : ℝ}

theorem planar_rank (hU : Domain U) (w : Wall) (hl : 0 < (2:ℕ)*l+2) (t : ℝ) {n m : ℕ}
    (hn : n ∈ dimensions (clamped U 2) (energy U 1) (energy U 2) .closed ((t/Real.sqrt (l+2))^2))
    (hm : m ∈ dimensions (clamped U 2) (energy U 1) (energy U 2) .closed (t^2)) :
    (n:ℝ) + m ≤ elasticCount U w l t := by
  obtain ⟨v,hv,hv'⟩ := family hn
  obtain ⟨u,hu,hu'⟩ := family hm
  obtain ⟨F,hF⟩ := combine hv hu
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_csSup ((Strain.elastic hU w hl).1 .closed _)
  refine ⟨F,fun z hz => ?_⟩
  let a := fun i => z (Fin.castAdd m i)
  let b := fun i => z (Fin.natAdd n i)
  let p := ∑ i, a i • v i
  let q := ∑ i, b i • u i
  obtain ⟨ha,ha',he⟩ := hv' a
  obtain ⟨hb,hb',he'⟩ := hu' b
  have hi : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hh
    apply hz
    funext i
    refine Fin.addCases (motive:=fun k => z k = 0) (fun j => ?_) (fun j => ?_) i
    · exact congrFun hh.1 j
    exact congrFun hh.2 j
  have hvv : velocityMass U (fieldOf (helm p q)) = energy U 1 p + energy U 1 q :=
    decouple hU (Clamped.first ha (by decide)) (Clamped.first hb (by decide))
  dsimp only
  rw [hF]
  refine ⟨field_mixed hU (helm_clamp ha hb) w,?_,?_⟩
  · rw [hvv]
    have hn' (k : Func 2) : 0 ≤ energy U 1 k :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hi with hi|hi
    · exact add_pos_of_pos_of_nonneg (ha' hi) (hn' _)
    exact add_pos_of_nonneg_of_pos (hn' _) (hb' hi)
  rw [helm_energy hU ha hb,hvv,mul_add]
  have hp := longitudinal_speed hU hl
  refine add_le_add ((mul_le_mul_of_nonneg_left he hp.le).trans_eq ?_) he'
  rw [div_pow,Real.sq_sqrt hp.le,← mul_assoc,mul_div_cancel₀ _ hp.ne']

end Weyl.Packets
