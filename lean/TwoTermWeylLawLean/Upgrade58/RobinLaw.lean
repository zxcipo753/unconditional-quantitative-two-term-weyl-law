module

public import TwoTermWeylLawLean.Upgrade58.RobinCompare

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal ComplexInnerProductSpace ComplexConjugate

namespace Weyl.Upgrade58.NonlocalRobinTraceNorm
open Boundary Dirichlet

variable {d : ℕ} {Ω D : Set (V d)} {T U : Operator Ω} {S R : Spectrum d}

open Asymptotics

/-- On the full Robin boundary, the two constant endpoints suffice for
all bounded symmetric operators between them, with both conventions. -/
theorem full_law (hΩ : Domain Ω) (he : LocalE Ω) (ht : T.IsSymmetric)
    (hS : Realization Ω ∅ T S) (c : Cut) (m : ℕ) (hm : 1 ≤ m) :
    Law Ω (count S.μ c m) (a d) (b d) := by
  have endpoint (r : ℝ) : ∃ P, BasisFor Ω ∅ (fun _ => r) P ∧
      Law Ω (count P.μ c 1) (a d) (b d) := by
    obtain ⟨⟨P,hp⟩,h⟩ := smooth_scalar_of_local he .neumann (σ := fun _ => r) contDiff_const
    exact ⟨P,hp,by simpa only [Wall.sign,one_mul] using h P hp c 1 le_rfl⟩
  obtain ⟨P,hp,hp'⟩ := endpoint ‖T‖
  obtain ⟨M,hM,hM'⟩ := endpoint (-‖T‖)
  exact spectral_power hS.2.2.2 hm (law_sandwich hp' hM'
    (Eventually.of_forall (count_bounds hΩ ht hS MeasurableSet.empty hp hM c)))

/-- The signed surface term uses the actual areas of both pieces. -/
def mixedRemainder (Ω D : Set (V d)) (S : Spectrum d) (c : Cut) (t : ℝ) : ℝ :=
  count S.μ c 1 t - a d * vol Ω * t^d -
    b d * t^(d-1) * ((area Ω).real (frontier Ω \ D) - (area Ω).real D)

theorem mixed_constant (he : LocalE Ω) (hd : Partition Ω D) (r : ℝ) (c : Cut) :
    ∃ P, BasisFor Ω D (fun _ => r) P ∧
      mixedRemainder Ω D P c =o[atTop] (fun t : ℝ => t^(d-1)) := by
  obtain ⟨⟨P,hp⟩,h⟩ := he D hd (fun _ => r) contDiff_const
  have hw := (h P hp c).2 (fun _ => 1) contDiff_const
  have hc : (fun t => (mixedRemainder Ω D P c t : ℂ))
      =o[atTop] (fun t : ℝ => t^(d-1)) := by
    refine IsLittleO.congr' hw (Eventually.of_forall fun t => ?_) (EventuallyEq.refl ..)
    simp only [one_mul,integral_complex_ofReal,trace_count hp,volume_one,
      setIntegral_const,Complex.real_smul,mul_one,mixedRemainder]
    push_cast
    ring
  exact ⟨P,hp,isLittleO_iff.mpr fun ε hε => by
    simpa only [Complex.norm_real] using isLittleO_iff.mp hc hε⟩

/-- Two-term counting law for every bounded self-adjoint nonlocal Robin
operator on a mixed partition, conditional only on the native local law. -/
theorem mixed_count (hΩ : Domain Ω) (he : LocalE Ω) (hd : Partition Ω D)
    (ht : T.IsSymmetric) :
    (∃ S, Realization Ω D T S) ∧ ∀ S, Realization Ω D T S → ∀ c,
      mixedRemainder Ω D S c =o[atTop] (fun t : ℝ => t^(d-1)) := by
  refine ⟨realization hΩ D ht,fun S hS c => ?_⟩
  obtain ⟨P,hp,hp'⟩ := mixed_constant he hd ‖T‖ c
  obtain ⟨M,hM,hM'⟩ := mixed_constant he hd (-‖T‖) c
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [isLittleO_iff.mp hp' hε,isLittleO_iff.mp hM' hε] with t hlo hhi
  obtain ⟨hl,hu⟩ := count_bounds hΩ ht hS hd.2.1.measurableSet hp hM c t
  simp only [Real.norm_eq_abs,mixedRemainder,abs_le] at hlo hhi ⊢
  constructor <;> linarith

end Weyl.Upgrade58.NonlocalRobinTraceNorm
