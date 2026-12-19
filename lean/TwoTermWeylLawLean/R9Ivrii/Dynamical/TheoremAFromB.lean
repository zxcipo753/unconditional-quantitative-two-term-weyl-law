module

public import TwoTermWeylLawLean.R9Ivrii.FormalData
public import TwoTermWeylLawLean.R9Ivrii.PhysicalCycle
public import TwoTermWeylLawLean.R9Ivrii.Sharp
public import TwoTermWeylLawLean.R9Ivrii.StrataCover
public import TwoTermWeylLawLean.R9Ivrii.Suspended
public import TwoTermWeylLawLean.R9Ivrii.FromJets

/-!
# Dynamical Bridge: From Theorem B (Formal Path Theorem) to Theorem A

Unified export module for the complete dynamical bridge (§1.1–1.2, §18.3–18.4):
1. `sharp`: Sharpness of Hausdorff dimensions on the unit ball (`2*d - 3` and `2*d - 2`).
2. `exceptional_null`: Nullity of grazing and finite-time collision-accumulation states.
3. `theoremB_implies_finiteOrder`: `TheoremB` implies `FiniteOrder` for all bounded `C^∞` domains (`d ≥ 2`).
4. `finiteOrder_implies_measureAndDimension`: `FiniteOrder` implies `IvriiNull`, smooth hypersurface
   covers (`Covered`), and Hausdorff dimension bounds (`2*d - 3` and `2*d - 2`).
5. `theoremA_of_theoremB`: `Ivrii.TheoremB → Ivrii.TheoremA`.
-/

public section
noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal

namespace Ivrii.Dynamical

/-- 1. Sharpness of Hausdorff dimensions on the unit ball `Metric.ball 0 1` in `E d` (`d ≥ 2`). -/
theorem sharp {d : ℕ} (hd : 2 ≤ d) : Ivrii.Sharp d :=
  Ivrii.Ball.sharp hd

/-- 2. Grazing and finite-time collision-accumulation trajectories have zero flow measure. -/
theorem exceptional_null {d : ℕ} {Ω : Set (Ivrii.E d)} (hd : 2 ≤ d) (h : Ivrii.Domain ∞ Ω) :
    Ivrii.flowMeasure Ω (Ivrii.exceptional Ω) = 0 :=
  Ivrii.exceptional_null hd h

/-- 3. `TheoremB` implies finite-order nondegeneracy at every regular periodic state (`d ≥ 2`). -/
theorem theoremB_implies_finiteOrder (hB : Ivrii.TheoremB) :
    ∀ d : ℕ, 2 ≤ d → ∀ Ω : Set (Ivrii.E d), Ivrii.Domain ∞ Ω → Ivrii.FiniteOrder Ω := by
  rintro (_ | n) hd
  · omega
  intro Ω h q hq z hz
  exact Ivrii.detected_of_theoremB hB (by omega) h hq hz

/-- 4. Finite-order nondegeneracy implies Liouville nullity, smooth hypersurface covers,
and sharp Hausdorff dimension upper bounds on both the section and the phase flow. -/
theorem finiteOrder_implies_measureAndDimension {d : ℕ} {Ω : Set (Ivrii.E d)}
    (hd : 2 ≤ d) (h : Ivrii.Domain ∞ Ω) (hf : Ivrii.FiniteOrder Ω) :
    Ivrii.IvriiNull Ω ∧
    Ivrii.Covered (2 * d - 3) (Ivrii.sectionSpace Ω) (Ivrii.periodic Ω) ∧
    Ivrii.Covered (2 * d - 2) (Ivrii.phase Ω) (Ivrii.periodicFlow Ω) ∧
    dimH (Ivrii.periodic Ω) ≤ ((2 * d - 3 : ℕ) : ℝ≥0∞) ∧
    dimH (Ivrii.periodicFlow Ω) ≤ ((2 * d - 2 : ℕ) : ℝ≥0∞) := by
  have hdim := hf.dimensions hd
  exact ⟨hf.nullity hd, hf.section_cover h, hf.flow_cover hd h, hdim.1, hdim.2⟩

/-- 5. Main dynamical bridge export: `Ivrii.TheoremB → Ivrii.TheoremA`. -/
theorem theoremA_of_theoremB (hB : Ivrii.TheoremB) : Ivrii.TheoremA :=
  Ivrii.theoremA_of_theoremB hB

/-- Direct corollary: `Ivrii.TheoremB → Ivrii.IvriiIn d` for all `d ≥ 2`. -/
theorem ivrii_of_theoremB (hB : Ivrii.TheoremB) {d : ℕ} (hd : 2 ≤ d) : Ivrii.IvriiIn d :=
  Ivrii.ivrii_of_theoremB hB hd

end Ivrii.Dynamical
