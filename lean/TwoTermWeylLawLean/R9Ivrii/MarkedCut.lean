module
public import TwoTermWeylLawLean.R9Ivrii.ImageReflection
public import TwoTermWeylLawLean.R9Ivrii.AlgebraicStep

/-! ## Line data and the marked extension degree at each cut of an optical word -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal.NullArc

variable {n q : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}

structure Start (P : Path n) (e : Axes n) (c : Vars n → R n) : Prop where
  first : constantCoeff (P.u 0 (e none)) ≠ 0
  chart : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
    P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)
  jac : (Matrix.of fun i j => constantCoeff (pderiv j (c i))).det ≠ 0

variable (L : Type) [Field L] [Algebra (R n) L] [Algebra ℝ L]

def cut (c : Vars n → R n) (P : Path n) (q : ℕ) : Subfield L :=
  (pathField ℝ (algebraMap (R n) L) c q P).toSubfield

def heightDegree (c : Vars n → R n) (P : Path n) (q : ℕ) (k : Axis n) : ℕ :=
  (minpoly (cut L c P q) (algebraMap (R n) L (P.p (q+1) k))).natDegree

def Admissible (c : Vars n → R n) (P : Path n) (q : ℕ) (k : Axis n) : Prop :=
  ∃ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval (P.p (q+1)) F = 0 ∧
    gradient F (P.p (q+1)) ≠ 0 ∧ Fits F (heightDegree L c P q k)

theorem cut_zero (c : Vars n → R n) (P : Path n) :
    cut L c P 0 = (lineField ℝ (algebraMap (R n) L) c).toSubfield := by
  rw [cut,path_zero]

variable [IsFractionRing (R n) L] [IsScalarTower ℝ (R n) L]

omit [IsFractionRing (R n) L] in
theorem cut_marks (c : Vars n → R n) (P : Path n) (q : ℕ) :
    ContainsMarks (algebraMap (R n) L) (cut L c P q) q P :=
  path_contains fun r => ⟨r,phase_constants n L r⟩

theorem Start.at_cut (h0 : Start P e c) (h : Valid q P) :
    let ι := algebraMap (R n) L
    let x := scale ι (P.u 0) e
    x ≠ 0 ∧ Scaled ι (cut L c P q) x (P.u q) := by
  intro ι x
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  refine ⟨left_ne_zero_of_mul
    ((scale_components inj h0.first (fun i => (h0.chart i).1)).1.trans_ne one_ne_zero),?_⟩
  apply propagate_normals inj h (cut_marks L c P q).supports.normals _ le_rfl
  intro i
  exact line_le_path (scale_rational_direction (K := ℝ) inj h0.first (fun j => (h0.chart j).1) i)

end Ivrii.Formal.NullArc
