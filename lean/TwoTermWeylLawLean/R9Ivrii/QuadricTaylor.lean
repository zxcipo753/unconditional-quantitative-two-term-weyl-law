module
public import TwoTermWeylLawLean.R9Ivrii.QuadricIncidence
public import TwoTermWeylLawLean.R9Ivrii.PhysicalCycle

/-! ## Lifting real quadratic boundary patches to formal incidences -/

@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff
namespace Ivrii

variable {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {v : Vars n → Z} {f g : Z → ℝ} {a b : R n}

def Expands (v : Vars n → Z) (x : Z) (f : Z → ℝ) (a : R n) :=
  ContDiffAt ℝ ∞ f x ∧ taylorAt v x f = a

theorem Expands.const (r : ℝ) :
    Expands v x (fun _ => r) (algebraMap ℝ (R n) r) :=
  ⟨contDiffAt_const,by rw [taylorAt_const,c_eq_algebraMap]⟩

theorem Expands.add (hf : Expands v x f a) (hg : Expands v x g b) :
    Expands v x (fun y => f y + g y) (a+b) :=
  ⟨hf.1.add hg.1,by rw [taylorAt_add v hf.1 hg.1,hf.2,hg.2]⟩

theorem Expands.sub (hf : Expands v x f a) (hg : Expands v x g b) :
    Expands v x (fun y => f y - g y) (a-b) :=
  ⟨hf.1.sub hg.1,by rw [taylorAt_sub v hf.1 hg.1,hf.2,hg.2]⟩

theorem Expands.mul (hf : Expands v x f a) (hg : Expands v x g b) :
    Expands v x (fun y => f y * g y) (a*b) :=
  ⟨hf.1.mul hg.1,by rw [taylorAt_mul v hf.1 hg.1,hf.2,hg.2]⟩

theorem Expands.sum {ι : Type} [Fintype ι] {F : ι → Z → ℝ} {A : ι → R n}
    (h : ∀ i, Expands v x (F i) (A i)) :
    Expands v x (fun y => ∑ i, F i y) (∑ i, A i) :=
  ⟨ContDiffAt.sum (fun i _ => (h i).1), (taylorAt_sum v _ (fun i _ => (h i).1)).trans
    (Finset.sum_congr rfl fun i _ => (h i).2)⟩

def quadOffset (Q : Quadric n) (e : Axes n) (p : E (n+1)) (j : Coord n) :=
  p (e j) - Q.point j

def QuadricPatch (Ω : Set (E (n+1))) (Q : Quadric n) (e : Axes n) (p : E (n+1)) : Prop :=
  Q.gradient (quadOffset Q e p) ≠ 0 ∧
  ∀ᶠ y in 𝓝 p, y ∈ frontier Ω → Q.value (quadOffset Q e y) = 0

variable {P : Z → E (n+1)} {Q : Quadric n} {e : Axes n} {Ω : Set (E (n+1))}

theorem expand_offset (Q : Quadric n) (e : Axes n) (v : Vars n → Z)
    (hp : ContDiffAt ℝ ∞ P x) (i : Coord n) :
    Expands v x (fun y => quadOffset Q e (P y) i) (Q.rel e (vectorTaylor v x P) i) :=
  (show Expands v x (fun y => P y (e i)) (vectorTaylor v x P (e i)) from
    ⟨coord_smooth hp _,rfl⟩).sub (Expands.const _)

theorem expand_quadric (Q : Quadric n) (e : Axes n) (v : Vars n → Z)
    (hp : ContDiffAt ℝ ∞ P x) :
    Expands v x (fun y => Q.value (quadOffset Q e (P y)))
      (Q.value (Q.rel e (vectorTaylor v x P))) := by
  have he := expand_offset Q e v hp
  exact (Expands.sum fun i => Expands.sum fun j =>
    ((Expands.const (Q.coeff i j)).mul (he i)).mul (he j)).add
      (Expands.sum fun i => (Expands.const (Q.grad i)).mul (he i))

theorem QuadricPatch.lift (hg : QuadricPatch Ω Q e (P x)) (v : Vars n → Z)
    (hp : ContDiffAt ℝ ∞ P x) (hb : ∀ᶠ y in 𝓝 x, P y ∈ frontier Ω) :
    Q.value (Q.rel e (vectorTaylor v x P)) = 0 ∧
    Q.gradient (Q.rel e (vectorTaylor v x P)) ≠ 0 := by
  constructor
  · have hz : (fun y => Q.value (quadOffset Q e (P y))) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hp.continuousAt.eventually hg.2,hb] with y hy hy'
      exact hy hy'
    rw [← (expand_quadric Q e v hp).2,taylorAt_congr v hz,taylorAt_zero]
  · intro he
    apply hg.1
    funext i
    have hh := congrArg constantCoeff (congrFun he i)
    have hx (r : ℝ) : algebraMap ℝ ℝ r = r := rfl
    simpa only [Quadric.gradient,Quadric.rel,← c_eq_algebraMap,map_add,map_sum,map_mul,map_sub,
      constantCoeff_C,vectorTaylor,taylorAt_center,Pi.zero_apply,map_zero,quadOffset,
      hx] using hh

end Ivrii
