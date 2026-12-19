module
public import TwoTermWeylLawLean.R9Ivrii.FullRay
public import TwoTermWeylLawLean.R9Ivrii.GraphTaylor

/-! ## Taylor expansion along one finite regular itinerary

Every term here comes from the actual first collision, including the
length. We require neither periodicity nor a family of closed trajectories
to construct a valid path. -/

@[expose] public section
noncomputable section
open Filter Set MvPowerSeries Ivrii.Formal
open scoped Topology ContDiff RealInnerProductSpace
namespace Ivrii

variable {d n q : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z}

def orbitChart (Ω : Set (E d)) (p : Z → State d) (i : ℕ) := (B Ω)^[i] ∘ p

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem orbitChart_succ (Ω : Set (E d)) (p : Z → State d) (i : ℕ) :
    orbitChart Ω p (i+1) = B Ω ∘ orbitChart Ω p i := by
  funext y
  exact Function.iterate_succ_apply' (B Ω) i (p y)

theorem orbitChart_smooth {Ω : Set (E d)} {p : Z → State d}
    (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ p x) (hs : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω)
    (hr : Regular Ω q (p x)) (i : ℕ) (hi : i ≤ q) :
    ContDiffAt ℝ ∞ (orbitChart Ω p i) x ∧
      ∀ᶠ y in 𝓝 x, orbitChart Ω p i y ∈ sectionSpace Ω := by
  have hr' : Regular Ω i (p x) := ⟨hr.1,fun j hj => hr.2 j (hj.trans_le hi)⟩
  obtain ⟨b,hb,he⟩ := hr'.extension h
  have hh := hp.continuousAt.eventually he
  constructor
  · apply (hb.comp x hp).congr_of_eventuallyEq
    filter_upwards [hs,hh] with y hy hy'
    exact (hy' hy).2.symm
  · filter_upwards [hs,hh] with y hy hy'
    exact (hy' hy).1.section h

variable {Ω : Set (E (n+1))} {p : Z → State (n+1)}

def orbitPos (Ω : Set (E (n+1))) (p : Z → State (n+1)) (v : Vars n → Z) (x : Z) (i : ℕ) : V n :=
  vectorTaylor v x (pos ∘ orbitChart Ω p i)

def orbitDir (Ω : Set (E (n+1))) (p : Z → State (n+1)) (v : Vars n → Z) (x : Z) (i : ℕ) : V n :=
  vectorTaylor v x (vel ∘ orbitChart Ω p i)

def orbitTime (Ω : Set (E (n+1))) (p : Z → State (n+1)) (v : Vars n → Z) (x : Z) (i : ℕ) : R n :=
  taylorAt v x (flight Ω ∘ orbitChart Ω p i)

theorem orbit_unit (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ p x)
    (hs : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω) (hr : Regular Ω q (p x))
    (v : Vars n → Z) (i : ℕ) (hi : i ≤ q) :
    orbitDir Ω p v x i ⬝ᵥ orbitDir Ω p v x i = 1 := by
  obtain ⟨hd,hm⟩ := orbitChart_smooth h hp hs hr i hi
  exact vectorTaylor_unit v (vel_smooth.contDiffAt.comp x hd) (hm.mono fun _ hy => hy.2.1)

theorem orbit_line (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ p x)
    (hs : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω) (hr : Regular Ω q (p x))
    (v : Vars n → Z) (i : ℕ) (hi : i < q) :
    orbitPos Ω p v x (i+1) = orbitPos Ω p v x i + orbitTime Ω p v x i • orbitDir Ω p v x i := by
  obtain ⟨hd,hm⟩ := orbitChart_smooth h hp hs hr i hi.le
  have ht : Transverse Ω (orbitChart Ω p i x) := hr.2 i hi
  have hf := (parametrized_step h hd hm ht).2.1
  have hu := vel_smooth.contDiffAt.comp x hd
  have hP := pos_smooth.contDiffAt.comp x hd
  have he : (pos ∘ orbitChart Ω p (i+1)) = fun y =>
      (pos ∘ orbitChart Ω p i) y + (flight Ω ∘ orbitChart Ω p i) y • (vel ∘ orbitChart Ω p i) y := by
    rw [orbitChart_succ]
    rfl
  have hd' : ContDiffAt ℝ ∞ (fun y =>
      (flight Ω ∘ orbitChart Ω p i) y • (vel ∘ orbitChart Ω p i) y) x := hf.smul hu
  rw [orbitPos,he,vectorTaylor_add v hP hd',vectorTaylor_smul v hf hu]
  rfl

theorem orbit_contact (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ p x)
    (hs : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω) (hr : Regular Ω q (p x))
    (v : Vars n → Z) (i : ℕ) (hi : i < q) :
    ∃ g : Graph n, g.Incident (orbitPos Ω p v x (i+1)) ∧
      constantCoeff (orbitDir Ω p v x i ⬝ᵥ g.normal (orbitPos Ω p v x (i+1))) ≠ 0 ∧
      let N := g.normal (orbitPos Ω p v x (i+1))
      (N ⬝ᵥ N) • (orbitDir Ω p v x i - orbitDir Ω p v x (i+1)) =
        (2 * (orbitDir Ω p v x i ⬝ᵥ N)) • N := by
  obtain ⟨hd,_⟩ := orbitChart_smooth h hp hs hr i hi.le
  obtain ⟨hd',hm'⟩ := orbitChart_smooth h hp hs hr (i+1) hi
  apply formal_contact h v (pos_smooth.contDiffAt.comp x hd')
    (vel_smooth.contDiffAt.comp x hd) (vel_smooth.contDiffAt.comp x hd')
    (hm'.mono fun _ hy => hy.1)
  · rw [orbitChart_succ]
    exact (hr.2 i hi).2.ne
  · rw [orbitChart_succ]
    exact Eventually.of_forall fun _ => rfl

theorem orbit_valid (h : Domain ∞ Ω) (hp : ContDiffAt ℝ ∞ p x)
    (hs : ∀ᶠ y in 𝓝 x, p y ∈ sectionSpace Ω) (hr : Regular Ω q (p x))
    (v : Vars n → Z) (hf : Full (vectorTaylor v x (pos ∘ p)) (vectorTaylor v x (vel ∘ p)))
    (hq : 0 < q) :
    ∃ A : Ivrii.Formal.Path n, Valid q A ∧ A.p = orbitPos Ω p v x ∧ A.u = orbitDir Ω p v x ∧
      ∀ i < q, 0 < constantCoeff (A.travel i) := by
  classical
  let k := fun i => if i < q then i else 0
  have hk (i : ℕ) : k i < q := by unfold k; split <;> assumption
  choose g hg using fun i => orbit_contact h hp hs hr v (k i) (hk i)
  refine ⟨⟨orbitPos Ω p v x,orbitDir Ω p v x,orbitTime Ω p v x,g⟩,?_,rfl,rfl,?_⟩
  · refine ⟨hf,orbit_unit h hp hs hr v,orbit_line h hp hs hr v,?_,?_,?_⟩
    · intro i hi
      simpa only [k,ite_eq_left hi] using (hg i).1
    · intro i hi
      simpa only [k,ite_eq_left hi] using (hg i).2.1
    · intro i hi
      simpa only [k,ite_eq_left hi] using (hg i).2.2
  · intro i hi
    change 0 < constantCoeff (orbitTime Ω p v x i)
    rw [orbitTime,taylorAt_center]
    exact (hr.2 i hi).1.positive

end Ivrii
