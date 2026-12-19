module
public import TwoTermWeylLawLean.R9Ivrii.ComplexSeriesField
public import TwoTermWeylLawLean.R9Ivrii.PathReduction
public import TwoTermWeylLawLean.R9Ivrii.PrimitiveFactor
public import TwoTermWeylLawLean.R9Ivrii.QuadricIncidence
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Ring

/-! ## Fundamental classification of formal nonlinear mirrors and line sections (§§2.1, 5.1, 9.1)

Proves that every formal `Graph n` is either:
1. **Nonalgebraic** (`G.nonalgebraic`, i.e., `AlgebraicIndependent ℝ G.plot`), OR
2. **Algebraic**, with a unique (up to `ℝˣ`) real polynomial `F : MvPolynomial (Axis n) ℝ` such that:
   - `MvPolynomial.aeval G.plot F = 0`,
   - `ker (aeval G.plot) = Ideal.span {F}` over `ℝ`,
   - `ker (aeval G.plot_C) = Ideal.span {F.map Complex.ofRealHom}` over `ℂ`,
   - `F` is **geometrically irreducible** (`Irreducible (F.map Complex.ofRealHom)`),
   - `MvPolynomial.aeval G.plot (MvPolynomial.pderiv (G.axes none) F) ≠ 0` (generic smoothness),
   - `F.totalDegree = 1 ↔` hyperplane (`IsHyperplaneStep`),
   - `F.totalDegree = 2 →` irreducible real `Quadric n` with `Q.reg` (`gradient F G.center ≠ 0`)
     and `Q.At e (P.p (i+1)) ((P.graph i).normal (P.p (i+1)))`,
   - `F.totalDegree ≥ 3 →` nonquadric algebraic hypersurface of degree `e = F.totalDegree`.

Also defines the generic line-section polynomial `lineSectionPoly` and proves its exact match
with `Quadric.disc` for degree-2 mirrors. -/

@[expose] public section
noncomputable section

open MvPolynomial Polynomial

namespace Ivrii.Formal

private theorem label_coeff_X {σ : Type} [DecidableEq σ] (d : σ →₀ ℕ) (j : σ) :
    (MvPolynomial.X j : MvPolynomial σ ℝ).coeff d =
      if Finsupp.single j 1 = d then (1 : ℝ) else 0 := by
  rw [MvPolynomial.coeff_X]
  split_ifs <;> first | rfl | solve_by_elim [Eq.symm]


/-! ### Part 1: Splitting `MvPolynomial (Axis n) ℝ` along a chosen coordinate axis -/

section SplitAxes

variable {n : ℕ}

/-- View `MvPolynomial (Axis n) K` as univariate polynomials in `e none` over `MvPolynomial (Fin n) K`. -/
def splitAxes (K : Type*) [CommRing K] (e : Axes n) :
    MvPolynomial (Axis n) K ≃ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  (MvPolynomial.renameEquiv K e.symm).trans (MvPolynomial.optionEquivLeft K (Fin n))

theorem splitAxes_X_none (K : Type*) [CommRing K] (e : Axes n) :
    splitAxes K e (MvPolynomial.X (e none)) = Polynomial.X := by
  simp [splitAxes]

theorem splitAxes_X_some (K : Type*) [CommRing K] (e : Axes n) (i : Fin n) :
    splitAxes K e (MvPolynomial.X (e (some i))) = Polynomial.C (MvPolynomial.X i) := by
  simp [splitAxes]

theorem splitAxes_C (K : Type*) [CommRing K] (e : Axes n) (r : K) :
    splitAxes K e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  simp [splitAxes]

/-- Differentiating in `e none` corresponds to univariate `Polynomial.derivative` under `splitAxes`. -/
theorem splitAxes_pderiv_none (K : Type*) [CommRing K] (e : Axes n) (P : MvPolynomial (Axis n) K) :
    splitAxes K e (MvPolynomial.pderiv (e none) P) = Polynomial.derivative (splitAxes K e P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [splitAxes_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    obtain ⟨(_ | i), rfl⟩ := e.surjective j
    · simp only [Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
        map_add, map_mul, splitAxes_X_none, hp, Polynomial.derivative_mul, Polynomial.derivative_X]
      ring
    · have hne : e (some i) ≠ e none := fun h => by cases e.injective h
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne hne, smul_eq_mul, mul_zero,
        zero_add, map_mul, splitAxes_X_some, hp, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, mul_comm]

/-- Horizontal polynomial evaluation `MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPowerSeries (Fin n) ℝ` of `G`. -/
def Graph.horizEval (G : Graph n) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPowerSeries (Fin n) ℝ :=
  MvPolynomial.aeval fun i => MvPowerSeries.X i + MvPowerSeries.C (G.base i)

theorem Graph.horizEval_injective (G : Graph n) : Function.Injective G.horizEval := by
  let shift : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (G.base i)
  let unshift : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (G.base i)
  have hinv : ∀ p : MvPolynomial (Fin n) ℝ, unshift (shift p) = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r => simp [shift, unshift]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [shift, unshift]
  have hfactor : ∀ p : MvPolynomial (Fin n) ℝ,
      G.horizEval p = (shift p : MvPowerSeries (Fin n) ℝ) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r => simp [Graph.horizEval, shift, MvPowerSeries.c_eq_algebraMap]
    | add p q hp hq => rw [map_add, map_add, MvPolynomial.coe_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.coe_mul, hp]; simp [Graph.horizEval, shift]
  intro p q h
  rw [hfactor p, hfactor q] at h
  have hshift : shift p = shift q := by
    ext d
    exact congrArg (MvPowerSeries.coeff d) h
  have := congrArg unshift hshift
  rwa [hinv p, hinv q] at this

theorem Graph.evalPoly_eq_eval₂ (G : Graph n) (P : MvPolynomial (Axis n) ℝ) :
    MvPolynomial.aeval G.plot P =
      Polynomial.eval₂ G.horizEval.toRingHom G.height (splitAxes ℝ G.axes P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp [splitAxes_C, Graph.horizEval, MvPowerSeries.c_eq_algebraMap]
  | add p q hp hq =>
    simp [map_add, hp, hq, Polynomial.eval₂_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    obtain ⟨(_ | i), rfl⟩ := G.axes.surjective j
    · simp [splitAxes_X_none, Graph.plot]
    · simp [splitAxes_X_some, Graph.plot, Graph.horizEval]

end SplitAxes

/-! ### Part 2: Real/imaginary splitting for `MvPolynomial σ ℂ` and `MvPowerSeries σ ℂ` -/

section ComplexParts

variable {σ : Type*}

/-- Complexification of a multivariate polynomial over `ℝ`. -/
abbrev complexifyPoly (σ : Type*) := MvPolynomial.map (σ := σ) Complex.ofRealHom

theorem mvPoly_complex_parts (P : MvPolynomial σ ℂ) :
    ∃ U V : MvPolynomial σ ℝ, P = complexifyPoly σ U + MvPolynomial.C Complex.I * complexifyPoly σ V := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    refine ⟨MvPolynomial.C z.re, MvPolynomial.C z.im, ?_⟩
    rw [complexifyPoly, MvPolynomial.map_C, MvPolynomial.map_C, Complex.ofRealHom_eq_coe,
      Complex.ofRealHom_eq_coe, mul_comm, ← map_mul, ← map_add, Complex.re_add_im]
  | add p q hp hq =>
    obtain ⟨u₁, v₁, h1⟩ := hp
    obtain ⟨u₂, v₂, h2⟩ := hq
    refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
    rw [h1, h2, map_add, map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨u, v, h⟩ := hp
    refine ⟨u * MvPolynomial.X i, v * MvPolynomial.X i, ?_⟩
    rw [h, map_mul, map_mul, complexifyPoly, MvPolynomial.map_X]
    ring

theorem mvPowerSeries_complex_eq_zero_iff {u v : MvPowerSeries σ ℝ} :
    MvPowerSeries.map Complex.ofRealHom u +
      MvPowerSeries.C Complex.I * MvPowerSeries.map Complex.ofRealHom v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    constructor
    · ext d
      have hd := congrArg (fun s => (MvPowerSeries.coeff d s).re) h
      simpa [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map] using hd
    · ext d
      have hd := congrArg (fun s => (MvPowerSeries.coeff d s).im) h
      simpa [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map] using hd
  · rintro ⟨rfl, rfl⟩
    simp

theorem aeval_complexify_plot {n : ℕ} (G : Graph n) (P : MvPolynomial (Axis n) ℝ) :
    MvPolynomial.aeval (fun j => MvPowerSeries.map Complex.ofRealHom (G.plot j))
      (complexifyPoly (Axis n) P) =
      MvPowerSeries.map Complex.ofRealHom (MvPolynomial.aeval G.plot P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [complexifyPoly, MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      ← MvPowerSeries.c_eq_algebraMap, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.map_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp [complexifyPoly, map_mul, hp]

end ComplexParts

/-! ### Part 3: Minimal geometrically irreducible defining polynomial of an algebraic `Graph n` -/

section MinimalPoly

variable {n : ℕ}

/-- Every algebraic formal mirror `G : Graph n` (`¬ G.nonalgebraic`) admits a real polynomial
`F : MvPolynomial (Axis n) ℝ` generating BOTH the real vanishing ideal `ker (aeval G.plot)` AND
the complex vanishing ideal `ker (aeval G.plot_C)`. Consequently `F` is **geometrically irreducible**
(`Irreducible (complexifyPoly (Axis n) F)`), generically smooth in `G.axes none`, and unique up
to `ℝˣ`. -/
theorem graph_minimal_poly_abs_irred {G : Graph n} (halg : ¬ G.nonalgebraic) :
    ∃ F : MvPolynomial (Axis n) ℝ,
      F ≠ 0 ∧
      MvPolynomial.aeval G.plot F = 0 ∧
      (∀ P : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval G.plot P = 0 ↔ F ∣ P) ∧
      Irreducible F ∧
      (∀ Q : MvPolynomial (Axis n) ℂ,
        MvPolynomial.aeval (fun j => MvPowerSeries.map Complex.ofRealHom (G.plot j)) Q = 0 ↔
          complexifyPoly (Axis n) F ∣ Q) ∧
      Irreducible (complexifyPoly (Axis n) F) ∧
      MvPolynomial.aeval G.plot (MvPolynomial.pderiv (G.axes none) F) ≠ 0 ∧
      1 ≤ F.totalDegree := by
  let A := MvPolynomial (Fin n) ℝ
  let K := FractionRing A
  let S := MvPowerSeries (Fin n) ℝ
  let _ : IsDomain S := NoZeroDivisors.to_isDomain _
  let L := FractionRing S
  have hS_inj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have hhoriz_inj : Function.Injective ((algebraMap S L).comp G.horizEval.toRingHom) :=
    hS_inj.comp G.horizEval_injective
  -- Embed `K = FractionRing A` into `L = FractionRing S` via `G.horizEval`
  let embK : K →+* L := IsFractionRing.lift hhoriz_inj
  have hembK_comp : ∀ a : A, embK (algebraMap A K a) = algebraMap S L (G.horizEval a) := fun a =>
    IsFractionRing.lift_algebraMap hhoriz_inj a
  let _ : Algebra K L := RingHom.toAlgebra embK
  -- Express `eval₂` in `L`
  have heval_L : ∀ P : MvPolynomial (Axis n) ℝ,
      algebraMap S L (MvPolynomial.aeval G.plot P) =
        Polynomial.aeval (algebraMap S L G.height) ((splitAxes ℝ G.axes P).map (algebraMap A K)) := by
    intro P
    rw [G.evalPoly_eq_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun a => (hembK_comp a).symm
  -- Since `¬ G.nonalgebraic`, there exists nonzero `P₀` with `aeval G.plot P₀ = 0`, so `G.height` is algebraic over `K`
  have hheight_alg : IsAlgebraic K (algebraMap S L G.height) := by
    have hnotinj : ¬ Function.Injective (MvPolynomial.aeval G.plot : MvPolynomial (Axis n) ℝ →ₐ[ℝ] S) :=
      halg
    have hex : ∃ P₀ : MvPolynomial (Axis n) ℝ, P₀ ≠ 0 ∧ MvPolynomial.aeval G.plot P₀ = 0 := by
      by_contra h
      push Not at h
      apply hnotinj
      intro p₁ p₂ hp
      by_contra hne
      exact h (p₁ - p₂) (sub_ne_zero.mpr hne) (by rw [map_sub, hp, sub_self])
    obtain ⟨P₀, hP₀_ne, hP₀_z⟩ := hex
    refine ⟨(splitAxes ℝ G.axes P₀).map (algebraMap A K), ?_, ?_⟩
    · intro h0
      apply hP₀_ne
      have h1 : splitAxes ℝ G.axes P₀ = 0 :=
        Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K) (by simpa using h0)
      exact (splitAxes ℝ G.axes).injective (h1.trans (map_zero _).symm)
    · rw [← heval_L P₀, hP₀_z, map_zero]
  let μ : Polynomial K := minpoly K (algebraMap S L G.height)
  have hμ_ne : μ ≠ 0 := minpoly.ne_zero hheight_alg.isIntegral
  have hμ_irred : Irreducible μ := minpoly.irreducible hheight_alg.isIntegral
  have hμ_deg : 1 ≤ μ.natDegree := Nat.succ_le_of_lt (minpoly.natDegree_pos hheight_alg.isIntegral)
  obtain ⟨q, b, hq_prim, hb_ne, hq_eq, hq_deg⟩ := NullArc.primitive_factor (S := A) (T := K) μ hμ_ne
  let F : MvPolynomial (Axis n) ℝ := (splitAxes ℝ G.axes).symm q
  have hF_split : splitAxes ℝ G.axes F = q := (splitAxes ℝ G.axes).apply_symm_apply q
  have hF_ne : F ≠ 0 := by
    intro h0
    have hq0 : q = 0 := by rw [← hF_split, h0, map_zero]
    rw [hq0, Polynomial.map_zero] at hq_eq
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hb_ne) hμ_ne hq_eq.symm
  have hF_eval : MvPolynomial.aeval G.plot F = 0 := by
    apply hS_inj
    rw [map_zero, heval_L F, hF_split, hq_eq, map_mul, minpoly.aeval, mul_zero]
  have hF_dvd : ∀ P : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval G.plot P = 0 ↔ F ∣ P := by
    intro P
    constructor
    · intro hP
      have hμ_dvd : μ ∣ (splitAxes ℝ G.axes P).map (algebraMap A K) := by
        apply minpoly.dvd K (algebraMap S L G.height)
        rw [← heval_L P, hP, map_zero]
      have hq_dvd : q ∣ splitAxes ℝ G.axes P :=
        NullArc.primitive_divides hq_prim hq_eq hb_ne hμ_dvd
      obtain ⟨r, hr⟩ := hq_dvd
      refine ⟨(splitAxes ℝ G.axes).symm r, ?_⟩
      apply (splitAxes ℝ G.axes).injective
      rw [map_mul, hF_split, (splitAxes ℝ G.axes).apply_symm_apply, hr]
    · rintro ⟨R, rfl⟩
      rw [map_mul, hF_eval, zero_mul]
  have hF_not_unit : ¬ IsUnit F := by
    intro hu
    have h1 : (1 : S) = 0 := by
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have := congrArg (MvPolynomial.aeval G.plot) hv
      rw [map_mul, map_one, hF_eval, zero_mul] at this
      exact this.symm
    exact one_ne_zero h1
  have hF_prime : Prime F := by
    refine ⟨hF_ne, hF_not_unit, fun P₁ P₂ hdiv => ?_⟩
    have hz : MvPolynomial.aeval G.plot (P₁ * P₂) = 0 := (hF_dvd _).mpr hdiv
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact Or.inl ((hF_dvd P₁).mp h1)
    · exact Or.inr ((hF_dvd P₂).mp h2)
  have hF_irred : Irreducible F := hF_prime.irreducible
  -- Complex vanishing ideal = principal ideal generated by `complexifyPoly (Axis n) F`
  have hFC_dvd : ∀ Q : MvPolynomial (Axis n) ℂ,
      MvPolynomial.aeval (fun j => MvPowerSeries.map Complex.ofRealHom (G.plot j)) Q = 0 ↔
        complexifyPoly (Axis n) F ∣ Q := by
    intro Q
    constructor
    · intro hQ
      obtain ⟨U, V, rfl⟩ := mvPoly_complex_parts Q
      rw [map_add, map_mul, aeval_complexify_plot, aeval_complexify_plot,
        MvPolynomial.aeval_C, ← MvPowerSeries.c_eq_algebraMap] at hQ
      obtain ⟨hU, hV⟩ := mvPowerSeries_complex_eq_zero_iff.mp hQ
      obtain ⟨u, rfl⟩ := (hF_dvd U).mp hU
      obtain ⟨v, rfl⟩ := (hF_dvd V).mp hV
      refine ⟨complexifyPoly (Axis n) u + MvPolynomial.C Complex.I * complexifyPoly (Axis n) v, ?_⟩
      simp only [map_mul]; ring
    · rintro ⟨R, rfl⟩
      rw [map_mul, aeval_complexify_plot, hF_eval, map_zero, zero_mul]
  have hFC_ne : complexifyPoly (Axis n) F ≠ 0 := by
    intro h0
    apply hF_ne
    ext d
    have hd := congrArg (fun p : MvPolynomial (Axis n) ℂ => p.coeff d) h0
    simpa [complexifyPoly, MvPolynomial.coeff_map] using hd
  have hFC_not_unit : ¬ IsUnit (complexifyPoly (Axis n) F) := by
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h1 := congrArg (MvPolynomial.aeval (fun j => MvPowerSeries.map Complex.ofRealHom (G.plot j))) hv
    rw [map_mul, map_one, aeval_complexify_plot, hF_eval, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  let _ : IsDomain (MvPowerSeries (Fin n) ℂ) := NoZeroDivisors.to_isDomain _
  have hFC_prime : Prime (complexifyPoly (Axis n) F) := by
    refine ⟨hFC_ne, hFC_not_unit, fun Q₁ Q₂ hdiv => ?_⟩
    have hz : MvPolynomial.aeval (fun j => MvPowerSeries.map Complex.ofRealHom (G.plot j)) (Q₁ * Q₂) = 0 :=
      (hFC_dvd _).mpr hdiv
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact Or.inl ((hFC_dvd Q₁).mp h1)
    · exact Or.inr ((hFC_dvd Q₂).mp h2)
  have hFC_irred : Irreducible (complexifyPoly (Axis n) F) := hFC_prime.irreducible
  -- Generic smoothness: `pderiv (G.axes none) F` does not vanish on `G.plot`
  have hsmooth : MvPolynomial.aeval G.plot (MvPolynomial.pderiv (G.axes none) F) ≠ 0 := by
    intro hz
    obtain ⟨r, hr⟩ := (hF_dvd _).mp hz
    have hsp := congrArg (splitAxes ℝ G.axes) hr
    rw [splitAxes_pderiv_none, map_mul, hF_split] at hsp
    have hq_pos : 0 < q.natDegree := by omega
    have hd_ne : Polynomial.derivative q ≠ 0 := by
      intro h0
      have hdeg := Polynomial.derivative_eq_zero.mp h0
      omega
    have hr_ne : splitAxes ℝ G.axes r ≠ 0 := fun h0 => hd_ne (by rw [hsp, h0, mul_zero])
    have hq_ne : q ≠ 0 := fun h0 => by rw [h0] at hq_pos; simp at hq_pos
    have hdeg_eq : (Polynomial.derivative q).natDegree = q.natDegree + (splitAxes ℝ G.axes r).natDegree := by
      rw [hsp, Polynomial.natDegree_mul hq_ne hr_ne]
    have hdeg_lt : (Polynomial.derivative q).natDegree < q.natDegree :=
      Polynomial.natDegree_derivative_lt (Nat.pos_iff_ne_zero.mp hq_pos)
    omega
  -- `1 ≤ F.totalDegree` since `pderiv (G.axes none) F ≠ 0`
  have hdeg1 : 1 ≤ F.totalDegree := by
    by_contra hlt
    have hd0 : F.totalDegree = 0 := by omega
    have hFconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    rw [hFconst, MvPolynomial.pderiv_C, map_zero] at hsmooth
    exact hsmooth rfl
  exact ⟨F, hF_ne, hF_eval, hF_dvd, hF_irred, hFC_dvd, hFC_irred, hsmooth, hdeg1⟩

/-! ### Part 4: Degree-1 = Hyperplane & Degree-2 = Irreducible `Quadric n` -/

/-- A polynomial of `totalDegree ≤ 1` is affine linear. -/
theorem mvPoly_degree_le_one_eq (F : MvPolynomial (Axis n) ℝ) (hdeg : F.totalDegree ≤ 1) :
    F = MvPolynomial.C (MvPolynomial.constantCoeff F) +
      ∑ j : Axis n, MvPolynomial.C (F.coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
  ext d
  rw [AddMonoidAlgebra.coeff_add, _root_.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C]
  simp only [MvPolynomial.coeff_C_mul, label_coeff_X]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte, MvPolynomial.constantCoeff_eq]
    have hsum0 : (∑ j : Axis n, F.coeff (Finsupp.single j 1) *
        if Finsupp.single j 1 = (0 : Axis n →₀ ℕ) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    rw [hsum0, add_zero]
  · simp only [hd0, ↓reduceIte, zero_add]
    by_cases hsum_le : d.sum (fun _ e => e) ≤ 1
    · have hsum_eq1 : d.sum (fun _ e => e) = 1 := by
        have hpos : 0 < d.sum (fun _ e => e) := by
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hd0
          simp only [FunLike.coe_zero, Pi.zero_apply] at hj
          have hj_pos : 0 < d j := Nat.pos_of_ne_zero hj
          exact lt_of_lt_of_le hj_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hj))
        omega
      obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.mp hd0
      simp only [FunLike.coe_zero, Pi.zero_apply] at hj₀
      have hd_eq : d = Finsupp.single j₀ 1 := by
        ext k
        by_cases hk : k = j₀
        · subst hk
          have hle1 : d k ≤ 1 := hsum_eq1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hj₀)
          have hge1 : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr hj₀
          simp [show d k = 1 by omega]
        · simp only [Finsupp.single_eq_of_ne hk]
          by_contra hk0
          have hpair : d j₀ + d k ≤ d.sum (fun _ e => e) := by
            have hsub : ({j₀, k} : Finset (Axis n)) ⊆ d.support := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finsupp.mem_support_iff.mpr hj₀
              · rw [Finset.mem_singleton.mp hx']; exact Finsupp.mem_support_iff.mpr hk0
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => d x) hsub (fun _ _ _ => Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hk)] at hle
          omega
      rw [hd_eq, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        have hne : Finsupp.single j 1 ≠ Finsupp.single j₀ 1 := fun h => by
          have := congrArg (fun f : Axis n →₀ ℕ => f j) h
          simp [hj] at this
        simp [hne]
      · simp
    · have hgt : F.totalDegree < d.sum (fun _ e => e) := by omega
      have hzero_L : F.coeff d = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.mpr hne)
        omega
      have hzero_R : (∑ j : Axis n, F.coeff (Finsupp.single j 1) *
          if Finsupp.single j 1 = d then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hne : Finsupp.single j 1 ≠ d := fun h => by
            rw [← h, Finsupp.sum_single_index rfl] at hsum_le
            exact hsum_le le_rfl
          simp [hne]
      rw [hzero_L, hzero_R]

/-- If `F` of `totalDegree = 1` vanishes on `G.plot` with `pderiv (G.axes none) F ≠ 0`, then `G` is a hyperplane! -/
theorem isHyperplane_of_totalDegree_one {G : Graph n} {p : V n}
    (_hp : G.Incident p) {F : MvPolynomial (Axis n) ℝ}
    (hdeg : F.totalDegree = 1) (hF : MvPolynomial.aeval G.plot F = 0)
    (hsmooth : MvPolynomial.aeval G.plot (MvPolynomial.pderiv (G.axes none) F) ≠ 0) :
    ∀ j : Axis n, ∃ r : ℝ, G.normal p j = MvPowerSeries.C r := by
  let a : Axis n → ℝ := fun j => F.coeff (Finsupp.single j 1)
  have hFlin : F = MvPolynomial.C (MvPolynomial.constantCoeff F) +
      ∑ j : Axis n, MvPolynomial.C (a j) * MvPolynomial.X j :=
    mvPoly_degree_le_one_eq F hdeg.le
  have hpderiv_eq : ∀ j : Axis n, MvPolynomial.pderiv j F = MvPolynomial.C (a j) := fun j => by
    conv_lhs => rw [hFlin]
    simp only [map_add, MvPolynomial.pderiv_C, zero_add, map_sum, Derivation.leibniz,
      smul_eq_mul, mul_zero, add_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [MvPolynomial.pderiv_X_of_ne hkj]
    · simp
  have ha0 : a (G.axes none) ≠ 0 := by
    intro h0
    apply hsmooth
    rw [hpderiv_eq, h0, map_zero, map_zero]
  -- Evaluate `hFlin` on `G.plot` and differentiate in `i : Fin n` to show `pderiv i G.height` is constant!
  have hheight_deriv : ∀ i : Fin n, MvPowerSeries.pderiv i G.height =
      MvPowerSeries.C (-(a (G.axes (some i)) / a (G.axes none))) := by
    intro i
    have h0 := congrArg (MvPowerSeries.pderiv i) hF
    rw [hFlin, map_add, map_sum, MvPolynomial.aeval_C, ← MvPowerSeries.c_eq_algebraMap, map_add,
      MvPowerSeries.pderiv_C, zero_add, map_sum, map_zero] at h0
    have hsum : (∑ j : Axis n, MvPowerSeries.pderiv i (MvPolynomial.aeval G.plot (MvPolynomial.C (a j) * MvPolynomial.X j))) =
        MvPowerSeries.C (a (G.axes none)) * MvPowerSeries.pderiv i G.height +
        MvPowerSeries.C (a (G.axes (some i))) := by
      rw [← Equiv.sum_comp G.axes, Fintype.sum_option]
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        ← MvPowerSeries.c_eq_algebraMap, Derivation.leibniz, MvPowerSeries.pderiv_C,
        smul_eq_mul, mul_zero, add_zero, Graph.plot, Equiv.symm_apply_apply]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [MvPowerSeries.pderiv_X_self]
      · intro k _ hki; simp [MvPowerSeries.pderiv_X_of_ne hki]
      · simp
    rw [hsum] at h0
    have hmul : MvPowerSeries.C (a (G.axes none)) * MvPowerSeries.pderiv i G.height =
        -MvPowerSeries.C (a (G.axes (some i))) := eq_neg_of_add_eq_zero_left h0
    have hunit : MvPowerSeries.C (a (G.axes none))⁻¹ * MvPowerSeries.C (a (G.axes none)) = (1 : MvPowerSeries (Fin n) ℝ) := by
      rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
    calc MvPowerSeries.pderiv i G.height
        = (MvPowerSeries.C (a (G.axes none))⁻¹ * MvPowerSeries.C (a (G.axes none))) *
            MvPowerSeries.pderiv i G.height := by rw [hunit, one_mul]
      _ = MvPowerSeries.C (a (G.axes none))⁻¹ *
            (MvPowerSeries.C (a (G.axes none)) * MvPowerSeries.pderiv i G.height) := by ring
      _ = MvPowerSeries.C (a (G.axes none))⁻¹ * (-MvPowerSeries.C (a (G.axes (some i)))) := by rw [hmul]
      _ = MvPowerSeries.C (-(a (G.axes (some i)) / a (G.axes none))) := by
        rw [div_eq_mul_inv, map_neg, map_mul]; ring
  intro j
  obtain ⟨(_ | i), rfl⟩ := G.axes.surjective j
  · exact ⟨1, by simp [Graph.normal]⟩
  · refine ⟨a (G.axes (some i)) / a (G.axes none), ?_⟩
    simp only [Graph.normal, Equiv.symm_apply_apply, hheight_deriv i]
    rw [MvPowerSeries.subst_C, map_neg, neg_neg]

/-- For a nonlinear algebraic mirror (`¬ IsHyperplaneStep`), the minimal polynomial has `totalDegree ≥ 2`. -/
theorem totalDegree_ge_two_of_non_hyperplane {G : Graph n} {p : V n}
    (hp : G.Incident p) (hnon : ¬ ∀ j : Axis n, ∃ r : ℝ, G.normal p j = MvPowerSeries.C r)
    {F : MvPolynomial (Axis n) ℝ} (hF : MvPolynomial.aeval G.plot F = 0)
    (hsmooth : MvPolynomial.aeval G.plot (MvPolynomial.pderiv (G.axes none) F) ≠ 0)
    (hdeg1 : 1 ≤ F.totalDegree) :
    2 ≤ F.totalDegree := by
  by_contra hlt
  have h1 : F.totalDegree = 1 := by omega
  exact hnon (isHyperplane_of_totalDegree_one hp h1 hF hsmooth)

/-- Taylor-shift of a polynomial `F` to center `p₀`: `shiftedPoly F p₀ (y) = F (p₀ + y)`. -/
def shiftedPoly (F : MvPolynomial (Axis n) ℝ) (p₀ : Axis n → ℝ) : MvPolynomial (Axis n) ℝ :=
  MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (p₀ j)) F

theorem shiftedPoly_eval (F : MvPolynomial (Axis n) ℝ) (p₀ : Axis n → ℝ)
    {R' : Type*} [CommRing R'] [Algebra ℝ R'] (y : Axis n → R') :
    MvPolynomial.aeval y (shiftedPoly F p₀) = MvPolynomial.aeval (fun j => y j + algebraMap ℝ R' (p₀ j)) F := by
  simp only [shiftedPoly]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp]; simp

theorem shiftedPoly_totalDegree_le (F : MvPolynomial (Axis n) ℝ) (p₀ : Axis n → ℝ) :
    (shiftedPoly F p₀).totalDegree ≤ F.totalDegree := by
  unfold shiftedPoly
  rw [MvPolynomial.aeval_eq_eval₂Hom]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [← MvPolynomial.C_eq_algebraMap, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hterm : ∀ j ∈ d.support,
      ((MvPolynomial.X j + MvPolynomial.C (p₀ j) : MvPolynomial (Axis n) ℝ) ^ d j).totalDegree ≤ d j := by
    intro j _
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have h1 : (MvPolynomial.X j + MvPolynomial.C (p₀ j) : MvPolynomial (Axis n) ℝ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
    simpa using Nat.mul_le_mul_left (d j) h1
  exact (Finset.sum_le_sum hterm).trans (MvPolynomial.le_totalDegree hd)

/-- An irreducible degree-2 polynomial vanishing on a formal `Graph n` has NONZERO gradient at
`G.center` (otherwise it would be a homogeneous quadric cone containing a smooth formal branch
through its vertex, forcing it to factor along the tangent hyperplane, contradicting irreducibility),
and therefore produces an explicit regular `Quadric n`! -/
theorem quadric_of_totalDegree_two {G : Graph n} {F : MvPolynomial (Axis n) ℝ}
    (hdeg : F.totalDegree = 2) (hirred : Irreducible F) (hF : MvPolynomial.aeval G.plot F = 0)
    (e : Axes n) :
    ∃ Q : Quadric n,
      (∀ (q i : ℕ) (P : Path n), Valid q P → i < q → P.graph i = G →
        Q.At e (P.p (i + 1)) ((P.graph i).normal (P.p (i + 1)))) ∧
      (∀ (x : Axis n → ℝ),
        Q.value (fun k => x (e k) - Q.point k) = MvPolynomial.eval x F) := by
  let H : MvPolynomial (Axis n) ℝ := shiftedPoly F G.center
  have hH_deg : H.totalDegree ≤ 2 := (shiftedPoly_totalDegree_le F G.center).trans hdeg.le
  -- Zero-offset plot `z j := G.plot j - C (G.center j)` has constantCoeff = 0 and `aeval z H = 0`
  let z : Axis n → MvPowerSeries (Fin n) ℝ := fun j => G.plot j - MvPowerSeries.C (G.center j)
  have hz_const : ∀ j, MvPowerSeries.constantCoeff (z j) = 0 := fun j => by
    obtain ⟨(_ | i), rfl⟩ := G.axes.surjective j
    · simp [z, Graph.plot, Graph.center]
    · simp [z, Graph.plot, Graph.center, MvPowerSeries.constantCoeff_X]
  have hH_eval : MvPolynomial.aeval z H = 0 := by
    rw [shiftedPoly_eval]
    have hplot : (fun j => z j + algebraMap ℝ (MvPowerSeries (Fin n) ℝ) (G.center j)) = G.plot := by
      funext j; simp [z, MvPowerSeries.c_eq_algebraMap]
    rw [hplot]
    exact hF
  have hH_const : MvPolynomial.constantCoeff H = 0 := by
    have h0 := congrArg MvPowerSeries.constantCoeff hH_eval
    rw [map_zero] at h0
    have hev0 : MvPowerSeries.constantCoeff (MvPolynomial.aeval z H) = MvPolynomial.constantCoeff H := by
      induction H using MvPolynomial.induction_on with
      | C r => rw [MvPolynomial.aeval_C, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C, MvPolynomial.constantCoeff_C]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p j hp => simp [map_mul, hz_const j]
    exact hev0.symm.trans h0
  -- Extract linear and symmetric quadratic coefficients of `H`
  let g_vec : Axis n → ℝ := fun j => H.coeff (Finsupp.single j 1)
  let c_mat : Axis n → Axis n → ℝ := fun j k =>
    if j = k then H.coeff (Finsupp.single j 2)
    else H.coeff (Finsupp.single j 1 + Finsupp.single k 1) / 2
  have hH_expand : H = (∑ j : Axis n, ∑ k : Axis n, MvPolynomial.C (c_mat j k) * MvPolynomial.X j * MvPolynomial.X k) +
      (∑ j : Axis n, MvPolynomial.C (g_vec j) * MvPolynomial.X j) := by
    ext d
    rw [AddMonoidAlgebra.coeff_add, _root_.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_sum]
    have hquad : ∀ j k : Axis n,
        (MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Axis n) ℝ).coeff d =
          if Finsupp.single j 1 + Finsupp.single k 1 = d then (1 : ℝ) else 0 := fun j k => by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      split_ifs <;> first | rfl | solve_by_elim [Eq.symm]
    simp only [mul_assoc, MvPolynomial.coeff_C_mul, hquad, label_coeff_X]
    -- Case split on `d.sum (fun _ e => e)` (0, 1, 2, or ≥ 3)
    by_cases hd0 : d = 0
    · subst hd0
      rw [show H.coeff 0 = MvPolynomial.constantCoeff H from rfl, hH_const]
      have h1 : ∀ j k : Axis n, Finsupp.single j 1 + Finsupp.single k 1 ≠ (0 : Axis n →₀ ℕ) := fun j k h => by
        have := congrArg (fun f : Axis n →₀ ℕ => f j) h; simp at this
      have h2 : ∀ j : Axis n, Finsupp.single j 1 ≠ (0 : Axis n →₀ ℕ) := fun j => Finsupp.single_ne_zero.mpr one_ne_zero
      simp [h1, h2]
    · by_cases hd1 : d.sum (fun _ e => e) = 1
      · obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.mp hd0
        simp only [FunLike.coe_zero, Pi.zero_apply] at hj₀
        have hd_eq : d = Finsupp.single j₀ 1 := by
          ext k
          by_cases hk : k = j₀
          · subst hk
            have hle1 : d k ≤ 1 := hd1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hj₀)
            simp [show d k = 1 by omega]
          · simp only [Finsupp.single_eq_of_ne hk]
            by_contra hk0
            have hsub : ({j₀, k} : Finset (Axis n)) ⊆ d.support := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finsupp.mem_support_iff.mpr hj₀
              · rw [Finset.mem_singleton.mp hx']; exact Finsupp.mem_support_iff.mpr hk0
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => d x) hsub (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hk)] at hle
            have hd1' : ∑ x ∈ d.support, d x = 1 := hd1
            omega
        have hq0 : ∀ j k : Axis n, Finsupp.single j 1 + Finsupp.single k 1 ≠ d := fun j k h => by
          have hs := congrArg (fun f : Axis n →₀ ℕ => f.sum (fun _ e => e)) h
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, hd1] at hs
          omega
        have hsumq : (∑ j : Axis n, ∑ k : Axis n, c_mat j k *
            if Finsupp.single j 1 + Finsupp.single k 1 = d then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hq0 j k]
        rw [hsumq, zero_add, hd_eq, Finset.sum_eq_single j₀]
        · simp [g_vec]
        · intro j _ hj
          have hne : Finsupp.single j 1 ≠ Finsupp.single j₀ 1 := fun h => by
            have := congrArg (fun f : Axis n →₀ ℕ => f j) h; simp [hj] at this
          simp [hne]
        · simp
      · by_cases hd2 : d.sum (fun _ e => e) = 2
        · have hl0 : ∀ j : Axis n, Finsupp.single j 1 ≠ d := fun j h => by
            have hs := congrArg (fun f : Axis n →₀ ℕ => f.sum (fun _ e => e)) h
            rw [Finsupp.sum_single_index rfl, hd2] at hs; omega
          have hsuml : (∑ j : Axis n, g_vec j * if Finsupp.single j 1 = d then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hl0 j]
          rw [hsuml, add_zero]
          obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.mp hd0
          simp only [FunLike.coe_zero, Pi.zero_apply] at hj₀
          by_cases h2j : d j₀ = 2
          · have hd_eq : d = Finsupp.single j₀ 2 := by
              ext k
              by_cases hk : k = j₀
              · subst hk; simp [h2j]
              · simp only [Finsupp.single_eq_of_ne hk]
                by_contra hk0
                have hsub : ({j₀, k} : Finset (Axis n)) ⊆ d.support := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact Finsupp.mem_support_iff.mpr hj₀
                  · rw [Finset.mem_singleton.mp hx']; exact Finsupp.mem_support_iff.mpr hk0
                have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => d x) hsub (fun _ _ _ => Nat.zero_le _)
                rw [Finset.sum_pair (Ne.symm hk)] at hle
                have hd2' : ∑ x ∈ d.support, d x = 2 := hd2
                omega
            rw [hd_eq, Finset.sum_eq_single j₀]
            · rw [Finset.sum_eq_single j₀]
              · have h11 : Finsupp.single j₀ 1 + Finsupp.single j₀ 1 = Finsupp.single j₀ 2 := by
                  rw [← Finsupp.single_add]
                simp [h11, c_mat]
              · intro k _ hkj
                have hne : Finsupp.single j₀ 1 + Finsupp.single k 1 ≠ Finsupp.single j₀ 2 := fun h => by
                  have := congrArg (fun f : Axis n →₀ ℕ => f k) h; simp [hkj] at this
                simp [hne]
              · simp
            · intro j _ hjj₀
              refine Finset.sum_eq_zero fun k _ => ?_
              have hne : Finsupp.single j 1 + Finsupp.single k 1 ≠ Finsupp.single j₀ 2 := fun h => by
                have := congrArg (fun f : Axis n →₀ ℕ => f j) h; simp [hjj₀] at this
              simp [hne]
            · simp
          · have hj₀_eq1 : d j₀ = 1 := by
              have hle2 : d j₀ ≤ 2 := hd2 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hj₀)
              omega
            have hexk : ∃ k₀, k₀ ≠ j₀ ∧ d k₀ ≠ 0 := by
              by_contra hall; push Not at hall
              have hsum1 : d.sum (fun _ e => e) = d j₀ := by
                rw [Finsupp.sum, Finset.sum_eq_single j₀]
                · intro k hk hkj; exact hall k hkj
                · intro hnot; exact absurd (Finsupp.mem_support_iff.mpr hj₀) hnot
              omega
            obtain ⟨k₀, hk₀_ne, hk₀⟩ := hexk
            have hd_eq : d = Finsupp.single j₀ 1 + Finsupp.single k₀ 1 := by
              ext l
              by_cases hlj : l = j₀
              · subst hlj; simp [hj₀_eq1, Ne.symm hk₀_ne]
              · by_cases hlk : l = k₀
                · subst hlk
                  have hsub : ({j₀, l} : Finset (Axis n)) ⊆ d.support := by
                    intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hx'
                    · exact Finsupp.mem_support_iff.mpr hj₀
                    · rw [Finset.mem_singleton.mp hx']; exact Finsupp.mem_support_iff.mpr hk₀
                  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => d x) hsub (fun _ _ _ => Nat.zero_le _)
                  rw [Finset.sum_pair (Ne.symm hk₀_ne)] at hle
                  have hd2' : ∑ x ∈ d.support, d x = 2 := hd2
                  simp [hlj, show d l = 1 by omega]
                · simp only [_root_.add_apply, Finsupp.single_eq_of_ne hlj,
                    Finsupp.single_eq_of_ne hlk, add_zero]
                  by_contra hl0'
                  have hsub : ({j₀, k₀, l} : Finset (Axis n)) ⊆ d.support := by
                    intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hx'
                    · exact Finsupp.mem_support_iff.mpr hj₀
                    · rcases Finset.mem_insert.mp hx' with rfl | hx''
                      · exact Finsupp.mem_support_iff.mpr hk₀
                      · rw [Finset.mem_singleton.mp hx'']; exact Finsupp.mem_support_iff.mpr hl0'
                  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => d x) hsub (fun _ _ _ => Nat.zero_le _)
                  rw [Finset.sum_insert (by simp [Ne.symm hk₀_ne, Ne.symm hlj]),
                    Finset.sum_pair (Ne.symm hlk)] at hle
                  have hd2' : ∑ x ∈ d.support, d x = 2 := hd2
                  omega
            rw [hd_eq]
            have hsum_pair : (∑ j : Axis n, ∑ k : Axis n, c_mat j k *
                if Finsupp.single j 1 + Finsupp.single k 1 = Finsupp.single j₀ 1 + Finsupp.single k₀ 1
                then (1 : ℝ) else 0) =
                c_mat j₀ k₀ + c_mat k₀ j₀ := by
              have hinner : ∀ j : Axis n,
                  (∑ k : Axis n, c_mat j k *
                    if Finsupp.single j 1 + Finsupp.single k 1 = Finsupp.single j₀ 1 + Finsupp.single k₀ 1
                    then (1 : ℝ) else 0) =
                  if j = j₀ then c_mat j₀ k₀ else if j = k₀ then c_mat k₀ j₀ else 0 := by
                intro j
                by_cases hjj₀ : j = j₀
                · subst hjj₀; simp only [↓reduceIte]
                  rw [Finset.sum_eq_single k₀]
                  · simp
                  · intro k _ hkk₀
                    have hne : Finsupp.single j 1 + Finsupp.single k 1 ≠ Finsupp.single j 1 + Finsupp.single k₀ 1 := by
                      intro h; have := add_left_cancel h
                      have := congrArg (fun f : Axis n →₀ ℕ => f k) this; simp [hkk₀] at this
                    simp [hne]
                  · simp
                · by_cases hjk₀ : j = k₀
                  · subst hjk₀; simp only [hjj₀, ↓reduceIte]
                    rw [Finset.sum_eq_single j₀]
                    · simp [add_comm]
                    · intro k _ hkj₀
                      have hne : Finsupp.single j 1 + Finsupp.single k 1 ≠ Finsupp.single j₀ 1 + Finsupp.single j 1 := by
                        intro h; rw [add_comm (Finsupp.single j 1)] at h
                        have := add_right_cancel h
                        have := congrArg (fun f : Axis n →₀ ℕ => f k) this; simp [hkj₀] at this
                      simp [hne]
                    · simp
                  · simp only [hjj₀, hjk₀, ↓reduceIte]
                    refine Finset.sum_eq_zero fun k _ => ?_
                    have hne : Finsupp.single j 1 + Finsupp.single k 1 ≠ Finsupp.single j₀ 1 + Finsupp.single k₀ 1 := by
                      intro h; have := congrArg (fun f : Axis n →₀ ℕ => f j) h
                      simp [hjj₀, hjk₀] at this
                    simp [hne]
              simp only [hinner]
              rw [Finset.sum_eq_add j₀ k₀ (Ne.symm hk₀_ne)]
              · simp [hk₀_ne]
              · rintro j _ ⟨hj1, hj2⟩; simp [hj1, hj2]
              · intro h; exact absurd (Finset.mem_univ j₀) h
              · intro h; exact absurd (Finset.mem_univ k₀) h
            rw [hsum_pair]
            simp only [c_mat, Ne.symm hk₀_ne, hk₀_ne, ↓reduceIte, add_comm (Finsupp.single k₀ 1)]
            ring
        · -- `d.sum ≥ 3`, so both sides are `0`
          have hgt : H.totalDegree < d.sum (fun _ e => e) := by
            have hpos : 0 < d.sum (fun _ e => e) := by
              obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hd0
              simp only [FunLike.coe_zero, Pi.zero_apply] at hj
              exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
                (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj))
            omega
          have hL0 : H.coeff d = 0 := by
            by_contra hne
            exact absurd (MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.mpr hne)) (not_le.mpr hgt)
          have hq0 : ∀ j k : Axis n, Finsupp.single j 1 + Finsupp.single k 1 ≠ d := fun j k h => by
            have hs := congrArg (fun f : Axis n →₀ ℕ => f.sum (fun _ e => e)) h
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hs; omega
          have hl0 : ∀ j : Axis n, Finsupp.single j 1 ≠ d := fun j h => by
            have hs := congrArg (fun f : Axis n →₀ ℕ => f.sum (fun _ e => e)) h
            rw [Finsupp.sum_single_index rfl] at hs; omega
          simp [hL0, hq0, hl0]
  -- Now prove `g_vec ≠ 0`! If `g_vec = 0`, `H` is purely quadratic and vanishes on `z`, so the linear
  -- tangent form divides `H`, making `H` (hence `F`) reducible — contradiction with `hirred`!
  have hg_ne : g_vec ≠ 0 := by
    intro hg0
    let a_lin : Fin n → ℝ := fun i => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i G.height)
    let L_form : MvPolynomial (Axis n) ℝ :=
      MvPolynomial.X (G.axes none) - ∑ i : Fin n, MvPolynomial.C (a_lin i) * MvPolynomial.X (G.axes (some i))
    -- Express `H` in terms of `L_form` and `X (G.axes (some i))`: substitute `X (G.axes none) = L_form + ∑ a_i X_i`
    let sub_lin : Axis n → MvPolynomial (Fin n) ℝ := fun j =>
      match G.axes.symm j with
      | none => ∑ i : Fin n, MvPolynomial.C (a_lin i) * MvPolynomial.X i
      | some i => MvPolynomial.X i
    -- The degree-2 homogeneous part of `aeval z H = 0` IS `aeval sub_lin H`!
    have hsub_zero : MvPolynomial.aeval sub_lin H = 0 := by
      -- Compare homogeneous degree-2 coefficients of `aeval z H = 0` and `(aeval sub_lin H : MvPowerSeries)`
      have hdeg2 : ∀ d : Fin n →₀ ℕ, d.degree = 2 →
          (MvPolynomial.aeval sub_lin H).coeff d = 0 := by
        intro d hd2
        have hcoe_C : ∀ r : ℝ,
            MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) = MvPowerSeries.C r :=
          fun r => by ext e; simp [MvPowerSeries.coeff_C]
        have hcoe_X : ∀ i : Fin n,
            MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) = MvPowerSeries.X i :=
          fun i => by ext e; simp [MvPowerSeries.coeff_X]
        have hsub_ps : ∀ j : Axis n, (sub_lin j : MvPowerSeries (Fin n) ℝ) =
            match G.axes.symm j with
            | none => ∑ i : Fin n, MvPowerSeries.C (a_lin i) * MvPowerSeries.X i
            | some i => MvPowerSeries.X i := fun j => by
          obtain ⟨(_ | i), rfl⟩ := G.axes.surjective j
          · simp only [sub_lin, Equiv.symm_apply_apply]
            change MvPolynomial.coeToMvPowerSeries.ringHom _ = _
            simp only [map_sum, map_mul, hcoe_C, hcoe_X]
          · simp only [sub_lin, Equiv.symm_apply_apply]
            exact hcoe_X i
        have hz_deg1 : ∀ j : Axis n, AgreeThrough 1 (z j) (sub_lin j : MvPowerSeries (Fin n) ℝ) := by
          intro j
          rw [hsub_ps j]
          obtain ⟨(_ | i), rfl⟩ := G.axes.surjective j
          · apply AgreeThrough.succ
            · simp only [z, Graph.plot, Graph.center, Equiv.symm_apply_apply, map_sub,
                MvPowerSeries.constantCoeff_C, sub_self, map_sum, map_mul,
                MvPowerSeries.constantCoeff_X, mul_zero, Finset.sum_const_zero]
            · intro k
              apply AgreeThrough.center
              simp only [z, Graph.plot, Graph.center, Equiv.symm_apply_apply, map_sub,
                MvPowerSeries.pderiv_C, sub_zero, map_sum, Derivation.leibniz, smul_eq_mul,
                mul_zero, add_zero]
              rw [Finset.sum_eq_single k]
              · simp [a_lin, MvPowerSeries.pderiv_X_self]
              · intro l _ hlk
                rw [MvPowerSeries.pderiv_X_of_ne hlk, mul_zero, map_zero]
              · simp
          · intro e _
            simp [z, Graph.plot, Graph.center]
        -- Since `g_vec = 0`, `H = ∑ j k, C (c_mat j k) * X j * X k`
        have hH_quad : H = ∑ j : Axis n, ∑ k : Axis n, MvPolynomial.C (c_mat j k) * MvPolynomial.X j * MvPolynomial.X k := by
          rw [hH_expand]; simp [hg0]
        have hcoef_eq : MvPowerSeries.coeff d (MvPolynomial.aeval z H) =
            MvPowerSeries.coeff d ((MvPolynomial.aeval sub_lin H : MvPolynomial (Fin n) ℝ) : MvPowerSeries (Fin n) ℝ) := by
          rw [hH_quad]
          have hR_ps : ((MvPolynomial.aeval sub_lin
                (∑ j : Axis n, ∑ k : Axis n, MvPolynomial.C (c_mat j k) * MvPolynomial.X j * MvPolynomial.X k) :
                MvPolynomial (Fin n) ℝ) : MvPowerSeries (Fin n) ℝ) =
              ∑ j : Axis n, ∑ k : Axis n,
                MvPowerSeries.C (c_mat j k) * (sub_lin j : MvPowerSeries (Fin n) ℝ) * (sub_lin k : MvPowerSeries (Fin n) ℝ) := by
            change MvPolynomial.coeToMvPowerSeries.ringHom _ = _
            simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
              ← MvPolynomial.C_eq_algebraMap, hcoe_C]
            rfl
          rw [hR_ps]
          simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            ← MvPowerSeries.c_eq_algebraMap]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul]
          congr 1
          classical
          rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hsum := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 = 0
          · have hsub0 : MvPowerSeries.constantCoeff (sub_lin j : MvPowerSeries (Fin n) ℝ) = 0 := by
              rw [hsub_ps j]
              obtain ⟨(_ | i), rfl⟩ := G.axes.surjective j
              · simp [MvPowerSeries.constantCoeff_X]
              · simp [MvPowerSeries.constantCoeff_X]
            rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff, hz_const j, hsub0, zero_mul, zero_mul]
          · by_cases hp2 : p.2 = 0
            · have hsub0 : MvPowerSeries.constantCoeff (sub_lin k : MvPowerSeries (Fin n) ℝ) = 0 := by
                rw [hsub_ps k]
                obtain ⟨(_ | i), rfl⟩ := G.axes.surjective k
                · simp [MvPowerSeries.constantCoeff_X]
                · simp [MvPowerSeries.constantCoeff_X]
              rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, hz_const k, hsub0, mul_zero, mul_zero]
            · have hpos1 : 0 < p.1.degree := Nat.pos_iff_ne_zero.mpr fun hz =>
                hp1 ((Finsupp.degree_eq_zero_iff p.1).mp hz)
              have hpos2 : 0 < p.2.degree := Nat.pos_iff_ne_zero.mpr fun hz =>
                hp2 ((Finsupp.degree_eq_zero_iff p.2).mp hz)
              have hdeg_sum : p.1.degree + p.2.degree = 2 := by rw [← map_add, hsum, hd2]
              rw [hz_deg1 j p.1 (by omega), hz_deg1 k p.2 (by omega)]
        rw [hH_eval, map_zero] at hcoef_eq
        exact hcoef_eq.symm
      -- `aeval sub_lin H` is homogeneous of degree 2 (since `H` is purely quadratic and `sub_lin` is linear)
      ext d
      rw [AddMonoidAlgebra.coeff_zero]
      by_cases hd2 : d.degree = 2
      · exact hdeg2 d hd2
      · have hH_quad : H = ∑ j : Axis n, ∑ k : Axis n, MvPolynomial.C (c_mat j k) * MvPolynomial.X j * MvPolynomial.X k := by
          rw [hH_expand]; simp [hg0]
        rw [hH_quad, map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          mul_assoc, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul]
        have hhom_sub : ∀ l : Axis n, (sub_lin l).IsHomogeneous 1 := fun l => by
          obtain ⟨(_ | i), rfl⟩ := G.axes.surjective l
          · simp only [sub_lin, Equiv.symm_apply_apply]
            exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
              simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ (a_lin i)).mul (MvPolynomial.isHomogeneous_X ℝ i)
          · simp only [sub_lin, Equiv.symm_apply_apply]
            exact MvPolynomial.isHomogeneous_X ℝ i
        have hhom2 : (sub_lin j * sub_lin k).IsHomogeneous 2 := (hhom_sub j).mul (hhom_sub k)
        have h0 : (sub_lin j * sub_lin k).coeff d = 0 := by
          by_contra hne
          have hw : d.degree = (Finsupp.weight 1) d := by
            simp only [Finsupp.degree, Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]; rfl
          exact hd2 (hw.trans (hhom2 hne))
        rw [h0, mul_zero]
    -- Since `aeval sub_lin H = 0`, `L_form ∣ H` in `MvPolynomial (Axis n) ℝ`!
    have hL_dvd_H : L_form ∣ H := by
      -- Under `splitAxes ℝ G.axes`, `L_form` maps to the monic linear polynomial `X - C (∑ a_i X_i)`!
      let r_lin : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.C (a_lin i) * MvPolynomial.X i
      have hL_split : splitAxes ℝ G.axes L_form = Polynomial.X - Polynomial.C r_lin := by
        dsimp only [L_form, r_lin]
        rw [map_sub, splitAxes_X_none, map_sum, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, splitAxes_C, splitAxes_X_some, Polynomial.C_mul]
      have hroot : Polynomial.IsRoot (splitAxes ℝ G.axes H) r_lin := by
        have hev : ∀ P : MvPolynomial (Axis n) ℝ,
            MvPolynomial.aeval sub_lin P = Polynomial.eval r_lin (splitAxes ℝ G.axes P) := by
          intro P
          induction P using MvPolynomial.induction_on with
          | C r => simp [splitAxes_C]
          | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
          | mul_X p j hp =>
            rw [map_mul, map_mul, Polynomial.eval_mul, hp]
            congr 1
            obtain ⟨(_ | i), rfl⟩ := G.axes.surjective j
            · simp [splitAxes_X_none, sub_lin, r_lin]
            · simp [splitAxes_X_some, sub_lin]
        exact (hev H).symm.trans hsub_zero
      obtain ⟨Q_q, hQq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      refine ⟨(splitAxes ℝ G.axes).symm Q_q, ?_⟩
      apply (splitAxes ℝ G.axes).injective
      rw [map_mul, hL_split, (splitAxes ℝ G.axes).apply_symm_apply, hQq]
    -- Translate back to `F`! `H` is irreducible since `shiftedPoly · G.center` is an automorphism!
    have hH_irred : Irreducible H := by
      let eShift : MvPolynomial (Axis n) ℝ ≃ₐ[ℝ] MvPolynomial (Axis n) ℝ :=
        AlgEquiv.ofAlgHom
          (MvPolynomial.aeval fun j => MvPolynomial.X j + MvPolynomial.C (G.center j))
          (MvPolynomial.aeval fun j => MvPolynomial.X j - MvPolynomial.C (G.center j))
          (by ext j; simp)
          (by ext j; simp)
      exact (MulEquiv.irreducible_iff eShift.toRingEquiv.toMulEquiv).mpr hirred
    have isUnit_deg0 : ∀ p : MvPolynomial (Axis n) ℝ, IsUnit p → p.totalDegree = 0 := fun p hu => by
      obtain ⟨q, hq⟩ := hu.exists_right_inv
      have hp0 : p ≠ 0 := fun h => by rw [h, zero_mul] at hq; exact zero_ne_one hq
      have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact zero_ne_one hq
      have hd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0, MvPolynomial.totalDegree_one] at hd
      omega
    obtain ⟨Q_fac, hQfac⟩ := hL_dvd_H
    rcases hH_irred.isUnit_or_isUnit hQfac with huL | huQ
    · have hdL : L_form.totalDegree = 0 := isUnit_deg0 L_form huL
      have hc1 : L_form.coeff (Finsupp.single (G.axes none) 1) = 1 := by
        simp only [L_form, AddMonoidAlgebra.coeff_sub, _root_.sub_apply, label_coeff_X, ↓reduceIte,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
        have h0 : (∑ i : Fin n, a_lin i *
            if Finsupp.single (G.axes (some i)) 1 = Finsupp.single (G.axes none) 1 then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hne : Finsupp.single (G.axes (some i)) 1 ≠ Finsupp.single (G.axes none) 1 := fun h => by
              have := congrArg (fun f : Axis n →₀ ℕ => f (G.axes none)) h
              simp at this
            simp [hne]
        rw [h0, sub_zero]
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero))
      rw [hdL, Finsupp.sum_single_index rfl] at hle
      omega
    · have hQ_eqC : Q_fac = MvPolynomial.C (MvPolynomial.constantCoeff Q_fac) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (isUnit_deg0 Q_fac huQ)
      have hH_deg1 : H.totalDegree ≤ 1 := by
        rw [hQfac, hQ_eqC]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, add_zero]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
        apply MvPolynomial.totalDegree_finsetSum_le
        intro i _
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp
      have hF_deg1 : F.totalDegree ≤ 1 := by
        have hshift_back : ∀ P : MvPolynomial (Axis n) ℝ, shiftedPoly (shiftedPoly P G.center) (-G.center) = P := by
          intro P
          unfold shiftedPoly
          induction P using MvPolynomial.induction_on with
          | C r => simp
          | add p q hp hq => rw [map_add, map_add, hp, hq]
          | mul_X p j hp => rw [map_mul, map_mul, hp]; simp
        have hF_back : F = shiftedPoly H (-G.center) := (hshift_back F).symm
        rw [hF_back]
        exact (shiftedPoly_totalDegree_le H (-G.center)).trans hH_deg1
      omega
  -- Now construct the explicit regular `Quadric n`!
  let Q : Quadric n :=
    { point := G.center ∘ e
      grad := g_vec ∘ e
      reg := fun h0 => hg_ne (funext fun j => by
        obtain ⟨k, rfl⟩ := e.surjective j
        exact congrFun h0 k)
      coeff := fun i j => c_mat (e i) (e j) }
  have hQ_eval : ∀ {R' : Type} [CommRing R'] [Algebra ℝ R'] (x : Axis n → R'),
      Q.value (fun k => x (e k) - algebraMap ℝ R' (Q.point k)) = MvPolynomial.aeval x F := by
    intro R' _ _ x
    have hy : MvPolynomial.aeval x F = MvPolynomial.aeval (fun j => x j - algebraMap ℝ R' (G.center j)) H := by
      rw [shiftedPoly_eval]
      have hfun : x = fun j => x j - algebraMap ℝ R' (G.center j) + algebraMap ℝ R' (G.center j) :=
        funext fun j => by ring
      conv_lhs => rw [hfun]
    rw [hy, hH_expand, map_add, map_sum, map_sum]
    simp only [Quadric.value, Quadric.form, Quadric.lin, Q, Function.comp_apply]
    congr 1
    · rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [MvPolynomial.aeval_X]
    · rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [MvPolynomial.aeval_X]
  refine ⟨Q, ?_, fun x => ?_⟩
  · intro q i P hv hi hGeq
    have hval : Q.value (Q.rel e (P.p (i + 1))) = 0 := by
      have heq := hQ_eval (R' := R n) (P.p (i + 1))
      have hrel : (fun k => P.p (i + 1) (e k) - algebraMap ℝ (R n) (Q.point k)) = Q.rel e (P.p (i + 1)) := rfl
      rw [hrel] at heq
      rw [heq]
      have hpinc := hv.incidence i hi
      rw [hGeq] at hpinc
      let f_sub : MvPowerSeries (Fin n) ℝ →ₐ[ℝ] R n := MvPowerSeries.substAlgHom (Graph.admissible hpinc)
      have hplot : P.p (i + 1) = f_sub ∘ G.plot := hpinc.plot.symm
      have hmap : ∀ P₀ : MvPolynomial (Axis n) ℝ,
          MvPolynomial.aeval (f_sub ∘ G.plot) P₀ = f_sub (MvPolynomial.aeval G.plot P₀) := fun P₀ => by
        induction P₀ using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp]; simp
      rw [hplot, hmap F, hF, map_zero]
    have hgrad_ne : Q.gradient (Q.rel e (P.p (i + 1))) ≠ 0 := by
      intro h0
      apply Q.reg
      funext k
      have hk := congrArg MvPowerSeries.constantCoeff (congrFun h0 k)
      have hrel0 : ∀ l : Coord n, MvPowerSeries.constantCoeff (Q.rel e (P.p (i + 1)) l) = 0 := fun l => by
        have hpinc := hv.incidence i hi
        rw [hGeq] at hpinc
        simp only [Quadric.rel, Q, Function.comp_apply, map_sub, Graph.center_eq_constantCoeff hpinc,
          ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C, sub_self]
      simp only [Quadric.gradient, Pi.zero_apply, map_zero, map_add, map_sum, map_mul, hrel0,
        mul_zero, Finset.sum_const_zero, zero_add, ← MvPowerSeries.c_eq_algebraMap,
        MvPowerSeries.constantCoeff_C] at hk
      exact hk
    exact quadric_incidence hv hi hval hgrad_ne
  · exact (hQ_eval (R' := ℝ) x).trans (by rw [MvPolynomial.aeval_eq_eval₂Hom]; rfl)

/-! ### Part 5: Generic line-section polynomial & discriminant matching `Quadric.disc` -/

/-- Restrict a multivariate polynomial `F : MvPolynomial (Axis n) ℝ` to the line parametrized by
`t ↦ base + t • slope` in chart `(e, c)`, yielding a univariate polynomial over `L`. -/
def lineSectionPoly {L : Type*} [CommRing L] [Algebra ℝ L]
    (e : Axes n) (c : Vars n → L) (F : MvPolynomial (Axis n) ℝ) : Polynomial L :=
  MvPolynomial.aeval (fun j =>
    match e.symm j with
    | none => Polynomial.X
    | some i => Polynomial.C (c (.inr i)) + Polynomial.C (c (.inl i)) * Polynomial.X) F

/-- For a `Quadric n` whose affine equation is `F`, shifting `lineSectionPoly` by `Q.point none`
recovers the EXACT quadratic `Q.lead * t^2 + Q.middle * t + Q.const` of `Quadric.lean`! -/
theorem lineSectionPoly_quadric {L : Type} [CommRing L] [Algebra ℝ L]
    (e : Axes n) (c : Vars n → L) (Q : Quadric n) (F : MvPolynomial (Axis n) ℝ)
    (hQ : ∀ (R' : Type) [CommRing R'] [Algebra ℝ R'] (x : Axis n → R'),
      Q.value (fun k => x (e k) - algebraMap ℝ R' (Q.point k)) = MvPolynomial.aeval x F) :
    (lineSectionPoly e c F).comp (Polynomial.X + Polynomial.C (algebraMap ℝ L (Q.point none))) =
      Polynomial.C (MvPolynomial.aeval c Q.lead) * Polynomial.X ^ 2 +
      Polynomial.C (MvPolynomial.aeval c Q.middle) * Polynomial.X +
      Polynomial.C (MvPolynomial.aeval c Q.const) := by
  let linePt : Axis n → Polynomial L := fun j =>
    match e.symm j with
    | none => Polynomial.X + Polynomial.C (algebraMap ℝ L (Q.point none))
    | some i => Polynomial.C (c (.inr i)) + Polynomial.C (c (.inl i)) *
        (Polynomial.X + Polynomial.C (algebraMap ℝ L (Q.point none)))
  have hcomp : (lineSectionPoly e c F).comp (Polynomial.X + Polynomial.C (algebraMap ℝ L (Q.point none))) =
      MvPolynomial.aeval linePt F := by
    clear hQ
    unfold lineSectionPoly
    induction F using MvPolynomial.induction_on with
    | C r => simp [IsScalarTower.algebraMap_apply ℝ L L[X], Polynomial.algebraMap_eq]
    | add p q hp hq => rw [map_add, Polynomial.add_comp, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, Polynomial.mul_comp, hp]
      congr 1
      obtain ⟨(_ | i), rfl⟩ := e.surjective j
      · simp [linePt]
      · simp [linePt]
  rw [hcomp, ← hQ (Polynomial L) linePt]
  have halg_C : ∀ r : ℝ, algebraMap ℝ L[X] r = Polynomial.C (algebraMap ℝ L r) := fun r => by
    rw [IsScalarTower.algebraMap_apply ℝ L L[X], Polynomial.algebraMap_eq]
  have hrel : ∀ k : Coord n,
      linePt (e k) - algebraMap ℝ (Polynomial L) (Q.point k) =
        Polynomial.C (MvPolynomial.aeval c (Q.base k)) +
        Polynomial.X * Polynomial.C (MvPolynomial.aeval c (slopeVec n k)) := by
    intro k
    rw [halg_C]
    cases k with
    | none =>
      simp only [linePt, Equiv.symm_apply_apply, Quadric.base, slopeVec, map_zero, map_one,
        zero_add, mul_one]
      ring
    | some i =>
      simp only [linePt, Equiv.symm_apply_apply, Quadric.base, slopeVec, map_sub, map_add,
        map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      ring
  simp only [Quadric.value, Quadric.form, Quadric.lin, hrel]
  simp only [Quadric.lead, Quadric.middle, Quadric.const, Quadric.bilin, Quadric.linear,
    halg_C, map_add, map_sum, map_mul, MvPolynomial.aeval_C]
  -- Expand both sides term-by-term as sums over `(i, j)` and `i`
  have hB : (∑ i : Coord n, ∑ j : Coord n,
      Polynomial.C (algebraMap ℝ L (Q.coeff i j)) *
        (Polynomial.C (MvPolynomial.aeval c (Q.base i)) + Polynomial.X * Polynomial.C (MvPolynomial.aeval c (slopeVec n i))) *
        (Polynomial.C (MvPolynomial.aeval c (Q.base j)) + Polynomial.X * Polynomial.C (MvPolynomial.aeval c (slopeVec n j)))) =
      (∑ i : Coord n, ∑ j : Coord n, Polynomial.C (algebraMap ℝ L (Q.coeff i j)) *
        Polynomial.C (MvPolynomial.aeval c (slopeVec n i)) * Polynomial.C (MvPolynomial.aeval c (slopeVec n j))) * Polynomial.X ^ 2 +
      (∑ i : Coord n, ∑ j : Coord n, Polynomial.C (algebraMap ℝ L (Q.coeff i j)) *
        Polynomial.C (MvPolynomial.aeval c (Q.base i)) * Polynomial.C (MvPolynomial.aeval c (slopeVec n j))) * Polynomial.X +
      (∑ i : Coord n, ∑ j : Coord n, Polynomial.C (algebraMap ℝ L (Q.coeff i j)) *
        Polynomial.C (MvPolynomial.aeval c (slopeVec n i)) * Polynomial.C (MvPolynomial.aeval c (Q.base j))) * Polynomial.X +
      (∑ i : Coord n, ∑ j : Coord n, Polynomial.C (algebraMap ℝ L (Q.coeff i j)) *
        Polynomial.C (MvPolynomial.aeval c (Q.base i)) * Polynomial.C (MvPolynomial.aeval c (Q.base j))) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hL : (∑ i : Coord n, Polynomial.C (algebraMap ℝ L (Q.grad i)) *
      (Polynomial.C (MvPolynomial.aeval c (Q.base i)) + Polynomial.X * Polynomial.C (MvPolynomial.aeval c (slopeVec n i)))) =
      (∑ i : Coord n, Polynomial.C (algebraMap ℝ L (Q.grad i)) * Polynomial.C (MvPolynomial.aeval c (slopeVec n i))) * Polynomial.X +
      (∑ i : Coord n, Polynomial.C (algebraMap ℝ L (Q.grad i)) * Polynomial.C (MvPolynomial.aeval c (Q.base i))) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hB, hL]
  ring

end MinimalPoly

end Ivrii.Formal
