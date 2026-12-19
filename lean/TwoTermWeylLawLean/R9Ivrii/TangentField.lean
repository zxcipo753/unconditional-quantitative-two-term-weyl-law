module
public import TwoTermWeylLawLean.R9Ivrii.MarkedField
public import TwoTermWeylLawLean.R9Ivrii.ShortFormal
import Mathlib.Tactic.Ring

/-! ## Tangent hyperplanes suffice for the square-root test

At a hit only the normal N and the offset N · P enter its contribution
to the action. In particular, no bound on the number of hyperplane
reflections is needed. -/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal
variable {n q : ℕ} {P : Path n} {g : Motion n}
variable {L : Type} [Field L] {ι : R n →+* L} {F : Subfield L} {x : L}

structure Supports (ι : R n →+* L) (F : Subfield L) (P : Path n) (q : ℕ) : Prop where
  constants : ∀ r : ℝ, ι (C r) ∈ F
  normals : ∀ i < q, ∀ j, ι ((P.graph i).normal (P.p (i+1)) j) ∈ F
  offsets : ∀ i < q, ι ((P.graph i).normal (P.p (i+1)) ⬝ᵥ P.p (i+1)) ∈ F

theorem ContainsMarks.supports (m : ContainsMarks ι F q P) : Supports ι F P q where
  constants := m.constants
  normals _ hi := m.normal hi
  offsets i hi := by
    simp only [dotProduct, map_sum, map_mul]
    exact F.sum_mem fun j _ => F.mul_mem (m.normal hi j) (m.position i hi j)

theorem scaled_hit (inj : Function.Injective ι) (h : Valid q P) (m : Supports ι F P q)
    (start : Scaled ι F x (P.u 0)) {i : ℕ} (hi : i < q) :
    x * ι ((P.u i - P.u (i+1)) ⬝ᵥ P.p (i+1)) ∈ F := by
  let N := (P.graph i).normal (P.p (i+1))
  have hn : ∀ j, ι (N j) ∈ F := m.normals i hi
  have hn2 : ι (N ⬝ᵥ N) ∈ F := by
    simp only [dotProduct, map_sum, map_mul]
    exact F.sum_mem fun j _ => F.mul_mem (hn j) (hn j)
  have hn0 : ι (N ⬝ᵥ N) ≠ 0 :=
    fun hz => normal_sq_ne h hi (inj (hz.trans (map_zero ι).symm))
  have hr := congrArg (fun v => ι (v ⬝ᵥ P.p (i+1))) (h.reflection i hi)
  change ι (((N ⬝ᵥ N) • (P.u i - P.u (i+1))) ⬝ᵥ P.p (i+1)) =
    ι (((2 * (P.u i ⬝ᵥ N)) • N) ⬝ᵥ P.p (i+1)) at hr
  simp only [smul_dotProduct, smul_eq_mul, map_mul, map_ofNat] at hr
  have he : x * ι ((P.u i - P.u (i+1)) ⬝ᵥ P.p (i+1)) =
      2 * (x * ι (P.u i ⬝ᵥ N)) * ι (N ⬝ᵥ P.p (i+1)) / ι (N ⬝ᵥ N) := by
    apply (eq_div_iff hn0).mpr
    rw [mul_assoc, mul_comm _ (ι (N ⬝ᵥ N)), hr]
    ring
  have htwo : (2 : L) ∈ F := by
    rw [← one_add_one_eq_two]
    exact F.add_mem F.one_mem F.one_mem
  rw [he]
  exact F.div_mem (F.mul_mem (F.mul_mem htwo
    (scaled_dot (propagate_normals inj h m.normals start hi.le) hn)) (m.offsets i hi)) hn2

theorem support_recovery (inj : Function.Injective ι) (h : Valid q P)
    (m : Supports ι F P q) (start : Scaled ι F x (P.u 0))
    (hi : IdentityOnLines q P g) (hne : action q P g ≠ 0) : x ∈ F := by
  have hs : x * ι (action q P g) ∈ F := by
    rw [action, hi.1, map_sub, mul_sub, map_sum, Finset.mul_sum]
    exact F.sub_mem (F.sum_mem fun _ hi' => scaled_hit inj h m start (Finset.mem_range.mp hi'))
      (scaled_dot start (fun j => m.constants (g.t j)))
  have ha : ι (action q P g) ∈ F := by
    rw [action_constant h hi]
    exact m.constants _
  have hz : ι (action q P g) ≠ 0 := fun h0 => hne (inj (h0.trans (map_zero ι).symm))
  simpa only [mul_div_cancel_right₀ _ hz] using F.div_mem hs ha

/-- The tangent planes along this formal word are fixed affine planes. -/
def FixedNormals (P : Path n) (q : ℕ) : Prop :=
  ∀ i < q, ∀ j, ∃ r : ℝ, (P.graph i).normal (P.p (i+1)) j = C r

theorem fixed_offset (h : Valid q P) (hf : FixedNormals P q) {i : ℕ} (hi : i < q) :
    ∃ r : ℝ, (P.graph i).normal (P.p (i+1)) ⬝ᵥ P.p (i+1) = C r := by
  let N := (P.graph i).normal (P.p (i+1))
  refine ⟨constantCoeff (N ⬝ᵥ P.p (i+1)), ?_⟩
  apply pderiv.ext
  · intro j
    have hz (k : Axis n) : pderiv j (N k) = 0 := by
      obtain ⟨r, hr⟩ := hf i hi k
      rw [show N k = C r from hr, pderiv_C]
    change pderiv j (N ⬝ᵥ P.p (i+1)) = _
    rw [pderiv_C]
    simpa only [dotProduct, map_sum, Derivation.leibniz, hz, mul_zero, add_zero,
      smul_eq_mul, diff] using! (show N ⬝ᵥ diff j (P.p (i+1)) = 0 from
        Graph.normal_diff (h.incidence i hi) j)
  · simp [N]

theorem FixedNormals.supports (hf : FixedNormals P q) (h : Valid q P)
    (hc : ∀ r : ℝ, ι (C r) ∈ F) : Supports ι F P q where
  constants := hc
  normals i hi j := by obtain ⟨r,hr⟩ := hf i hi j; rw [hr]; exact hc r
  offsets i hi := by obtain ⟨r,hr⟩ := fixed_offset h hf hi; rw [hr]; exact hc r

theorem formal_planes (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (hf : FixedNormals P q) : action q P g = 0 := by
  let L := FractionRing (R n)
  let φ : R n →ₐ[ℝ] L := IsScalarTower.toAlgHom ℝ (R n) L
  have hinj : Function.Injective φ := IsFractionRing.injective (R n) L
  obtain ⟨e, c, hb, he, hc⟩ := h.full.independent
  let F := lineField ℝ φ.toRingHom c
  have hs : Supports φ.toRingHom F.toSubfield P q := by
    apply hf.supports h
    intro r
    change φ (C r) ∈ F
    rw [c_eq_algebraMap, φ.commutes]
    exact F.algebraMap_mem _
  have hr := scale_rational_direction (K := ℝ) (ι := φ.toRingHom) hinj hb (fun i => (he i).1)
  by_contra hne
  have hm := support_recovery hinj h hs hr hi hne
  exact line_nonsquare hn (hc.map' (f := φ) hinj) hm
    (scale_square (ι := φ.toRingHom) hinj hb (fun i => (he i).1) (h.unit 0 (Nat.zero_le _)))

end Ivrii.Formal
