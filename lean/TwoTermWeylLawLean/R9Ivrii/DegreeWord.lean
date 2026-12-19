module
public import TwoTermWeylLawLean.R9Ivrii.CutPath
public import TwoTermWeylLawLean.R9Ivrii.NonalgebraicEnds

/-! ## Zero action under the marked degree criterion, with an arbitrary last mirror

The criterion allows a circular leading form if the actual minimal
polynomial of the height over the preceding marks has degree greater
than half the total degree. A terminal string of nonalgebraic or planar
contacts can also be deleted before applying the criterion. -/

public section
noncomputable section
namespace Ivrii.Formal

open NullArc
variable {n q r : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {c : Vars n → R n}
    (L : Type) [Field L] [CharZero L] [Algebra (R n) L] [IsFractionRing (R n) L]
    [Algebra ℝ L] [IsScalarTower ℝ (R n) L]

omit [CharZero L] in
theorem orientation_at_cut (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0) (h0 : Start P e c) :
    let ι := algebraMap (R n) L
    scale ι (P.u 0) e ∈ cut L c P q := by
  intro ι
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hm := (cut_marks L c P q).supports
  exact support_recovery inj h
    (hm.close_chart hn h hi inj h0.first h0.chart (K := ℝ) line_le_path)
    (fun j => line_le_path (scale_rational_direction (K := ℝ) inj h0.first
      (fun i => (h0.chart i).1) j)) hi hne

theorem formal_degree_tail (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (h0 : Start P e c) (hr : r ≤ q)
    (hc : ∀ i < r, Admissible L c P i (e none))
    (hf : ∀ i, r ≤ i → i < q → PlaneOrNonalgebraic (P.graph i) (P.p (i+1))) :
    action (q+1) P g = 0 := by
  by_contra hne
  have hv := h.prefix (Nat.le_succ q)
  exact h0.exclude hn (hv.prefix hr) hc
    (strip_nonalgebraic_orientation L hv h0.first h0.chart h0.jac hr hf
      (orientation_at_cut L hn h hi hne h0))

theorem formal_degree_prefix (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (h0 : Start P e c)
    (hc : ∀ i < q, Admissible L c P i (e none)) : action (q+1) P g = 0 :=
  formal_degree_tail L hn h hi h0 le_rfl hc (fun _ _ _ => by omega)

theorem position_relation {p : V n} (h : ¬ AlgebraicIndependent ℝ p) :
    ∃ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval p F = 0 ∧ gradient F p ≠ 0 := by
  let ρ := IsScalarTower.toAlgHom ℝ (R n) (FractionRing (R n))
  have inj : Function.Injective ρ := IsFractionRing.injective _ _
  have hh : ¬ AlgebraicIndependent ℝ (ρ ∘ p) := fun he => h (.of_comp ρ he)
  obtain ⟨F,hz,hd⟩ := regular_relation hh
  have hc : ∀ r, ρ.toRingHom (algebraMap ℝ (R n) r) =
    algebraMap ℝ (FractionRing (R n)) r := ρ.commutes
  refine ⟨F,inj ?_,fun h0 => hd ?_⟩
  · exact (map_aeval hc p F).trans (hz.trans (map_zero _).symm)
  · change gradient F (ρ.toRingHom ∘ p) = 0
    rw [← map_gradient hc,h0]
    funext j
    exact map_zero _

theorem required_degree_drop (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hne : action (q+1) P g ≠ 0) (h0 : Start P e c)
    (hp : ∀ i < q, ¬ AlgebraicIndependent ℝ (P.p (i+1))) :
    ∃ i < q, (∃ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval (P.p (i+1)) F = 0 ∧
      gradient F (P.p (i+1)) ≠ 0) ∧
      ∀ F : MvPolynomial (Axis n) ℝ, MvPolynomial.aeval (P.p (i+1)) F = 0 →
        gradient F (P.p (i+1)) ≠ 0 →
        radial (n+1) ∣ topForm F ∧ 2 * heightDegree L c P i (e none) ≤ F.totalDegree := by
  have hm : ¬ ∀ i < q, Admissible L c P i (e none) :=
    fun hc => hne (formal_degree_prefix L hn h hi h0 hc)
  push Not at hm
  obtain ⟨i,hi',hbad⟩ := hm
  refine ⟨i,hi',position_relation (hp i hi'),fun F hz hd => ⟨?_,?_⟩⟩
  · by_contra hF
    exact hbad ⟨F,hz,hd,Or.inl hF⟩
  · exact le_of_not_gt fun hF => hbad ⟨F,hz,hd,Or.inr hF⟩

end Ivrii.Formal
