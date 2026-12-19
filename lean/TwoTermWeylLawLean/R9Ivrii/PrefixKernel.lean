module
public import TwoTermWeylLawLean.R9Ivrii.LastMark
public import TwoTermWeylLawLean.R9Ivrii.QuadricWord

/-! ## Closing the path with one arbitrary final mirror

Only the preceding contacts enter the field condition. In particular,
no relation at all between the final graph and the preceding quadric
or hyperplanes is required. The terminal isometry is arbitrary. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {L : Type} [Field L]
    {e : Axes n} {c : Vars n → R n} {F : Subfield L}

theorem Supports.close_chart {K : Type} [Field K] [Algebra K L]
    (hn : 1 ≤ n) (h : Valid (q+1) P) (hi : IdentityOnLines (q+1) P g)
    {ι : R n →+* L} (inj : Function.Injective ι) (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (hc : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (m : Supports ι F P q) (hle : (lineField K ι c).toSubfield ≤ F) :
    Supports ι F P (q+1) := by
  have ha := fun i => (hc i).1
  have hx : scale ι (P.u 0) e ≠ 0 :=
    left_ne_zero_of_mul ((scale_components inj he ha).1.trans_ne one_ne_zero)
  have hs := scale_rational_direction (K := K) inj he ha
  apply m.close hn h hi inj hx (fun j => hle (hs j))
  apply initial_anchor he hc
  intro i
  exact hle (IntermediateField.subset_adjoin K _ (Set.mem_range_self i))

variable [Algebra ℝ L]

theorem formal_prefix_kernel (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (hc : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (ha : AlgebraicIndependent ℝ c) (m : Supports φ.toRingHom F P q)
    (hk : KernelBound (φ ∘ c) (lineField ℝ φ.toRingHom c).toSubfield F) :
    action (q+1) P g = 0 :=
  formal_real_kernel hn h hi φ inj he (fun i => (hc i).1) ha
    (m.close_chart hn h hi inj he hc hk.1) hk

theorem formal_planes_then_any (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hp : FixedNormals P q) : action (q+1) P g = 0 := by
  let L := FractionRing (R n)
  let φ : R n →ₐ[ℝ] L := IsScalarTower.toAlgHom ℝ (R n) L
  have hinj : Function.Injective φ := IsFractionRing.injective (R n) L
  obtain ⟨e,c,he,hc,ha⟩ := h.full.independent
  let F := (lineField ℝ φ.toRingHom c).toSubfield
  have hm : Supports φ.toRingHom F P q := by
    apply hp.supports (h.prefix (Nat.le_succ q))
    intro r
    change φ (C r) ∈ lineField ℝ φ.toRingHom c
    rw [c_eq_algebraMap,φ.commutes]
    exact (lineField ℝ φ.toRingHom c).algebraMap_mem _
  exact formal_prefix_kernel hn h hi φ hinj he hc ha hm
    (KernelBound.of_preserves _ (PreservesSquares.refl F))

theorem formal_quadric_then_any {Q : Quadric n} (hn : 1 ≤ n) (h : Valid (q+1) P)
    (hi : IdentityOnLines (q+1) P g) (hp : Q.Word e P q) : action (q+1) P g = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact formal_one hn h hi
  have hv := h.prefix (Nat.le_succ q)
  let L := FractionRing (R n)
  let φ : R n →ₐ[ℝ] L := IsScalarTower.toAlgHom ℝ (R n) L
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  have inj : Function.Injective φ := IsFractionRing.injective (R n) L
  obtain ⟨a,c,hb,ha,hc⟩ := h.full.independent
  let D := Q.relabel (a.trans e.symm)
  let F := (lineField ℝ φ.toRingHom c).toSubfield
  have hw := hp.relabel a
  obtain ⟨r,hr,hr'⟩ := Quadric.first_mem hn hw hv hq φ inj hc ha
  have hs := scale_rational_direction (K := ℝ) (ι := φ.toRingHom) inj hb (fun i => (ha i).1)
  have hx : scale φ.toRingHom (P.u 0) a ≠ 0 := left_ne_zero_of_mul
    ((scale_components (ι := φ.toRingHom) inj hb (fun i => (ha i).1)).1.trans_ne one_ne_zero)
  have ht : Scaled φ.toRingHom (insertRoot F r) (scale φ.toRingHom (P.u 0) a) (P.u 0) :=
    fun j => le_insertRoot F r (hs j)
  have hm := hw.supports hv φ inj (F := insertRoot F r)
    (fun x => le_insertRoot F r ((lineField ℝ φ.toRingHom c).algebraMap_mem x)) hr' hx ht
  apply formal_prefix_kernel hn h hi φ inj hb ha hc hm
  apply (KernelBound.of_preserves (φ ∘ c) (PreservesSquares.refl F)).radical D hr
  rw [hr]
  exact linePoly_mem _ _

theorem formal_complex_prefix [Algebra ℂ L] [IsScalarTower ℝ ℂ L]
    (hn : 1 ≤ n) (h : Valid (q+1) P) (hi : IdentityOnLines (q+1) P g)
    (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ)
    (hk : ∀ e : Axes n, ∀ c : Vars n → R n, constantCoeff (P.u 0 (e none)) ≠ 0 →
      (∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
        P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) →
      AlgebraicIndependent ℝ c → KernelBound (φ ∘ c) (lineField ℂ φ.toRingHom c).toSubfield
        (pathField ℂ φ.toRingHom c q P).toSubfield) : action (q+1) P g = 0 := by
  obtain ⟨a,b,hb,ha,hc⟩ := h.full.independent
  have hh := hk a b hb ha hc
  apply formal_complex_kernel hn h hi φ inj hb (fun i => (ha i).1) hc _ hh
  apply Supports.close_chart hn h hi inj hb ha _ hh.1
  apply ContainsMarks.supports
  apply path_contains
  intro r
  refine ⟨algebraMap ℝ ℂ r,?_⟩
  rw [← IsScalarTower.algebraMap_apply ℝ ℂ L,MvPowerSeries.c_eq_algebraMap]
  exact φ.commutes r

end Ivrii.Formal
