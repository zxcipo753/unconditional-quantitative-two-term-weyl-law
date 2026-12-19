module
public import TwoTermWeylLawLean.R9Ivrii.FirstQuadric

/-! ## The formal path theorem for any power of one real quadric

All contacts use the same quadric in fixed physical coordinates. The
individual graph coordinates and jets, choice of root, signs of travel,
and final affine isometry remain unrestricted. The proof computes the
supporting field directly, with no splitting-field assumption. -/

@[expose] public section
noncomputable section
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {g : Motion n} {e : Axes n} {Q : Quadric n}

def Quadric.relabel (Q : Quadric n) (σ : Equiv.Perm (Coord n)) : Quadric n where
  point := Q.point ∘ σ
  grad := Q.grad ∘ σ
  reg := by
    intro he
    apply Q.reg
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact congrFun he i
  coeff i j := Q.coeff (σ i) (σ j)

theorem reindex_pair {A : Type} [AddCommMonoid A] (σ : Equiv.Perm (Coord n))
    (f : Coord n → Coord n → A) :
    (∑ j, ∑ k, f (σ j) (σ k)) = ∑ j, ∑ k, f j k :=
  Fintype.sum_equiv σ _ _ (fun j => Equiv.sum_comp σ (f (σ j)))

theorem Quadric.Word.relabel (h : Q.Word e P q) (a : Axes n) :
    (Q.relabel (a.trans e.symm)).Word a P q := by
  let σ := a.trans e.symm
  have he (j : Coord n) : e (σ j) = a j := e.apply_symm_apply _
  have hw (p : V n) (j : Coord n) :
      (Q.relabel σ).rel a p j = Q.rel e p (σ j) := by
    rw [rel, rel, he]
    rfl
  intro i hi
  obtain ⟨hv,k,hk,hg⟩ := h i hi
  change (Q.relabel σ).At a _ _
  refine ⟨?_,k,hk,fun j => ?_⟩
  · simp only [value, form, lin, hw]
    change (∑ j, ∑ l, algebraMap ℝ (R n) (Q.coeff (σ j) (σ l)) *
      Q.rel e (P.p (i+1)) (σ j) * Q.rel e (P.p (i+1)) (σ l)) +
      (∑ j, algebraMap ℝ (R n) (Q.grad (σ j)) * Q.rel e (P.p (i+1)) (σ j)) = 0
    rw [reindex_pair σ (fun j l => algebraMap ℝ (R n) (Q.coeff j l) *
      Q.rel e (P.p (i+1)) j * Q.rel e (P.p (i+1)) l),
      Equiv.sum_comp σ (fun j => algebraMap ℝ (R n) (Q.grad j) * Q.rel e (P.p (i+1)) j)]
    exact hv
  · specialize hg (σ j)
    rw [he] at hg
    simp only [gradient, hw]
    dsimp only [Quadric.relabel, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun l => algebraMap ℝ (R n) (Q.coeff l (σ j)) * Q.rel e (P.p (i+1)) l),
      Equiv.sum_comp σ (fun l => algebraMap ℝ (R n) (Q.coeff (σ j) l) * Q.rel e (P.p (i+1)) l)]
    exact hg

variable {L : Type} [Field L] [Algebra ℝ L] {F : Subfield L}

theorem Quadric.Word.supports (h : Q.Word e P q) (hv : Valid q P)
    (φ : R n →ₐ[ℝ] L) (inj : Function.Injective φ)
    (hc : ∀ a : ℝ, algebraMap ℝ L a ∈ F)
    (hp : ∀ j, φ (P.p 1 j) ∈ F)
    {s : L} (hs : s ≠ 0) (hu : Scaled φ.toRingHom F s (P.u 0)) :
    Supports φ.toRingHom F P q := by
  have pos (i : ℕ) (hi : i < q) : ∀ j, φ (P.p (i+1) j) ∈ F := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => exact hp
      | succ i =>
        refine Quadric.next_mem h hv hi inj hc (ih i (Nat.lt_succ_self _) (by omega)) hs ?_
        apply propagate_normals (ι := φ.toRingHom) inj (hv.prefix hi.le) _ hu le_rfl
        intro j hj
        exact (h j (by omega)).normal_mem inj hc (ih j hj (by omega))
  have normals (i : ℕ) (hi : i < q) :=
    (h i hi).normal_mem inj hc (pos i hi)
  constructor
  · intro a
    change φ (MvPowerSeries.C a) ∈ F
    rw [MvPowerSeries.c_eq_algebraMap, φ.commutes]
    exact hc _
  · exact normals
  · intro i hi
    simp only [dotProduct, map_sum, map_mul]
    exact F.sum_mem fun j _ => F.mul_mem (normals i hi j) (pos i hi j)

theorem formal_quadric (hn : 1 ≤ n) (hv : Valid q P) (hi : IdentityOnLines q P g)
    (h : Q.Word e P q) : action q P g = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact formal_empty hn hv hi
  let L := FractionRing (R n)
  let φ : R n →ₐ[ℝ] L := IsScalarTower.toAlgHom ℝ (R n) L
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  have inj : Function.Injective φ := IsFractionRing.injective (R n) L
  obtain ⟨a,c,hb,ha,hc⟩ := hv.full.independent
  have hw := h.relabel a
  let D := Q.relabel (a.trans e.symm)
  let F := (lineField ℝ φ.toRingHom c).toSubfield
  obtain ⟨r,hr,hp⟩ := Quadric.first_mem hn hw hv hq φ inj hc ha
  have hs := scale_rational_direction (K := ℝ) (ι := φ.toRingHom) inj hb (fun i => (ha i).1)
  have hx : scale φ.toRingHom (P.u 0) a ≠ 0 := left_ne_zero_of_mul
    ((scale_components (ι := φ.toRingHom) inj hb (fun i => (ha i).1)).1.trans_ne one_ne_zero)
  have ht : Scaled φ.toRingHom (insertRoot F r) (scale φ.toRingHom (P.u 0) a) (P.u 0) :=
    fun j => le_insertRoot F r (hs j)
  have hm := hw.supports hv φ inj (F := insertRoot F r)
    (fun x => le_insertRoot F r ((lineField ℝ φ.toRingHom c).algebraMap_mem x)) hp hx ht
  apply formal_real_kernel hn hv hi φ inj hb (fun i => (ha i).1) hc hm
  apply (KernelBound.of_preserves (φ ∘ c) (PreservesSquares.refl F)).radical D hr
  rw [hr]
  exact linePoly_mem _ _

end Ivrii.Formal
