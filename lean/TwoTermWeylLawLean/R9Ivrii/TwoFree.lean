module
public import TwoTermWeylLawLean.R9Ivrii.BackwardSupport

/-! ## Two arbitrary contacts interleaved with any number of plane reflections -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q k j : ℕ} {P : Path n} {g : Motion n}

theorem formal_planes_except_two (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (hj : j < k) (hk : k < q)
    (hp : ∀ i < q, i ≠ j → i ≠ k → ∀ b,
      ∃ r : ℝ, (P.graph i).normal (P.p (i+1)) b = C r) : action q P g = 0 := by
  let L := FractionRing (R n)
  let ι := algebraMap (R n) L
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have hj' := hj.trans hk
  have hf : Full (P.p (j+1)) (P.u j) := by
    rw [h.line j hj']
    exact (h.full_at j hj'.le).shift _
  obtain ⟨e,c,he,ha,_⟩ := hf.independent
  let x := scale ι (P.u j) e
  obtain ⟨F,hr,hpt,hjet,_,hs,hx,hnf⟩ := pencil_field (c := c) L hn hf
    (h.unit _ hj'.le) (h.incidence j hj') (h.transverse j hj') he (fun i => (ha i).1)
  have hs' (i : ℕ) (hi' : i < k) :
      CoordsIn ι F ((P.graph i).normal (P.p (i+1))) ∧
      ι ((P.graph i).normal (P.p (i+1)) ⬝ᵥ P.p (i+1)) ∈ F := by
    by_cases hij : i = j
    · subst i
      exact one_jet_support hpt hjet
    exact fixed_one_support h (hi'.trans hk) hr (hp i (by omega) hij hi'.ne)
  have mf : Supports ι F P k := ⟨hr,fun i h' => (hs' i h').1,fun i h' => (hs' i h').2⟩
  have mj : Supports ι F P j :=
    ⟨hr,fun i h' => mf.normals i (h'.trans hj),fun i h' => mf.offsets i (h'.trans hj)⟩
  have mb : FixedNormals (P.back q) (q-(k+1)) := by
    intro i hi'
    rw [P.back_contact (show i < q by omega)]
    exact hp (q-(i+1)) (by omega) (by omega) (by omega)
  have hpa : Anchored ι F (P.p j) (P.u j) := ⟨P.travel j,by rw [← h.line j hj']; exact hpt⟩
  obtain ⟨hu,ha'⟩ := mj.unwind (h.prefix hj'.le) inj (x := x) hx hs hpa
  have m := Supports.middle hn h hi (by omega : k+1+(q-(k+1)) = q) mf
    (mb.supports (h.back.prefix (by omega)) hr) inj hx hu ha'
  exact by_contra fun hne => hnf (support_recovery inj h m hu hi hne)

end Ivrii.Formal
