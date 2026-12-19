module
public import TwoTermWeylLawLean.R9Ivrii.MarkTower

/-! ## Differential stability at every cut of a regular optical word -/

public section
noncomputable section
open MvPowerSeries Set
namespace Ivrii.Formal

variable {n q : ℕ} {P : Path n} {e : Axes n} {c : Vars n → R n}
    {K L : Type} [Field K] [Field L] [Algebra K L]
    {ι : R n →+* L} {D : Vars n → Derivation ℤ L L} {W : Vars n → Weights n}

theorem initial_stable
    (hk : ∀ i, ∀ r : K, D i (algebraMap K L r) = 0)
    (hc : ∀ i j, D i (ι (c j)) = (Pi.single i 1 : Vars n → L) j) :
    DiffClosed D (lineField K ι c).toSubfield := by
  apply diffClosed_adjoin
  · intro i r
    rw [hk]
    exact (lineField K ι c).zero_mem
  rintro i _ ⟨j,rfl⟩
  rw [Function.comp_apply,hc]
  by_cases he : j = i
  · rw [he,Pi.single_eq_same]
    exact (lineField K ι c).one_mem
  · rw [Pi.single_eq_of_ne he]
    exact (lineField K ι c).zero_mem

theorem path_incoming (h : Valid (q+1) P) (inj : Function.Injective ι)
    (hr : ∀ r : ℝ, ∃ s : K, ι (C r) = algebraMap K L s)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none)) :
    let F := (pathField K ι c q P).toSubfield
    let x := scale ι (P.u 0) e
    Anchored ι F (P.p (q+1)) (P.u q) ∧ Scaled ι F x (P.u q) ∧ x ≠ 0 := by
  let F := (pathField K ι c q P).toSubfield
  let x := scale ι (P.u 0) e
  have hx : x ≠ 0 := left_ne_zero_of_mul
    ((scale_components inj he (fun i => (ha i).1)).1.trans_ne one_ne_zero)
  have hs : Scaled ι F x (P.u 0) := fun j =>
    line_le_path (scale_rational_direction (K := K) inj he (fun i => (ha i).1) j)
  have hp : Anchored ι F (P.p 0) (P.u 0) :=
    initial_anchor he ha (fun i => line_le_path (IntermediateField.subset_adjoin K _
      (mem_range_self i)))
  have m : Supports ι F P q := (path_contains hr).supports
  have hv := h.prefix (Nat.le_succ q)
  refine ⟨?_,propagate_normals inj hv m.normals hs le_rfl,hx⟩
  rw [h.line q (Nat.lt_succ_self q)]
  exact (m.anchor_at hv inj hx hs hp q le_rfl).shift _

theorem path_stable (h : Valid q P) (inj : Function.Injective ι)
    (hr : ∀ r : ℝ, ∃ s : K, ι (C r) = algebraMap K L s)
    (he : constantCoeff (P.u 0 (e none)) ≠ 0)
    (ha : ∀ i, P.u 0 (e (some i)) = c (.inl i) * P.u 0 (e none) ∧
      P.p 0 (e (some i)) = c (.inr i) + c (.inl i) * P.p 0 (e none))
    (hD : ∀ i f, D i (ι f) = ι (vary (W i) f)) (hf : DiffClosed D (lineField K ι c).toSubfield) :
    DiffClosed D (pathField K ι c q P).toSubfield := by
  induction q with
  | zero => rw [path_zero]; exact hf
  | succ q ih =>
    obtain ⟨hp,hs,hx⟩ := path_incoming h inj hr he ha
    rw [path_succ]
    exact Graph.mark_stable (h.incidence q (Nat.lt_succ_self q)) (h.transverse q (Nat.lt_succ_self q))
      inj hD (ih (h.prefix (Nat.le_succ q))) hp hs hx

end Ivrii.Formal
