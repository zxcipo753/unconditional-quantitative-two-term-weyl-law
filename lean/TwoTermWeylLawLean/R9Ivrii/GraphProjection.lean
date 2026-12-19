module
public import TwoTermWeylLawLean.R9Ivrii.NullProjection
public import TwoTermWeylLawLean.R9Ivrii.ConjugateDerivatives

/-! ## Dominance of the isotropic projection of a real graph

The selected coordinate plane contains the vertical axis. Its horizontal
direction proves independence of the remaining null coordinate. -/

public section
noncomputable section
namespace Ivrii.Formal

variable {n : ℕ} {L M : Type} [Field L] [Field M]
    {z : M} {e : Axes n} {a b : Axis n}

theorem nonreal_slope (f : L →+* M) (hz : z ^ 2 = -1)
    (hr : ∀ x : L, x ^ 2 ≠ -1) {x y : L} (h : x = 1 ∨ y = 1) :
    f y - z * f x ≠ 0 := by
  intro he
  have hh := sub_eq_zero.mp he
  by_cases hx : x = 0
  · rw [hx,map_zero,mul_zero] at hh
    have hy := h.resolve_left (fun h => zero_ne_one (hx.symm.trans h))
    exact one_ne_zero (by rw [hy,map_one] at hh; exact hh)
  have hn : f x ≠ 0 := fun h => hx (f.injective (h.trans (map_zero f).symm))
  apply imaginary_outside f hz hr (y/x)
  rw [map_div₀,hh,mul_div_cancel_right₀ _ hn]

theorem horizontal_choice (hab : a ≠ b) (hv : e none = a ∨ e none = b) :
    ∃ i, (e (some i) = a ∨ e (some i) = b) ∧
      ∀ k : ResidualAxes a b, ∃ j, k.val = e (some j) ∧ j ≠ i := by
  have hex : ∃ i, e (some i) = a ∨ e (some i) = b := by
    rcases hv with h|h
    · obtain ⟨i,hi⟩ := axis_horizontal (e := e) (show b ≠ e none by rw [h]; exact hab.symm)
      exact ⟨i,Or.inr hi.symm⟩
    · obtain ⟨i,hi⟩ := axis_horizontal (e := e) (show a ≠ e none by rw [h]; exact hab)
      exact ⟨i,Or.inl hi.symm⟩
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,hi,fun k => ?_⟩
  have hk : k.val ≠ e none := by
    rcases hv with h|h
    · rw [h]; exact k.2.1
    · rw [h]; exact k.2.2
  obtain ⟨j,hj⟩ := axis_horizontal hk
  refine ⟨j,hj,fun he => ?_⟩
  rw [he] at hj
  exact hi.elim (fun h => k.2.1 (hj.trans h)) (fun h => k.2.2 (hj.trans h))

variable [CharZero M] [Algebra L M] [Algebra.IsSeparable L M]
    {G : Graph n} {p : V n} {D : Fin n → Derivation ℤ L L}
    {ι : R n →+* L} {E : Subfield L}

theorem Graph.Derivatives.project (hd : G.Derivatives ι E p D)
    (hab : a ≠ b) (hv : G.axes none = a ∨ G.axes none = b)
    (hz : z ^ 2 = -1) (hr : ∀ x : L, x ^ 2 ≠ -1) :
    let f := algebraMap L M
    AlgebraicIndependent (imaginaryBase E f z) (lightFront z a b (fun k => f (ι (p k)))) := by
  intro f
  let x := fun k => ι (p k)
  let y := fun k => f (x k)
  let F := imaginaryBase E f z
  choose B hB using fun i => extend_derivation M (D i)
  have hb (i r) : B i (f r) = f (D i r) := hB i r
  have hf : F ≤ stationary B := by
    apply insertRoot_le
    · rintro _ ⟨r,hr,rfl⟩ i
      rw [hb,hd.constants hr i,map_zero]
    · exact fun i => imaginary_stationary hz _
  have hh (i j) : B i (y (G.axes (some j))) = (Pi.single i 1 : Fin n → M) j := by
    simp [y,x,hb,hd.horizontal,Pi.single_apply,apply_ite f]
  obtain ⟨i,hi,hk⟩ := horizontal_choice hab hv
  apply front_independent (rest_independent hf hh hv) (B i) (fun t ht => hf ht i)
  · intro k
    obtain ⟨j,hj,hn⟩ := hk k
    rw [hj,hh,Pi.single_eq_of_ne hn]
  · rw [map_sub,Derivation.leibniz,imaginary_stationary hz,smul_zero,add_zero,smul_eq_mul,
      hb,hb]
    apply nonreal_slope f hz hr
    rcases hi with hi|hi
    · left; rw [← hi,hd.horizontal,Pi.single_eq_same]
    · right; rw [← hi,hd.horizontal,Pi.single_eq_same]

end Ivrii.Formal
