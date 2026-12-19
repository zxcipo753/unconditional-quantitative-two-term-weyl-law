module
public import TwoTermWeylLawLean.R9Ivrii.NullOutgoing

/-! ## Normalizing the outgoing series and continuing a generic null arc -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K M S A : Type} [CommRing S] [CommRing A]
    {e : Axes n}

theorem normalize {v : Axis n → S} (h : IsUnit (v (e none))) :
    ∃ c : Fin n → S, v = v (e none) • vector e c := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i => ↑u⁻¹ * v (e (some i)),?_⟩
  funext j
  obtain ⟨_|i,rfl⟩ := e.surjective j <;> simp [vector,← hu,← mul_assoc]

theorem map_gradient [Algebra ℝ S] [Algebra ℝ A] {f : S →+* A}
    (hf : ∀ r, f (algebraMap ℝ S r) = algebraMap ℝ A r) (P : MvPolynomial (Axis n) ℝ)
    (x : Axis n → S) : f ∘ gradient P x = gradient P (f ∘ x) :=
  funext fun i => map_aeval hf x (MvPolynomial.pderiv i P)

theorem map_projective (f : S →+* A) {N : Axis n → S} {a c : Fin n → S} {s : S}
    (h : bounce N (vector e a) = s • vector e c) :
    bounce (f ∘ N) (vector e (f ∘ a)) = f s • vector e (f ∘ c) := by
  have ht := congrArg (fun v => f ∘ v) h
  rw [map_bounce,show f ∘ vector e a = vector e (f ∘ a) from funext (map_vector e _ _)] at ht
  rw [ht]
  funext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_vector]

variable [Field K] [Field M] [Algebra ℝ K] [Algebra ℝ M]
    [Algebra (PowerSeries K) M] [IsScalarTower ℝ (PowerSeries K) M]
    {o : Origin K M} {x : Axis n → PowerSeries K} {q : Axis n → M}
    {P : MvPolynomial (Axis n) ℝ} {a : Fin n → PowerSeries K}

theorem continue_arc (h : Faithful o (coords q) e (constantCoeff ∘ a))
    (hx : ∀ i, algebraMap (PowerSeries K) M (x i) = q i)
    (hg : Generic (constantCoeff ∘ a) (offset e (constantCoeff ∘ x) (constantCoeff ∘ a)))
    (hp : MvPolynomial.aeval q P = 0) (hn : gradient P q ⬝ᵥ gradient P q ≠ 0) :
    ∃ (c : Fin n → PowerSeries K) (s : PowerSeries K), IsUnit s ∧
      bounce (gradient P x) (vector e a) = s • vector e c ∧
      Generic (constantCoeff ∘ c) (offset e (constantCoeff ∘ x) (constantCoeff ∘ c)) := by
  let z := constantCoeff ∘ x
  have hz (i) : o.Res (q i) (z i) := hx i ▸ o.series (x i)
  have hw (i) : o.Res (gradient P q i) (gradient P z i) :=
    Origin.polynomial o.real hz (MvPolynomial.pderiv i P)
  have he := Origin.polynomial o.real hz P
  rw [hp] at he
  have hn' := h.normal_square (gradient_mem P q) hw hn
  have hd : gradient P q ≠ 0 := fun h0 => hn (by rw [h0,zero_dotProduct])
  have ht := h.linear (gradient_mem P q) hw hd
  let v := bounce (gradient P x) (vector e a)
  have hu : IsUnit (v (e none)) := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    change (constantCoeff ∘ bounce (gradient P x) (vector e a)) (e none) ≠ 0
    rw [map_bounce,map_gradient (coeff_real K),show constantCoeff ∘ vector e a =
      vector e (constantCoeff ∘ a) from funext (map_vector e _ _)]
    exact h.reflected (gradient_mem P q) hw hn _
  obtain ⟨c,hc⟩ := normalize hu
  have h0 := map_projective constantCoeff hc
  rw [map_gradient (coeff_real K)] at h0
  exact ⟨c,_,hu,hc,generic_outgoing hg (he.unique o.zero) hn' ht
    (isUnit_iff_constantCoeff.mp hu).ne_zero h0⟩

end Ivrii.Formal.NullArc
