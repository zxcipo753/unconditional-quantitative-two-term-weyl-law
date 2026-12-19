module
public import TwoTermWeylLawLean.R9Ivrii.EmbeddedNormal

/-! ## One prescribed reflection along a power series arc of lines -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K M : Type} [Field K] [Field M] [Algebra ℝ K]
    [Algebra (PowerSeries K) M] {e : Axes n} {p q u v : Axis n → M}

def Realizes (K : Type) [Field K] [Algebra ℝ K] [Algebra (PowerSeries K) M]
    (e : Axes n) (p u : Axis n → M) : Prop :=
  let f := algebraMap (PowerSeries K) M
  ∃ a b : Fin n → PowerSeries K, Generic (constantCoeff ∘ a) (constantCoeff ∘ b) ∧
    offset e p (f ∘ a) = f ∘ b ∧ ∃ d : M, d ≠ 0 ∧ u = d • vector e (f ∘ a)

theorem Realizes.shift (h : Realizes K e p u) (t : M) : Realizes K e (p + t • u) u := by
  obtain ⟨a,b,hg,he,d,hd,rfl⟩ := h
  refine ⟨a,b,hg,?_,d,hd,rfl⟩
  rw [← he]
  funext i
  simp [offset,side,vector]
  ring

omit [Algebra ℝ K] in
theorem map_offset {A : Type} [CommRing A] (f : A →+* M) (e : Axes n)
    (x : Axis n → A) (a : Fin n → A) :
    f ∘ offset e x a = offset e (f ∘ x) (f ∘ a) := by
  funext j
  simp [offset,side]

variable [Algebra ℝ M] [IsScalarTower ℝ (PowerSeries K) M]
    {P : MvPolynomial (Axis n) ℝ}

theorem Realizes.step (h : Realizes K e q u) (o : Origin K M)
    (hn : 1 ≤ n) (hp : NonCircular P) (hz : MvPolynomial.aeval q P = 0)
    (hr : ∀ x : coords q, x ^ 2 ≠ -1)
    (hw : gradient P q ⬝ᵥ gradient P q ≠ 0)
    (hb : bounce (gradient P q) u = (gradient P q ⬝ᵥ gradient P q) • v) :
    Realizes K e q v ∧ ∀ i, ∃ t : PowerSeries K, algebraMap (PowerSeries K) M t = q i := by
  obtain ⟨a,b,hg,hl,d,hd,rfl⟩ := h
  have hne : gradient P q ≠ 0 := fun he => hw (by rw [he,zero_dotProduct])
  obtain ⟨x,hx,he,hf⟩ := finite_contact o hn hp hz hne hr hg hl
  rw [← he] at hg
  obtain ⟨c,s,hs,hc,hg'⟩ := continue_arc hf hx hg hz hw
  refine ⟨⟨c,offset e x c,?_,?_,?_,?_,?_⟩,fun i => ⟨_,hx i⟩⟩
  · rwa [map_offset]
  · rw [map_offset,show algebraMap (PowerSeries K) M ∘ x = q from funext hx]
  · exact (gradient P q ⬝ᵥ gradient P q)⁻¹ * (d * algebraMap (PowerSeries K) M s)
  · exact mul_ne_zero (inv_ne_zero hw) (mul_ne_zero hd (hs.map _).ne_zero)
  · have ht := map_projective (algebraMap (PowerSeries K) M) hc
    rw [map_gradient (fun r => (IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M r).symm),
      show algebraMap (PowerSeries K) M ∘ x = q from funext hx] at ht
    rw [bounce_smul,ht] at hb
    rw [mul_smul,mul_smul,hb,inv_smul_smul₀ hw]

end Ivrii.Formal.NullArc
