module
public import TwoTermWeylLawLean.R9Ivrii.PhaseArc

/-! ## Initial line and failure of orientation recovery in the arc fraction field -/

public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {p u : V n} {e : Axes n} {c : Vars n → R n}
    {K M : Type} [Field K] [Field M] [Algebra ℝ K] [Algebra ℝ M]
    [Algebra (PowerSeries K) M] [IsScalarTower ℝ (PowerSeries K) M]
    {φ : R n →ₐ[ℝ] M} {a b : Fin n → PowerSeries K}

omit [IsScalarTower ℝ (PowerSeries K) M] in
theorem realize_chart (inj : Function.Injective φ)
    (he : MvPowerSeries.constantCoeff (u (e none)) ≠ 0)
    (hc : ∀ i, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none))
    (hg : Generic (constantCoeff ∘ a) (constantCoeff ∘ b))
    (hj : ∀ j, φ (c j) = algebraMap (PowerSeries K) M (Sum.elim a b j)) :
    Realizes K e (φ ∘ p) (φ ∘ u) := by
  refine ⟨a,b,hg,?_,φ (u (e none)),?_,?_⟩
  · funext i
    simp [offset,side,(hc i).2,hj]
  · apply (map_ne_zero_iff φ inj).mpr
    exact fun h => he (by rw [h,map_zero])
  · funext j
    obtain ⟨_|i,rfl⟩ := e.surjective j
    · simp [vector]
    · simp [vector,(hc i).1,hj,mul_comm]

theorem start_arc (hn : 1 ≤ n) (hu : u ⬝ᵥ u = 1)
    (he : MvPowerSeries.constantCoeff (u (e none)) ≠ 0)
    (hc : ∀ i, u (e (some i)) = c (.inl i) * u (e none) ∧
      p (e (some i)) = c (.inr i) + c (.inl i) * p (e none))
    (hi : AlgebraicIndependent ℝ c) :
    ∃ (K M : Type) (_ : Field K) (_ : Field M) (_ : Algebra ℝ K) (_ : Algebra ℝ M)
      (_ : Algebra (PowerSeries K) M) (_ : IsScalarTower ℝ (PowerSeries K) M)
      (o : Origin K M) (φ : R n →ₐ[ℝ] M), Function.Injective φ ∧
      Realizes K e (φ ∘ p) (φ ∘ u) ∧
      (lineField ℝ φ.toRingHom c).toSubfield ≤ fractions o ∧
      scale φ.toRingHom u e ∉ fractions o := by
  let r : Fin n := ⟨0,hn⟩
  obtain ⟨K,hk,hr,_,_,a,b,hg⟩ := exists_center hn
  obtain ⟨M,hm,hS,hR,ht,o,φ,inj,hj⟩ := phase_arc hi (perturb_free r hg)
  have hg' : Generic (constantCoeff ∘ perturb r a) (constantCoeff ∘ (C ∘ b)) := by
    rw [perturb_origin,show constantCoeff ∘ (C ∘ b) = b from
      funext fun i => constantCoeff_C (b i)]
    exact hg
  refine ⟨K,M,hk,hm,hr,hR,hS,ht,o,φ,inj,realize_chart inj he hc hg' hj,?_,?_⟩
  · apply coords_le (v := φ ∘ c)
    · intro x
      rw [IsScalarTower.algebraMap_apply ℝ (PowerSeries K) M]
      exact in_fractions o _
    · intro j
      rw [Function.comp_apply,hj]
      exact in_fractions o _
  · obtain ⟨h0,h1⟩ := energy_simple r hg
    apply square_exclusion o h0 h1
    rw [scale_square (ι := φ.toRingHom) inj he (fun i => (hc i).1) hu,energy,
      map_add,map_one,map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [map_pow,← show φ.toRingHom (c (.inl i)) =
      algebraMap (PowerSeries K) M (perturb r a i) from hj (.inl i)]

end Ivrii.Formal.NullArc
