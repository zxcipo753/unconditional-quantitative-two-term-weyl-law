module
public import TwoTermWeylLawLean.R9Marked

@[expose] public section
noncomputable section
open MvPowerSeries Matrix Ivrii.Formal
namespace Weyl.Jet.Bridge
variable {n q : ℕ} {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {A : Type} [CommRing A] [Algebra ℚ A]
    {D : Fin (2*(n+1-1)) → Derivation ℚ A A} {e : A →+* K}

/-- Start on the last contact. The initial ray ends at the first contact. -/
theorem cycle_of_path (hq : 0 < q) (p : Infinite.Path (n+1) q D e) :
    Nonempty (Cycle K n q) := by
  let prev := fun i : ℕ => if i = 0 then q else i
  have hm (i) (hi : i < q) : prev i ∈ Set.Icc 1 q := by
    simp only [prev,Set.mem_Icc]
    split <;> omega
  have hu (i) : p.u (prev i) = p.u i := by
    unfold prev
    split
    · subst i; exact p.close
    rfl
  have he (i) (hi : i < q) : (if prev i = q then 1 else prev i + 1) = i+1 := by
    unfold prev
    split_ifs <;> omega
  let f := liftRay p
  refine ⟨⟨fun i => f ∘ p.P (prev i), fun i => f ∘ p.u i,
    fun i => f (p.l (prev i)), rank_ray p,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    rw [← RingHom.map_dotProduct,show p.u i ⬝ᵥ p.u i = 1 from p.unit i hi,map_one]
  · intro i hi
    funext b
    have ha := p.edge (prev i) (hm i hi) b
    rw [he i hi,hu,sub_eq_iff_eq_add'] at ha
    change f (p.P (i+1) b) = f (p.P (prev i) b) + f (p.l (prev i)) * f (p.u i b)
    rw [ha,map_add,map_mul]
  · intro i hi a
    have ha := p.normal (i+1) ⟨by omega,hi⟩ (axes n a)
    rw [Nat.add_sub_cancel] at ha
    change ((f ∘ p.u i) - (f ∘ p.u (i+1))) ⬝ᵥ (fun b => pderiv a (f (p.P (i+1) b))) = 0
    simp only [dotProduct,Pi.sub_apply,Function.comp_apply,f,partial_ray,← map_sub,
      ← map_mul,← map_sum,ha,map_zero]
  · intro i hi
    have hh : f ∘ p.u i - f ∘ p.u (i+1) = f ∘ (p.u i - p.u (i+1)) := by
      funext b
      exact (map_sub f _ _).symm
    rw [hh,← RingHom.map_dotProduct,center]
    exact incidence p hi
  · intro i hi
    rw [center]
    exact p.length_pos _ (hm i hi)
  · simp [prev]
  · rw [p.close]

theorem hypercycle (hq : 0 < q) (hn : ¬ (failures (n+1) q).Nonempty) :
    Nonempty (Cycle ℝ* n q) := by
  obtain ⟨p⟩ := Infinite.path_of_unbounded hq hn
  exact cycle_of_path hq p

end Weyl.Jet.Bridge
