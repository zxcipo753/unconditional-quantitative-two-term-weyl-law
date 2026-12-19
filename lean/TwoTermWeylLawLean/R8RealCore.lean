module
public import TwoTermWeylLawLean.R8RealIdeal

@[expose] public section
noncomputable section
namespace Weyl.Jet.Infinite

variable {A K ι : Type} [CommRing A] [Algebra ℚ A] (D : ι → Derivation ℚ A A)
    [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K] (e : A →+* K)

theorem word_in_real {n : ℕ} (v : Fin n → A) (h : ∑ i, v i * v i = 0)
    (i : Fin n) (l : List ι) (I : Ideal A) (hi : realIdeal I) :
    word D l (v i) ∈ I := by
  induction l using List.reverseRecOn generalizing I with
  | nil => exact hi n v (h.symm ▸ I.zero_mem) i
  | append_singleton l a ih =>
    have hw (x : A) : word D (l ++ [a]) x = D a (word D l x) := by
      clear ih
      induction l generalizing x with
      | nil => rfl
      | cons b l ih => exact ih (D b x)
    rw [hw]
    exact ih _ (along_real (D a) I hi) 1

def Anisotropic (R : Type) [CommRing R] : Prop :=
  ∀ (n : ℕ) (v : Coord n R), v ⬝ᵥ v = 0 → v = 0

/-- The ordered center alone suffices, even with mixed derivatives.
The statement on the quotient needs no choice of ordering on it. -/
theorem core_real : Anisotropic (Core D e) := by
  intro n v hv
  funext i
  apply separated D e
  intro l
  apply word_in_real (diff D e) v hv i l (RingHom.ker (eval D e))
  intro m w hw k
  rw [RingHom.mem_ker,map_sum] at hw
  simp only [map_mul] at hw
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)).mp hw k
    (Finset.mem_univ _)
  exact mul_self_eq_zero.mp hz

omit [Algebra ℚ A] in
theorem fraction_real [IsDomain A] (h : Anisotropic A)
    (F : Type) [_root_.Field F] [Algebra A F] [IsFractionRing A F] :
    Anisotropic F := by
  intro n v hv
  obtain ⟨⟨b,hb⟩,h'⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A) v
  choose u hu using h'
  let j := algebraMap A F
  have hj := IsFractionRing.injective A F
  have he : j ∘ u = j b • v := funext fun i => (hu i).trans (Algebra.smul_def b (v i))
  have hz : u = 0 := h _ _ (hj (by
    rw [← map_dot,he,smul_dotProduct,dotProduct_smul,hv,smul_zero,smul_zero,map_zero]))
  rw [hz,show j ∘ (0 : Coord n A) = 0 by ext; simp] at he
  exact (smul_eq_zero.mp he.symm).resolve_left fun h0 =>
    nonZeroDivisors.ne_zero hb (hj (h0.trans (map_zero j).symm))

end Weyl.Jet.Infinite
