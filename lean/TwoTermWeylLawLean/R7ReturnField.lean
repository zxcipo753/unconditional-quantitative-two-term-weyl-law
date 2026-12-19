module
public import TwoTermWeylLawLean.R7SpinField
public import TwoTermWeylLawLean.R7AlgebraicRate

@[expose] public section
noncomputable section

open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]
variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e)

variable [Algebra A F] [IsFractionRing A F]

theorem weight_ne : algebraMap A F (p.weight q) ≠ 0 := by
  intro h
  have he := IsFractionRing.injective A F (h.trans (map_zero _).symm)
  exact (p.weight_pos (le_refl q)).ne' (by rw [he,map_zero])

def linearData (j : A →+* F) (f : Fin m → A) : Prop :=
  ∀ i k, IsAlgebraic (p.observed j f) (j (p.spin q i k) / j (p.weight q))

def shiftData (j : A →+* F) (f : Fin m → A) : Prop :=
  ∀ i, IsAlgebraic (p.observed j f) (j (p.offset q i) / j (p.weight q))

variable [IsDomain A] [CharZero F]

/-- Over the full first-contact ring and any list of less than d−1
arbitrary extra measurements, at least one entry of the normalized
affine return is transcendental. -/
theorem affine_transcendence (hq : 1 ≤ q) (f : Fin m → A) (hm : m < d-1) :
    ¬ (p.linearData (algebraMap A F) f ∧ p.shiftData (algebraMap A F) f) := by
  let j := algebraMap A F
  rintro ⟨hl,ht⟩
  obtain ⟨x,hp,hf,hn⟩ := p.affine_motion j (IsFractionRing.injective A F) hq f hm
  exact hn ⟨rate (D:=D) j x (p.weight q) / j (p.weight q),
    (div_mul_cancel₀ _ (p.weight_ne (F:=F))).symm,
    fun i k => p.ratio_rate f hp hf p.weight_ne (hl i k),
    fun i => p.ratio_rate f hp hf p.weight_ne (ht i)⟩

/-- For odd periods, a transcendental entry must already occur in
the orthogonal part, without using translations. -/
theorem odd_transcendence (hd : 1 ≤ d) (ho : Odd q) :
    ¬ p.linearData (algebraMap A F) (fun _ : Fin 0 => 0) := by
  let j := algebraMap A F
  intro hl
  obtain ⟨x,hp,hn⟩ := p.odd_field j (IsFractionRing.injective A F) hd ho
  exact hn ⟨rate (D:=D) j x (p.weight q) / j (p.weight q),
    (div_mul_cancel₀ _ (p.weight_ne (F:=F))).symm,
    fun i k => p.ratio_rate _ hp (fun r => Fin.elim0 r) p.weight_ne (hl i k)⟩

end Path
end Weyl.Jet.Infinite
