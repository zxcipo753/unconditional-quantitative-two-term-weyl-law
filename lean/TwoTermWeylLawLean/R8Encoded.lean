module
public import TwoTermWeylLawLean.R8SilentRank

@[expose] public section
noncomputable section
open Set Matrix Module
namespace Weyl.Jet.Infinite

variable {d q n m : ℕ} {A K F : Type} [CommRing A] [_root_.Field F]


variable [Algebra ℚ A] [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D : Fin (2*(d-1)) → Derivation ℚ A A} {e : A →+* K}

namespace Path
variable (p : Path d q D e) (j : A →+* F)

def captured (f : Fin m → A) : Subring F :=
  Subring.closure {y | ∃ b, j b = y ∧ ∀ x ∈ LinearMap.ker (measurement (D:=D) j f),
    rate (D:=D) j x b = 0}

theorem captured_mem (f : Fin m → A) (i : Fin m) :
    j (f i) ∈ captured (D:=D) j f := by
  exact Subring.subset_closure ⟨_,rfl,fun _ hx => congrFun (LinearMap.mem_ker.mp hx) i⟩

theorem captured_silent [IsDomain A] [Algebra A F] [IsFractionRing A F]
    (f : Fin m → A) : ∀ x ∈ LinearMap.ker (measurement (D:=D) (algebraMap A F) f),
      silent (D:=D) (algebraMap A F) (captured (D:=D) (algebraMap A F) f) x := by
  intro x hx
  let j := algebraMap A F
  obtain ⟨r,hr,ha,hm⟩ := fraction_rate (rate (D:=D) j x) (rate_add j x) (rate_mul j x)
  have h0 : r 0 = 0 := by simpa [rate,dotProduct] using hr 0
  have h1 : r 1 = 0 := by simpa [rate,dotProduct] using hr 1
  let g : F →+ F := ⟨⟨r,h0⟩,ha⟩
  let R : Subring F :=
    { carrier := {y | r y = 0}
      zero_mem' := h0
      one_mem' := h1
      add_mem' := fun {a b} h k => (ha a b).trans ((congrArg₂ (· + ·) h k).trans (zero_add _))
      neg_mem' := fun {a} h => (map_neg g a).trans ((congrArg Neg.neg h).trans neg_zero)
      mul_mem' := by
        intro a b h k
        change r a = 0 at h
        change r b = 0 at k
        change r (a*b) = 0
        rw [hm,h,k,mul_zero,mul_zero,add_zero] }
  have ht : captured (D:=D) j f ≤ R := by
    apply Subring.closure_le.mpr
    rintro _ ⟨b,rfl,h⟩
    exact (hr b).trans (h _ hx)
  exact ⟨r,hr,ha,hm,fun _ h => ht h⟩

end Path
end Weyl.Jet.Infinite
