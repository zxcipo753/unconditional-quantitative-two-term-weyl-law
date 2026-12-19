module
public import TwoTermWeylLawLean.R9Ivrii.BlockField
import Mathlib.Tactic.Ring

/-! ## Two independent real quadric blocks separated by any mirror

All three portions can have unrelated geometry. Each block may be
empty, the fixed isometry is arbitrary, and no separation, sign or
genericity condition on the central contacts is imposed. -/

public section
noncomputable section
open MvPowerSeries
namespace Ivrii.Formal

variable {n q k l : ℕ} {P : Path n} {Q D : Quadric n} {e b : Axes n} {g : Motion n}

theorem formal_two_blocks (hn : 1 ≤ n) (h : Valid q P) (hi : IdentityOnLines q P g)
    (hk : k+1+l = q) (hf : Q.Word e P k)
    (hb : ∀ i, k < i → i < q → D.At b (P.p (i+1)) ((P.graph i).normal (P.p (i+1)))) :
    action q P g = 0 := by
  let L := FractionRing (R n)
  let φ : R n →ₐ[ℝ] L := IsScalarTower.toAlgHom ℝ (R n) L
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  have inj : Function.Injective φ := IsFractionRing.injective (R n) L
  obtain ⟨a,c,he,ha,hc⟩ := h.full.independent
  let F := (lineField ℝ φ.toRingHom c).toSubfield
  let s := scale φ.toRingHom (P.u 0) a
  have hs : Scaled φ.toRingHom F s (P.u 0) :=
    scale_rational_direction (K := ℝ) (ι := φ.toRingHom) inj he (fun i => (ha i).1)
  have hx : s ≠ 0 := left_ne_zero_of_mul
    ((scale_components (ι := φ.toRingHom) inj he (fun i => (ha i).1)).1.trans_ne one_ne_zero)
  have hf' (hk' : 0 < k) (i : Fin n) :
      ((identityMotion n).rotate (P.p 1) + (identityMotion n).shift) (a (some i)) =
        c (.inr i) + c (.inl i) *
          ((identityMotion n).rotate (P.p 1) + (identityMotion n).shift) (a none) := by
    simp only [identity_rotate,identity_shift,Pi.zero_apply,add_zero,h.line 0 (by omega),Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,(ha i).1,(ha i).2]
    ring
  obtain ⟨H,hF,hH,m⟩ := hf.extend hn (h.prefix (by omega)) (identityMotion n) φ inj hc
    hf' hx hs (KernelBound.of_preserves _ (PreservesSquares.refl F))
  have hb' : D.Word b (P.back q) l :=
    Quadric.back_word (by omega) (fun i hu hv => hb i (by omega) hv)
  have hc' (hl : 0 < l) (i : Fin n) :
      (g.rotate ((P.back q).p 1) + g.shift) (a (some i)) =
        c (.inr i) + c (.inl i) * (g.rotate ((P.back q).p 1) + g.shift) (a none) := by
    obtain ⟨r,hr⟩ := hi.2
    have hy := (ha i).2
    rw [hr,Pi.add_apply,Pi.add_apply _ _ (a none),Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,(ha i).1] at hy
    change (g.rotate (P.p q) + g.shift) _ = _ + _ * (g.rotate (P.p q) + g.shift) _
    rw [mul_add,← add_assoc,mul_left_comm (c (.inl i)) r] at hy
    exact add_right_cancel hy
  have hsb : Scaled φ.toRingHom H s ((P.back q).u 0) :=
    scaled_unrotate (g := g) (u := P.u q) m.constants
      (by rw [hi.1]; exact fun j => hF (hs j))
  obtain ⟨G,hG,hk',m'⟩ := hb'.extend hn (h.back.prefix (by omega)) g φ inj hc hc' hx hsb hH
  exact formal_middle_kernel hn h hi hk φ inj he ha hc (m.enlarge hG) m' hk'

end Ivrii.Formal
