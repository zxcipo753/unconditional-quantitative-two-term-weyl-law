module
public import TwoTermWeylLawLean.R9Ivrii.ConstantTransfer
public import TwoTermWeylLawLean.R9Ivrii.ChordFrame
import Mathlib.Tactic.Ring

/-! ## Two independent points and the parameters of their joining line -/

public section
noncomputable section
namespace Ivrii.Formal

variable {L M : Type} [Field L] [Field M]

theorem join_coordinates {K H : Subfield M} {u l v r a b : M}
    (hle : K ≤ H) (hul : u = b + l * a) (hvr : v = b + r * a)
    (hl : Transcendental K l) (hu : Transcendental (insertRoot K l) u)
    (hr : Transcendental H r) (hv : Transcendental (insertRoot H r) v)
    (hml : l ∈ H) (hmu : u ∈ H) :
    Transcendental (insertRoot (insertRoot K a) b) l ∧
      Transcendental (insertRoot H a) r ∧ b ∈ insertRoot H a := by
  have ha : Transcendental (insertRoot H r) a := by
    intro he
    have hA := he.mul (algebraic_of_mem
      ((insertRoot H r).sub_mem (root_mem H r) (le_insertRoot _ _ hml)))
    apply hv
    rw [show v = u + a * (r-l) by rw [hul,hvr]; ring]
    exact (algebraic_of_mem (le_insertRoot _ _ hmu)).add hA
  have ha' : Transcendental H a := fun he => ha (algebraic_mono (le_insertRoot _ _) he)
  have hl' := powers_extend hle ha' hl hml
  have hu' := powers_extend (insertRoot_le hle hml) ha' hu hmu
  have hs : insertRoot (insertRoot K l) a = insertRoot (insertRoot K a) l :=
    generated_order K {l} {a}
  rw [hs] at hu'
  refine ⟨fun he => two_independent hl' hu' he ?_,
    powers_extend (le_insertRoot _ _) ha hr (root_mem _ _),?_⟩
  · rw [hul]
    exact (algebraic_of_mem (root_mem _ _)).add
      (he.mul (algebraic_of_mem (le_insertRoot _ _ (root_mem _ _))))
  · rw [show b = u - l*a by rw [hul,add_sub_cancel_right]]
    exact (insertRoot H a).sub_mem (le_insertRoot _ _ hmu)
      ((insertRoot H a).mul_mem (le_insertRoot _ _ hml) (root_mem H _))

namespace RayPlane
variable [CharZero L] {R : RayPlane L} {E : Subfield L} {y : L}

theorem Ground.point (h : R.Ground E) (ht : Transcendental E y) :
    Transcendental (insertRoot R.consts y) (R.x y) := by
  have hl : R.consts ≤ E ⊓ stationary (fun _ : Unit => R.B) := le_inf h.contains inf_le_right
  exact fun ha => intercept_free h.toBase ht (algebraic_mono
    (insertRoot_le (hl.trans (le_insertRoot _ _)) (root_mem _ _)) ha)

theorem Ground.separate [CharZero M] (h : R.Ground E)
    (ht : Transcendental E y) (hy : R.D y y = 0) (hb : R.B y ≠ 0)
    {g : L →+* M} {d : Derivation ℤ M M} {H : Subfield M}
    (hg : ∀ x, d (g x) = 2 * g (R.G y x)) (hH : ∀ x ∈ H, d x = 0) :
    Transcendental H (g y) ∧ Transcendental (insertRoot H (g y)) (g (R.x y)) := by
  let T := (R.fixedField y).map g
  have he : R.consts.map g ≤ T := by
    rintro _ ⟨r,hr,rfl⟩
    exact Subfield.mem_map.mpr ⟨r,R.C_fixed y hr,rfl⟩
  have hd : DiffClosed (fun _ : Unit => d) T := by
    rintro _ _ ⟨r,hr,rfl⟩
    rw [hg]
    exact T.mul_mem (by rw [← one_add_one_eq_two]; exact T.add_mem T.one_mem T.one_mem) (Subfield.mem_map.mpr ⟨_,G_closed hy hb r hr,rfl⟩)
  have hc : ∀ z ∈ T, (∀ _ : Unit, d z = 0) → z ∈ R.consts.map g := by
    rintro _ ⟨r,hr,rfl⟩ hh
    have hz := hh ()
    rw [hg] at hz
    exact Subfield.mem_map.mpr ⟨r,(common_G hb hr).mp (g.injective
      (((mul_eq_zero.mp hz).resolve_left two_ne_zero).trans (map_zero _).symm)),rfl⟩
  have hx := image_transcendental g (h.point ht)
  rw [map_root] at hx
  exact constant_pair he hd hc (image_transcendental g (R.height_free hb)) hx
    (Subfield.mem_map.mpr ⟨_,fun _ => hy,rfl⟩)
    (Subfield.mem_map.mpr ⟨_,R.x_fixed hy,rfl⟩) (fun _ hz _ => hH _ hz)

end RayPlane
end Ivrii.Formal
