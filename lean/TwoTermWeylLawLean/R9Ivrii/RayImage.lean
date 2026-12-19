module
public import TwoTermWeylLawLean.R9Ivrii.ArcExtension

/-! ## An incoming line with power series coordinates over the marked field -/

@[expose] public section
noncomputable section
open PowerSeries
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {K L T : Type} [Field K] [Field L] [Field T] [Algebra ℝ K]
    [Algebra (PowerSeries K) T] {E D : Subfield L} {f : E →+* T} {g : D →+* T}
    {p u : Axis n → L} {e : Axes n}

def RayImage (K : Type) [Field K] [Algebra ℝ K] [Algebra (PowerSeries K) T]
    (f : E →+* T) (e : Axes n) (p u : Axis n → L) : Prop :=
  u (e none) ≠ 0 ∧ ∃ (a : Fin n → L) (A B : Fin n → PowerSeries K),
    u = u (e none) • vector e a ∧ Generic (constantCoeff ∘ A) (constantCoeff ∘ B) ∧
    ∃ (ha : ∀ i, a i ∈ E) (hb : ∀ i, offset e p a i ∈ E),
      (∀ i, f ⟨_,ha i⟩ = algebraMap (PowerSeries K) T (A i)) ∧
      (∀ i, f ⟨_,hb i⟩ = algebraMap (PowerSeries K) T (B i))

theorem RayImage.shift (h : RayImage K f e p u) (t : L) : RayImage K f e (p + t • u) u := by
  obtain ⟨hne,a,A,B,hu,hg,ha,hb,ha',hb'⟩ := h
  have he : offset e (p + t • u) a = offset e p a := by
    rw [hu]
    funext i
    simp [offset,side,vector]
    ring
  refine ⟨hne,a,A,B,hu,hg,ha,?_⟩
  rw [he]
  exact ⟨hb,ha',hb'⟩

theorem RayImage.extend (h : RayImage K f e p u) (hg : Extends f g) : RayImage K g e p u := by
  obtain ⟨hne,a,A,B,hu,hc,ha,hb,ha',hb'⟩ := h
  exact ⟨hne,a,A,B,hu,hc,fun i => hg.le (ha i),fun i => hg.le (hb i),
    fun i => (hg.eq _ (ha i)).trans (ha' i),fun i => (hg.eq _ (hb i)).trans (hb' i)⟩

variable {M : Type} [Field M] [Algebra (PowerSeries K) M] {ψ : L →+* M} {j : T →+* M}

structure Displays (K : Type) [Field K] [Algebra (PowerSeries K) T] [Algebra (PowerSeries K) M]
    (f : E →+* T) (ψ : L →+* M) (j : T →+* M) : Prop where
  eq : ∀ x (hx : x ∈ E), ψ x = j (f ⟨x,hx⟩)
  series : ∀ s : PowerSeries K, j (algebraMap (PowerSeries K) T s) = algebraMap (PowerSeries K) M s

theorem RayImage.realizes (h : RayImage K f e p u) (hd : Displays K f ψ j) :
    Realizes K e (ψ ∘ p) (ψ ∘ u) := by
  obtain ⟨hne,a,A,B,hu,hg,ha,hb,ha',hb'⟩ := h
  have he : ψ ∘ a = algebraMap (PowerSeries K) M ∘ A := by
    funext i
    rw [Function.comp_apply,hd.eq _ (ha i),ha',hd.series]
    rfl
  refine ⟨A,B,hg,?_,ψ (u (e none)),(map_ne_zero_iff ψ ψ.injective).mpr hne,?_⟩
  · rw [← he,← map_offset]
    funext i
    rw [Function.comp_apply,hd.eq _ (hb i),hb',hd.series]
    rfl
  · rw [← he]
    funext i
    rw [Function.comp_apply,congrFun hu i,Pi.smul_apply,smul_eq_mul,map_mul,map_vector]
    rfl

theorem Displays.descend (hd : Displays K f ψ j) (h : Realizes K e (ψ ∘ p) (ψ ∘ u))
    (hp : ∀ i, p i ∈ E) {x : L} (hx : x ≠ 0) (hs : ∀ i, x * u i ∈ E) :
    RayImage K f e p u := by
  obtain ⟨A,B,hg,ho,d,hd',hu⟩ := h
  have hd0 : ψ (u (e none)) = d := by simpa [vector] using congrFun hu (e none)
  have hne : u (e none) ≠ 0 := fun he => hd' (by rw [← hd0,he,map_zero])
  obtain ⟨a,ha⟩ := normalize (isUnit_iff_ne_zero.mpr hne)
  have hm (i) : a i ∈ E := by
    have hh := E.div_mem (hs (e (some i))) (hs (e none))
    rw [congrFun ha (e (some i)),Pi.smul_apply,smul_eq_mul,vector,assemble_some,
      ← mul_assoc,mul_div_cancel_left₀ _ (mul_ne_zero hx hne)] at hh
    exact hh
  have hb (i) : offset e p a i ∈ E := E.sub_mem (hp _) (E.mul_mem (hm i) (hp _))
  have he : ψ ∘ a = algebraMap (PowerSeries K) M ∘ A := by
    funext i
    have ht := congrFun hu (e (some i))
    simp only [Function.comp_apply,congrFun ha (e (some i)),Pi.smul_apply,smul_eq_mul,
      vector,assemble_some,map_mul,hd0] at ht
    exact mul_left_cancel₀ hd' ht
  rw [← he,← map_offset] at ho
  refine ⟨hne,a,A,B,ha,hg,hm,hb,fun i => j.injective ?_,fun i => j.injective ?_⟩
  · rw [← hd.eq,hd.series]
    exact congrFun he i
  · rw [← hd.eq,hd.series]
    exact congrFun ho i

end Ivrii.Formal.NullArc
