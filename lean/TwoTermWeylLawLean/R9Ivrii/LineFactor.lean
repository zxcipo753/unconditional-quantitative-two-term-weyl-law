module
public import TwoTermWeylLawLean.R9Ivrii.ResidualTransverse

/-! ## A marked minimal polynomial divides every lifted line equation -/

public section
noncomputable section
open Polynomial
namespace Ivrii.Formal.NullArc

variable {n : ℕ} {I S U T : Type} [CommRing S] [CommRing U] [CommRing T]
    [Algebra ℝ S] [Algebra ℝ U]

theorem match_restrictions {f : S →+* T} {g : U →+* T} {x v : I → S} {y w : I → U}
    (hr : ∀ r, f (algebraMap ℝ S r) = g (algebraMap ℝ U r))
    (hx : ∀ i, f (x i) = g (y i)) (hv : ∀ i, f (v i) = g (w i))
    (P : MvPolynomial I ℝ) :
    (restrict x v P).map f = (restrict y w P).map g := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [restrict_C,restrict_C,map_C,map_C,hr]
  | add p q hp hq => rw [_root_.map_add,_root_.map_add,Polynomial.map_add,Polynomial.map_add,hp,hq]
  | mul_X p i hp =>
    rw [_root_.map_mul,_root_.map_mul,Polynomial.map_mul,Polynomial.map_mul,hp,restrict_X,
      restrict_X,Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      map_X,map_X,map_C,map_C,map_C,map_C,hx,hv]

theorem restrict_map {f : S →+* U} {x v : I → S}
    (hr : ∀ r, f (algebraMap ℝ S r) = algebraMap ℝ U r)
    (P : MvPolynomial I ℝ) :
    (restrict x v P).map f = restrict (f ∘ x) (f ∘ v) P := by
  simpa only [Polynomial.map_id] using
    match_restrictions (x := x) (v := v) (y := f ∘ x) (w := f ∘ v) (f := f)
      (g := RingHom.id U) hr (fun _ => rfl) (fun _ => rfl) P

variable {L : Type} [Field L] [Algebra ℝ L] {E : Subfield L}
    {e : Axes n} {q : Axis n → L} {u : Fin n → L} {A B : Fin n → S}
    {f : E →+* T} {g : S →+* T}

theorem line_factor (hr : ∀ r, algebraMap ℝ L r ∈ E)
    (hm : ∀ i, u i ∈ E) (hb : ∀ i, offset e q u i ∈ E)
    (hf : ∀ r, f ⟨_,hr r⟩ = g (algebraMap ℝ S r))
    (ha : ∀ i, f ⟨_,hm i⟩ = g (A i)) (hc : ∀ i, f ⟨_,hb i⟩ = g (B i))
    {P : MvPolynomial (Axis n) ℝ} (hp : MvPolynomial.aeval q P = 0) :
    (minpoly E (q (e none))).map f ∣ (restrict (foot e B) (vector e A) P).map g := by
  let _ : Algebra ℝ E := ((algebraMap ℝ L).codRestrict E hr).toAlgebra
  let a : Fin n → E := fun i => ⟨_,hm i⟩
  let b : Fin n → E := fun i => ⟨_,hb i⟩
  have ht : Polynomial.aeval (q (e none)) (restrict (foot e b) (vector e a) P) = 0 := by
    have hq (i) : algebraMap E L (foot e b i) + q (e none) * algebraMap E L (vector e a i) = q i := by
      rw [map_foot,map_vector]
      exact congrFun (on_line e q u) i
    rw [Polynomial.aeval_def,restrict_eval (f := algebraMap E L) (fun _ => rfl) hq,hp]
  have hx (i) : f (foot e b i) = g (foot e B i) := by
    rw [map_foot,map_foot,show f ∘ b = g ∘ B from funext hc]
  have hv (i) : f (vector e a i) = g (vector e A i) := by
    rw [map_vector,map_vector,show f ∘ a = g ∘ A from funext ha]
  rw [← match_restrictions (f := f) (g := g) hf hx hv]
  exact Polynomial.map_dvd f (minpoly.dvd _ _ ht)

end Ivrii.Formal.NullArc
