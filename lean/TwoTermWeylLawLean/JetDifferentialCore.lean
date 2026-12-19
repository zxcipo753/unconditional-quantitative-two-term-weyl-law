module

public import TwoTermWeylLawLean.TrialRank

@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Weyl.Jet.Infinite

section
variable {A K ι : Type} [CommRing A] [Algebra ℚ A] [_root_.Field K]
    (D : ι → Derivation ℚ A A) (e : A →+* K)

def word : List ι → A → A
  | [], x => x
  | i :: l, x => word l (D i x)

/-- The largest differential ideal inside the kernel of evaluation. -/
def flat : Ideal A where
  carrier := {x | ∀ l, e (word D l x) = 0}
  zero_mem' := by
    intro l
    induction l with
    | nil => exact map_zero e
    | cons i l ih => simpa only [word,map_zero] using ih
  add_mem' := by
    intro x y hx hy l
    induction l generalizing x y with
    | nil => rw [word,map_add,show e x = 0 from hx [],show e y = 0 from hy [],zero_add]
    | cons i l ih =>
      rw [word,map_add]
      exact ih (fun t => hx (i :: t)) (fun t => hy (i :: t))
  smul_mem' := by
    intro a x hx l
    change e (word D l (a*x)) = 0
    have add (t : List ι) (u v : A) : word D t (u+v) = word D t u + word D t v := by
      induction t generalizing u v with
      | nil => rfl
      | cons i t ih => rw [word,map_add,ih]; rfl
    induction l generalizing x a with
    | nil => rw [word,map_mul,show e x = 0 from hx [],mul_zero]
    | cons i l ih =>
      rw [word,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add,map_add,mul_comm x,
        ih a (fun t => hx (i :: t)),ih _ hx,zero_add]

theorem stable (i : ι) (x : A) (hx : x ∈ flat D e) : D i x ∈ flat D e :=
  fun l => hx (i :: l)

abbrev Core (D : ι → Derivation ℚ A A) (e : A →+* K) := A ⧸ flat D e

def proj : A →ₐ[ℚ] Core D e := Ideal.Quotient.mkₐ ℚ _

def eval : Core D e →+* K :=
  Ideal.Quotient.lift _ e fun _ hx => hx []

@[simp] theorem eval_proj (x : A) : eval D e (proj D e x) = e x := rfl

theorem proj_zero (x : A) : proj D e x = 0 ↔ x ∈ flat D e :=
  Ideal.Quotient.eq_zero_iff_mem

theorem onto : Function.Surjective (proj D e) := Ideal.Quotient.mk_surjective

def diff (i : ι) : Derivation ℚ (Core D e) (Core D e) :=
  (D i).liftOfSurjective (onto D e) (fun x h =>
    (proj_zero D e _).mpr (stable D e i x ((proj_zero D e x).mp h)))

@[simp] theorem diff_proj (i : ι) (x : A) :
    diff D e i (proj D e x) = proj D e (D i x) :=
  Derivation.liftOfSurjective_apply (onto D e) (fun x h =>
    (proj_zero D e _).mpr (stable D e i x ((proj_zero D e x).mp h))) x

theorem separated (x : Core D e)
    (h : ∀ l, eval D e (word (diff D e) l x) = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := onto D e x
  refine (proj_zero D e a).mpr fun l => ?_
  have hw (t : List ι) (a : A) : word (diff D e) t (proj D e a) = proj D e (word D t a) := by
    induction t generalizing a with
    | nil => rfl
    | cons i t ih => rw [word,diff_proj,ih]; rfl
  simpa only [hw,eval_proj] using h l

end

theorem nil_deriv_aux {A : Type} [CommRing A] [Algebra ℚ A]
    (δ : Derivation ℚ A A) (x : A) (n : ℕ) (z : A) (h : x^n*z = 0) :
    IsNilpotent (z * δ x) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero,one_mul] at h
    rw [h,zero_mul]
    exact ⟨1,pow_one _⟩
  | succ n ih =>
    have hd := congrArg δ h
    rw [map_zero,Derivation.leibniz,Derivation.leibniz_pow,Nat.succ_sub_one,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul] at hd
    have he : (↑(n+1) : ℚ) • (x^n*(z^2*δ x)) = 0 := by
      rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
      linear_combination z * hd - δ z * h
    have hi := ih (z^2*δ x) ((smul_eq_zero.mp he).resolve_left (by positivity))
    obtain ⟨m,hm⟩ := hi
    exact ⟨2*m,by rw [pow_mul,show (z * δ x)^2 = z^2*δ x*δ x by ring,hm]⟩

section
variable {A K ι : Type} [CommRing A] [Algebra ℚ A] [_root_.Field K]
    (D : ι → Derivation ℚ A A) (e : A →+* K)

theorem reduced (x : Core D e) (hx : IsNilpotent x) : x = 0 := by
  apply separated
  intro l
  induction l generalizing x with
  | nil => exact (hx.map (eval D e)).eq_zero
  | cons i l ih =>
    obtain ⟨n,hn⟩ := hx
    exact ih _ (by simpa using nil_deriv_aux (diff D e i) x n 1 (by simp [hn]))

theorem word_zero (l : List ι) (x y : Core D e) (h : x*y = 0) :
    word (diff D e) l x * y = 0 := by
  induction l generalizing x with
  | nil => exact h
  | cons i l ih =>
    apply ih
    apply reduced
    have hd := congrArg (diff D e i) h
    rw [map_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hd
    refine ⟨2,?_⟩
    linear_combination (diff D e i x*y)*hd - (diff D e i x*diff D e i y)*h

theorem core_domain : IsDomain (Core D e) := by
  have : Nontrivial (Core D e) := (eval D e).domain_nontrivial
  have : NoZeroDivisors (Core D e) := by
    constructor
    intro x y h
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    obtain ⟨l,hl⟩ := not_forall.mp (mt (separated D e x) hx)
    apply separated
    intro k
    have hh := word_zero D e k y _ ((mul_comm _ _).trans (word_zero D e l x y h))
    exact (mul_eq_zero.mp ((map_mul (eval D e) _ _).symm.trans (by rw [hh,map_zero]))).resolve_right hl
  exact NoZeroDivisors.to_isDomain _

end

end Weyl.Jet.Infinite
