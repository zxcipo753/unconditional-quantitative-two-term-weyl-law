module

public import TwoTermWeylLawLean.RealQE

@[expose] public section
noncomputable section

open Set Polynomial

namespace Weyl
namespace RealQE

/-! ## Reindexing and univariate asymptotic bounds for 2D semialgebraic sets -/

theorem isSemialg_congr {k : ℕ} {S T : Set (Fin k → ℝ)}
    (hST : ∀ x, x ∈ S ↔ x ∈ T) (hS : IsSemialg S) : IsSemialg T := by
  have heq : S = T := Set.ext hST
  rwa [← heq]

theorem isSemialg_comp_reindex {k m : ℕ} (σ : Fin k → Fin m) {S : Set (Fin k → ℝ)}
    (hS : IsSemialg S) : IsSemialg {x : Fin m → ℝ | x ∘ σ ∈ S} := by
  obtain ⟨C,hC⟩ := hS
  refine ⟨C.map (MvPolynomial.rename σ),fun x₁ x₂ hs => ?_⟩
  change x₁ ∘ σ ∈ S ↔ x₂ ∘ σ ∈ S
  apply hC (x₁ ∘ σ) (x₂ ∘ σ)
  intro Q hQ
  have he := hs (MvPolynomial.rename σ Q) (List.mem_map.mpr ⟨Q,hQ,rfl⟩)
  simpa [MvPolynomial.eval_rename] using he

/-- Convert a 1-variable `MvPolynomial (Fin 1) ℝ` to a univariate `Polynomial ℝ`. -/
def toUni (c : MvR 1) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 => Polynomial.X) c

theorem eval_toUni (c : MvR 1) (U : ℝ) :
    (toUni c).eval U = MvPolynomial.eval ![U] c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [toUni]
  | add p q ihp ihq =>
    have hadd : toUni (p + q) = toUni p + toUni q := map_add _ p q
    rw [hadd,Polynomial.eval_add,ihp,ihq,map_add]
  | mul_X p i ihp =>
    have hmul : toUni (p * MvPolynomial.X i) = toUni p * toUni (MvPolynomial.X i) :=
      map_mul _ p _
    rw [hmul,Polynomial.eval_mul,ihp,map_mul]
    congr 1
    fin_cases i
    simp [toUni]

private theorem eval_splitLast_fin2 (P : MvR 2) (U y : ℝ) :
    (evalPoly ![U] (splitLast P)).eval y = MvPolynomial.eval ![U, y] P := by
  rw [eval_splitLast]
  have h : Fin.snoc ![U] y = ![U, y] := by
    funext i; fin_cases i <;> simp [Fin.snoc]
  rw [h]

private theorem poly_abs_bounds (f : Polynomial ℝ) (hf : f ≠ 0) :
    ∃ (c M U₁ : ℝ), 0 < c ∧ 1 ≤ M ∧ 2 ≤ U₁ ∧
      ∀ U : ℝ, U₁ ≤ U → c ≤ |f.eval U| ∧ |f.eval U| ≤ M * U ^ f.natDegree := by
  let d := f.natDegree
  let a := |f.leadingCoeff|
  let S := ∑ i ∈ Finset.range d, |f.coeff i|
  have ha : 0 < a := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨a / 2,S + a + 1,max 2 (2 * S / a + 1),by linarith,by linarith,le_max_left _ _,?_⟩
  intro U hU
  have hU2 : 2 ≤ U := le_trans (le_max_left _ _) hU
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hUa : 2 * S / a + 1 ≤ U := le_trans (le_max_right _ _) hU
  have hfe : f.eval U = (∑ i ∈ Finset.range d, f.coeff i * U ^ i) + f.leadingCoeff * U ^ d := by
    rw [Polynomial.eval_eq_sum_range,Finset.sum_range_succ,Polynomial.coeff_natDegree]
  have htail_upper : |∑ i ∈ Finset.range d, f.coeff i * U ^ i| ≤ S * U ^ d := by
    calc |∑ i ∈ Finset.range d, f.coeff i * U ^ i|
        ≤ ∑ i ∈ Finset.range d, |f.coeff i * U ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range d, |f.coeff i| * U ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul,abs_of_nonneg (pow_nonneg hU0 i)]
      _ ≤ ∑ i ∈ Finset.range d, |f.coeff i| * U ^ d := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i ≤ d := Nat.le_of_lt (Finset.mem_range.mp hi)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 hid) (abs_nonneg _)
      _ = S * U ^ d := (Finset.sum_mul _ _ _).symm
  have hupper : |f.eval U| ≤ (S + a + 1) * U ^ d := by
    rw [hfe]
    have hlead : |f.leadingCoeff * U ^ d| = a * U ^ d := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hU0 d)]
    have hpow1 : 0 ≤ U ^ d := pow_nonneg hU0 d
    calc |(∑ i ∈ Finset.range d, f.coeff i * U ^ i) + f.leadingCoeff * U ^ d|
        ≤ |∑ i ∈ Finset.range d, f.coeff i * U ^ i| + |f.leadingCoeff * U ^ d| := abs_add_le _ _
      _ ≤ S * U ^ d + a * U ^ d := by rw [hlead]; linarith
      _ ≤ (S + a + 1) * U ^ d := by nlinarith
  refine ⟨?_,hupper⟩
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · rw [hfe,hd0,Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,mul_one]
    change a / 2 ≤ a
    linarith
  · have htail_sub : |∑ i ∈ Finset.range d, f.coeff i * U ^ i| ≤ S * U ^ (d - 1) := by
      calc |∑ i ∈ Finset.range d, f.coeff i * U ^ i|
          ≤ ∑ i ∈ Finset.range d, |f.coeff i * U ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |f.coeff i| * U ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul,abs_of_nonneg (pow_nonneg hU0 i)]
        _ ≤ ∑ i ∈ Finset.range d, |f.coeff i| * U ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hid : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 hid) (abs_nonneg _)
        _ = S * U ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have h2S : 2 * S ≤ a * U := by
      have h1 : 2 * S / a ≤ U := by linarith
      have h2 := (div_le_iff₀ ha).mp h1
      linarith
    have hpow_eq : U ^ d = U ^ (d - 1) * U := by
      conv_lhs => rw [← Nat.sub_add_cancel hdpos,pow_succ]
    have hpow_ge1 : 1 ≤ U ^ d := one_le_pow₀ hU1
    have hhalf : S * U ^ (d - 1) ≤ (a / 2) * U ^ d := by
      rw [hpow_eq]
      have hpm : 0 ≤ U ^ (d - 1) := pow_nonneg hU0 _
      nlinarith
    have hrev : a * U ^ d - |∑ i ∈ Finset.range d, f.coeff i * U ^ i| ≤ |f.eval U| := by
      rw [hfe]
      have h1 := abs_sub_abs_le_abs_sub (f.leadingCoeff * U ^ d) (-(∑ i ∈ Finset.range d, f.coeff i * U ^ i))
      rw [sub_neg_eq_add,add_comm,abs_neg,abs_mul,abs_of_nonneg (pow_nonneg hU0 d)] at h1
      exact h1
    nlinarith

private theorem list_poly_bounds : ∀ (L : List (Polynomial ℝ)),
    ∃ (c M U₁ : ℝ) (D : ℕ), 0 < c ∧ 1 ≤ M ∧ 2 ≤ U₁ ∧
      ∀ f ∈ L, ∀ U : ℝ, U₁ ≤ U →
        (f ≠ 0 → c ≤ |f.eval U|) ∧ |f.eval U| ≤ M * U ^ D
  | [] => ⟨1,1,2,0,by norm_num,le_rfl,le_rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | f :: rest => by
    obtain ⟨cr,Mr,Ur,Dr,hcr,hMr,hUr,hrest⟩ := list_poly_bounds rest
    by_cases hf : f = 0
    · refine ⟨cr,Mr,Ur,Dr,hcr,hMr,hUr,fun g hg U hU => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hgr
      · refine ⟨fun h => (h hf).elim,?_⟩
        rw [hf,Polynomial.eval_zero,abs_zero]
        exact mul_nonneg (by linarith) (pow_nonneg (by linarith) Dr)
      · exact hrest g hgr U hU
    · obtain ⟨cf,Mf,Uf,hcf,hMf,hUf,hb⟩ := poly_abs_bounds f hf
      refine ⟨min cf cr,max Mf Mr,max Uf Ur,max f.natDegree Dr,
        lt_min hcf hcr,le_trans hMf (le_max_left _ _),le_trans hUf (le_max_left _ _),?_⟩
      intro g hg U hU
      have hU1 : 1 ≤ U := by linarith [le_trans hUf (le_max_left Uf Ur)]
      rcases List.mem_cons.mp hg with rfl | hgr
      · obtain ⟨hl,hu⟩ := hb U (le_trans (le_max_left _ _) hU)
        refine ⟨fun _ => le_trans (min_le_left _ _) hl,?_⟩
        calc |g.eval U| ≤ Mf * U ^ g.natDegree := hu
          _ ≤ max Mf Mr * U ^ max g.natDegree Dr :=
              mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hU1 (le_max_left _ _))
                (pow_nonneg (by linarith) _) (by linarith [le_trans hMf (le_max_left Mf Mr)])
      · obtain ⟨hl,hu⟩ := hrest g hgr U (le_trans (le_max_right _ _) hU)
        refine ⟨fun hgz => le_trans (min_le_right _ _) (hl hgz),?_⟩
        calc |g.eval U| ≤ Mr * U ^ Dr := hu
          _ ≤ max Mf Mr * U ^ max f.natDegree Dr :=
              mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hU1 (le_max_right _ _))
                (pow_nonneg (by linarith) _) (by linarith [le_trans hMf (le_max_left Mf Mr)])

private theorem poly_pos_root_lower {g : Polynomial ℝ} (hg : g ≠ 0) {y : ℝ}
    (hy : 0 < y) (hroot : g.eval y = 0) :
    ∃ j ≤ g.natDegree, g.coeff j ≠ 0 ∧
      min 1 (|g.coeff j| / (1 + ∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i|)) ≤ y := by
  classical
  have hex : ∃ j, j ≤ g.natDegree ∧ g.coeff j ≠ 0 :=
    ⟨g.natDegree,le_rfl,Polynomial.leadingCoeff_ne_zero.mpr hg⟩
  let j₀ := Nat.find hex
  have hj₀_spec : j₀ ≤ g.natDegree ∧ g.coeff j₀ ≠ 0 := Nat.find_spec hex
  have hj₀_min : ∀ i < j₀, g.coeff i = 0 := by
    intro i hi
    by_contra hnz
    exact Nat.find_min hex hi ⟨by omega,hnz⟩
  refine ⟨j₀,hj₀_spec.1,hj₀_spec.2,?_⟩
  by_cases hy1 : 1 ≤ y
  · exact le_trans (min_le_left _ _) hy1
  · push Not at hy1
    apply le_trans (min_le_right _ _)
    let Ssum := ∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i|
    have hSpos : 0 < 1 + Ssum := by
      have : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    rw [div_le_iff₀ hSpos]
    have hsum0 : ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * y ^ i = 0 := by
      rwa [← Polynomial.eval_eq_sum_range]
    have hmem : j₀ ∈ Finset.range (g.natDegree + 1) := Finset.mem_range.mpr (by omega)
    have hsplit : g.coeff j₀ * y ^ j₀ =
        -(∑ i ∈ (Finset.range (g.natDegree + 1)).filter (j₀ < ·), g.coeff i * y ^ i) := by
      have hdecomp : ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * y ^ i =
          g.coeff j₀ * y ^ j₀ +
            ∑ i ∈ (Finset.range (g.natDegree + 1)).filter (j₀ < ·), g.coeff i * y ^ i := by
        rw [← Finset.add_sum_erase _ _ hmem]
        congr 1
        symm
        apply Finset.sum_subset
        · intro i hi
          simp only [Finset.mem_filter,Finset.mem_range] at hi
          exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr hi.1⟩
        · intro i hi hni
          simp only [Finset.mem_erase,Finset.mem_range] at hi
          simp only [Finset.mem_filter,Finset.mem_range,not_and,not_lt] at hni
          have hlt : i < j₀ := by have := hni hi.2; omega
          rw [hj₀_min i hlt,zero_mul]
      linarith
    have hpow_pos : 0 < y ^ j₀ := pow_pos hy j₀
    have habs : |g.coeff j₀| * y ^ j₀ ≤ (1 + Ssum) * y * y ^ j₀ := by
      have h1 : |g.coeff j₀| * y ^ j₀ = |g.coeff j₀ * y ^ j₀| := by
        rw [abs_mul,abs_of_pos hpow_pos]
      rw [h1,hsplit,abs_neg]
      calc |∑ i ∈ (Finset.range (g.natDegree + 1)).filter (j₀ < ·), g.coeff i * y ^ i|
          ≤ ∑ i ∈ (Finset.range (g.natDegree + 1)).filter (j₀ < ·), |g.coeff i * y ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ (Finset.range (g.natDegree + 1)).filter (j₀ < ·),
              |g.coeff i| * (y * y ^ j₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hlt : j₀ < i := (Finset.mem_filter.mp hi).2
            rw [abs_mul,abs_of_pos (pow_pos hy i)]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have hpow_le : y ^ i ≤ y ^ (j₀ + 1) :=
              pow_le_pow_of_le_one hy.le hy1.le hlt
            simpa [pow_succ,mul_comm] using hpow_le
        _ = (∑ i ∈ (Finset.range (g.natDegree + 1)).filter (j₀ < ·), |g.coeff i|) * (y * y ^ j₀) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (1 + Ssum) * (y * y ^ j₀) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hy.le hpow_pos.le)
            have hsub : ∑ i ∈ (Finset.range (g.natDegree + 1)).filter (j₀ < ·), |g.coeff i| ≤ Ssum :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
            linarith
        _ = (1 + Ssum) * y * y ^ j₀ := by ring
    have hcancel : |g.coeff j₀| ≤ (1 + Ssum) * y := by
      nlinarith
    linarith

private theorem exists_pow_inv_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ, 1 ≤ A ∧ ((2 : ℝ) ^ A)⁻¹ ≤ δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt δ⁻¹
  refine ⟨max N 1,le_max_right _ _,?_⟩
  have h1 : δ⁻¹ < (2 : ℝ) ^ max N 1 := by
    have hlt : (max N 1 : ℝ) < (2 : ℝ) ^ max N 1 := by
      exact_mod_cast Nat.lt_two_pow_self (n := max N 1)
    have hNle : (N : ℝ) ≤ (max N 1 : ℝ) := by exact_mod_cast le_max_left N 1
    linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ max N 1 := by positivity
  rw [inv_le_comm₀ hpos hδ]
  exact h1.le

/-! ## Main 2D semialgebraic polynomial lower bound -/

/-- If `S ⊆ ℝ²` is semialgebraic, monotone in `U` for `U ≥ U₀ ≥ 2`, and every
fiber `S_U` (`U ≥ U₀`) has a strictly positive lower bound, then there is a
polynomial lower bound `y ≥ U^{-A}` uniform over all `(U, y) ∈ S` with `U ≥ U₀`. -/
theorem semialg_poly_lower {S : Set (Fin 2 → ℝ)} {U₀ : ℝ}
    (hS : IsSemialg S) (hU₀ : 2 ≤ U₀)
    (hmono : ∀ U₁ U₂ y, U₀ ≤ U₁ → U₁ ≤ U₂ → ![U₁, y] ∈ S → ![U₂, y] ∈ S)
    (hpos : ∀ U ≥ U₀, ∃ δ > 0, ∀ y, ![U, y] ∈ S → δ ≤ y) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ U ≥ U₀, ∀ y, ![U, y] ∈ S → (U ^ A)⁻¹ ≤ y := by
  -- 1. Build the infimum graph `G ⊆ ℝ²` and show it is semialgebraic.
  let G : Set (Fin 2 → ℝ) :=
    {p | U₀ ≤ p 0 ∧ 0 < p 1 ∧
      (∃ y', ![p 0, y'] ∈ S) ∧
      (∀ y', ![p 0, y'] ∈ S → p 1 ≤ y') ∧
      (∀ ε, 0 < ε → ∃ y', ![p 0, y'] ∈ S ∧ y' < p 1 + ε)}
  have hS3 : IsSemialg {q : Fin 3 → ℝ | ![q 0, q 2] ∈ S} := by
    refine isSemialg_congr (fun q => ?_) (isSemialg_comp_reindex ![0, 2] hS)
    have heq : q ∘ (![0, 2] : Fin 2 → Fin 3) = ![q 0, q 2] := by
      funext i; fin_cases i <;> rfl
    simp [heq]
  have hS4 : IsSemialg {r : Fin 4 → ℝ | ![r 0, r 3] ∈ S} := by
    refine isSemialg_congr (fun r => ?_) (isSemialg_comp_reindex ![0, 3] hS)
    have heq : r ∘ (![0, 3] : Fin 2 → Fin 4) = ![r 0, r 3] := by
      funext i; fin_cases i <;> rfl
    simp [heq]
  have hA1 : IsSemialg {p : Fin 2 → ℝ | U₀ ≤ p 0} := by
    refine isSemialg_congr (fun p => ?_) (isSemialg_le (MvPolynomial.C U₀ - MvPolynomial.X 0))
    simp
  have hA2 : IsSemialg {p : Fin 2 → ℝ | 0 < p 1} := by
    refine isSemialg_congr (fun p => ?_) (isSemialg_lt (-MvPolynomial.X 1))
    simp
  have hA3 : IsSemialg {p : Fin 2 → ℝ | ∃ y', ![p 0, y'] ∈ S} := by
    refine isSemialg_congr (fun p => ?_) (isSemialg_proj hS3)
    simp [Fin.snoc]
  have hA4 : IsSemialg {p : Fin 2 → ℝ | ∀ y', ![p 0, y'] ∈ S → p 1 ≤ y'} := by
    have hlt3 : IsSemialg {q : Fin 3 → ℝ | q 2 < q 1} := by
      refine isSemialg_congr (fun q => ?_) (isSemialg_lt (MvPolynomial.X 2 - MvPolynomial.X 1))
      simp [sub_neg]
    have hbad : IsSemialg {p : Fin 2 → ℝ | ∃ y', ![p 0, y'] ∈ S ∧ y' < p 1} := by
      refine isSemialg_congr (fun p => ?_) (isSemialg_proj (isSemialg_inter hS3 hlt3))
      simp [Fin.snoc]
    refine isSemialg_congr (fun p => ?_) (isSemialg_compl hbad)
    simp only [mem_compl_iff,mem_ofPred_eq,not_exists,not_and,not_lt]
  have hA5 : IsSemialg {p : Fin 2 → ℝ | ∀ ε, 0 < ε → ∃ y', ![p 0, y'] ∈ S ∧ y' < p 1 + ε} := by
    have hlt4 : IsSemialg {r : Fin 4 → ℝ | r 3 < r 1 + r 2} := by
      refine isSemialg_congr (fun r => ?_)
        (isSemialg_lt (MvPolynomial.X 3 - MvPolynomial.X 1 - MvPolynomial.X 2))
      simp only [mem_ofPred_eq,map_sub,MvPolynomial.eval_X]
      constructor <;> intro h <;> linarith
    have hex3 : IsSemialg {q : Fin 3 → ℝ | ∃ y', ![q 0, y'] ∈ S ∧ y' < q 1 + q 2} := by
      refine isSemialg_congr (fun q => ?_) (isSemialg_proj (isSemialg_inter hS4 hlt4))
      simp only [mem_ofPred_eq,mem_inter_iff]
      refine exists_congr fun t => ?_
      have h0 : Fin.snoc (α := fun _ => ℝ) q t (0 : Fin 4) = q 0 := by simp [Fin.snoc]
      have h1 : Fin.snoc (α := fun _ => ℝ) q t (1 : Fin 4) = q 1 := by simp [Fin.snoc]
      have h2 : Fin.snoc (α := fun _ => ℝ) q t (2 : Fin 4) = q 2 := by simp [Fin.snoc]; rfl
      have h3 : Fin.snoc (α := fun _ => ℝ) q t (3 : Fin 4) = t := by simp [Fin.snoc]
      rw [h0,h1,h2,h3]
    have hpos3 : IsSemialg {q : Fin 3 → ℝ | 0 < q 2} := by
      refine isSemialg_congr (fun q => ?_) (isSemialg_lt (-MvPolynomial.X 2))
      simp
    have hbad : IsSemialg {p : Fin 2 → ℝ | ∃ ε, 0 < ε ∧ ¬∃ y', ![p 0, y'] ∈ S ∧ y' < p 1 + ε} := by
      refine isSemialg_congr (fun p => ?_) (isSemialg_proj (isSemialg_inter hpos3 (isSemialg_compl hex3)))
      simp [Fin.snoc]
    refine isSemialg_congr (fun p => ?_) (isSemialg_compl hbad)
    simp only [mem_compl_iff,mem_ofPred_eq]
    push Not
    rfl
  have hG : IsSemialg G :=
    isSemialg_inter hA1 (isSemialg_inter hA2 (isSemialg_inter hA3 (isSemialg_inter hA4 hA5)))
  obtain ⟨C,hC⟩ := hG
  -- 2. Every point `(U, y) ∈ G` is a root of a nontrivial fiber polynomial `evalPoly ![U] (splitLast P)`.
  have hroot_G : ∀ U y : ℝ, ![U, y] ∈ G →
      ∃ P ∈ C, evalPoly ![U] (splitLast P) ≠ 0 ∧ (evalPoly ![U] (splitLast P)).eval y = 0 := by
    intro U y hUy
    by_contra hnone
    push Not at hnone
    have hloc : ∀ P ∈ C, ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t - y| < r →
        rsign ((evalPoly ![U] (splitLast P)).eval t) =
        rsign ((evalPoly ![U] (splitLast P)).eval y) := by
      intro P hP
      by_cases hnz : evalPoly ![U] (splitLast P) = 0
      · refine ⟨1,zero_lt_one,fun t _ => by simp [hnz]⟩
      · have hev : (evalPoly ![U] (splitLast P)).eval y ≠ 0 := hnone P hP hnz
        have hcont : ContinuousAt (fun t => (evalPoly ![U] (splitLast P)).eval t) y :=
          (evalPoly ![U] (splitLast P)).continuous.continuousAt
        rcases lt_or_gt_of_ne hev with hneg | hposv
        · have hopen : ∀ᶠ t in nhds y, (evalPoly ![U] (splitLast P)).eval t < 0 :=
            hcont.eventually (gt_mem_nhds hneg)
          obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hopen
          refine ⟨r,hr,fun t ht => ?_⟩
          have ht' : (evalPoly ![U] (splitLast P)).eval t < 0 := hball (by simpa [Real.dist_eq] using ht)
          rw [rsign_eq_neg.mpr ht',rsign_eq_neg.mpr hneg]
        · have hopen : ∀ᶠ t in nhds y, 0 < (evalPoly ![U] (splitLast P)).eval t :=
            hcont.eventually (lt_mem_nhds hposv)
          obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hopen
          refine ⟨r,hr,fun t ht => ?_⟩
          have ht' : 0 < (evalPoly ![U] (splitLast P)).eval t := hball (by simpa [Real.dist_eq] using ht)
          rw [rsign_eq_pos.mpr ht',rsign_eq_pos.mpr hposv]
    have hrad : ∀ L : List (MvR 2),
        (∀ P ∈ L, ∃ r : ℝ, 0 < r ∧ ∀ t, |t - y| < r →
          rsign ((evalPoly ![U] (splitLast P)).eval t) =
          rsign ((evalPoly ![U] (splitLast P)).eval y)) →
        ∃ r : ℝ, 0 < r ∧ ∀ P ∈ L, ∀ t, |t - y| < r →
          rsign ((evalPoly ![U] (splitLast P)).eval t) =
          rsign ((evalPoly ![U] (splitLast P)).eval y) := by
      intro L
      induction L with
      | nil => intro _; exact ⟨1,zero_lt_one,fun _ h => (List.not_mem_nil h).elim⟩
      | cons P rest ih =>
        intro hall
        obtain ⟨r1,hr1,h1⟩ := hall P (by simp)
        obtain ⟨r2,hr2,h2⟩ := ih fun Q hQ => hall Q (List.mem_cons_of_mem _ hQ)
        refine ⟨min r1 r2,lt_min hr1 hr2,fun Q hQ t ht => ?_⟩
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact h1 t (lt_of_lt_of_le ht (min_le_left _ _))
        · exact h2 Q hQr t (lt_of_lt_of_le ht (min_le_right _ _))
    obtain ⟨r,hr,hSame⟩ := hrad C hloc
    let t := y + r / 2
    have ht_in : ![U, t] ∈ G := by
      refine (hC ![U, y] ![U, t] ?_).mp hUy
      intro P hP
      rw [← eval_splitLast_fin2,← eval_splitLast_fin2]
      exact (hSame P hP t (by
        have : |t - y| = r / 2 := by
          have : t - y = r / 2 := by ring
          rw [this,abs_of_pos (by linarith)]
        linarith)).symm
    obtain ⟨_,_,_,_,happrox⟩ := hUy
    obtain ⟨_,_,_,hlb,_⟩ := ht_in
    obtain ⟨y',hy'S,hy'lt⟩ := happrox (r / 4) (by linarith)
    have htle : t ≤ y' := hlb y' hy'S
    dsimp only [t] at htle
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero] at hy'lt
    linarith
  -- 3. Uniform asymptotic polynomial bounds on all coefficient polynomials in `C`.
  let coeffPolys : List (Polynomial ℝ) :=
    C.flatMap fun P => (List.range ((splitLast P).natDegree + 1)).map fun j =>
      toUni ((splitLast P).coeff j)
  obtain ⟨c0,M0,U1,D0,hc0,hM0,hU1,hcb⟩ := list_poly_bounds coeffPolys
  let maxDeg : ℕ := C.foldr (fun P m => max (splitLast P).natDegree m) 0
  have hmaxDeg : ∀ P ∈ C, (splitLast P).natDegree ≤ maxDeg := by
    have haux : ∀ L : List (MvR 2), ∀ P ∈ L,
        (splitLast P).natDegree ≤ L.foldr (fun P m => max (splitLast P).natDegree m) 0 := by
      intro L
      induction L with
      | nil => intro _ h; exact (List.not_mem_nil h).elim
      | cons a rest ih =>
        intro P hP
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hP with rfl | hPr
        · exact le_max_left _ _
        · exact (ih P hPr).trans (le_max_right _ _)
    exact haux C
  let Ustar := max U₀ U1
  have hUstar_ge0 : U₀ ≤ Ustar := le_max_left _ _
  have hUstar_ge1 : U1 ≤ Ustar := le_max_right _ _
  -- Constant absorption for `U ≥ Ustar`: `c0 / (1 + (maxDeg + 1) * M0)`
  have hkappa_pos : 0 < c0 / (1 + ((maxDeg : ℝ) + 1) * M0) := by
    have : 0 < 1 + ((maxDeg : ℝ) + 1) * M0 := by positivity
    exact div_pos hc0 this
  obtain ⟨A_const,_,hA_const⟩ := exists_pow_inv_le hkappa_pos
  let A1 : ℕ := max (A_const + D0) 1
  -- Compact prefix `[U₀, Ustar]` handled in one shot by monotonicity + `hpos Ustar`!
  obtain ⟨δstar,hδstar,hSstar⟩ := hpos Ustar hUstar_ge0
  obtain ⟨A2,_,hA2⟩ := exists_pow_inv_le hδstar
  let A : ℕ := max A1 A2
  have hA_ge1 : 1 ≤ A := le_trans (le_max_right _ _) (le_max_left A1 A2)
  refine ⟨A,hA_ge1,fun U hU y hyS => ?_⟩
  have hU2 : 2 ≤ U := le_trans hU₀ hU
  have hU1_ge : 1 ≤ U := by linarith
  by_cases hUbig : Ustar ≤ U
  · -- Regime `U ≥ Ustar`: apply `hroot_G` to the infimum `y₀ := sInf S_U`!
    let S_U : Set ℝ := {y' | ![U, y'] ∈ S}
    obtain ⟨δ,hδ,hδ_lb⟩ := hpos U hU
    have hne : S_U.Nonempty := ⟨y,hyS⟩
    have hbdd : BddBelow S_U := ⟨δ,fun y' hy' => hδ_lb y' hy'⟩
    let y₀ := sInf S_U
    have hy₀_le : y₀ ≤ y := csInf_le hbdd hyS
    have hy₀_pos : 0 < y₀ := lt_of_lt_of_le hδ (le_csInf hne fun y' hy' => hδ_lb y' hy')
    have hy₀_G : ![U, y₀] ∈ G := by
      refine ⟨hU,hy₀_pos,⟨y,hyS⟩,fun y' hy' => csInf_le hbdd hy',fun ε hε => ?_⟩
      obtain ⟨y',hy'S,hy'lt⟩ := Real.lt_sInf_add_pos hne hε
      exact ⟨y',hy'S,hy'lt⟩
    obtain ⟨P,hPC,hg_nz,hg_root⟩ := hroot_G U y₀ hy₀_G
    let g := evalPoly ![U] (splitLast P)
    obtain ⟨j,hj_deg,hj_nz,hlower⟩ := poly_pos_root_lower hg_nz hy₀_pos hg_root
    have hdeg_le : g.natDegree ≤ (splitLast P).natDegree := Polynomial.natDegree_map_le
    have hj_in : j ≤ (splitLast P).natDegree := le_trans hj_deg hdeg_le
    have hfj_mem : toUni ((splitLast P).coeff j) ∈ coeffPolys := by
      simp only [coeffPolys,List.mem_flatMap,List.mem_map,List.mem_range]
      exact ⟨P,hPC,j,by omega,rfl⟩
    have hfj_eval : (toUni ((splitLast P).coeff j)).eval U = g.coeff j := by
      rw [eval_toUni,evalPoly_coeff]
    have hfj_nz : toUni ((splitLast P).coeff j) ≠ 0 := by
      intro hz; apply hj_nz; rw [← hfj_eval,hz,Polynomial.eval_zero]
    have hU_ge1 : U1 ≤ U := le_trans hUstar_ge1 hUbig
    have hnum : c0 ≤ |g.coeff j| := by
      rw [← hfj_eval]
      exact (hcb _ hfj_mem U hU_ge1).1 hfj_nz
    have hden : 1 + ∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i| ≤
        (1 + ((maxDeg : ℝ) + 1) * M0) * U ^ D0 := by
      have hterm : ∀ i ∈ Finset.range (g.natDegree + 1), |g.coeff i| ≤ M0 * U ^ D0 := by
        intro i hi
        have hi_lt : i < (splitLast P).natDegree + 1 := by
          have := Finset.mem_range.mp hi; omega
        have hfi_mem : toUni ((splitLast P).coeff i) ∈ coeffPolys := by
          simp only [coeffPolys,List.mem_flatMap,List.mem_map,List.mem_range]
          exact ⟨P,hPC,i,hi_lt,rfl⟩
        have hfi_eval : (toUni ((splitLast P).coeff i)).eval U = g.coeff i := by
          rw [eval_toUni,evalPoly_coeff]
        rw [← hfi_eval]
        exact (hcb _ hfi_mem U hU_ge1).2
      have hsum_le : ∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i| ≤
          ((g.natDegree + 1 : ℕ) : ℝ) * (M0 * U ^ D0) := by
        calc ∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i|
            ≤ ∑ _i ∈ Finset.range (g.natDegree + 1), (M0 * U ^ D0) := Finset.sum_le_sum hterm
          _ = ((g.natDegree + 1 : ℕ) : ℝ) * (M0 * U ^ D0) := by simp
      have hdeg_cast : ((g.natDegree + 1 : ℕ) : ℝ) ≤ (maxDeg : ℝ) + 1 := by
        have h1 : g.natDegree ≤ maxDeg := le_trans hdeg_le (hmaxDeg P hPC)
        exact_mod_cast Nat.add_le_add_right h1 1
      have hpow1 : 1 ≤ U ^ D0 := one_le_pow₀ hU1_ge
      have hM0_pos : 0 ≤ M0 * U ^ D0 := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have hden_pos : 0 < 1 + ∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i| := by
      have : 0 ≤ ∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hfrac : (U ^ A)⁻¹ ≤ |g.coeff j| / (1 + ∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i|) := by
      have h1 : (U ^ A_const)⁻¹ ≤ c0 / (1 + ((maxDeg : ℝ) + 1) * M0) :=
        le_trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hU2 A_const)) hA_const
      have h2 : (U ^ (A_const + D0))⁻¹ ≤
          c0 / ((1 + ((maxDeg : ℝ) + 1) * M0) * U ^ D0) := by
        rw [pow_add,mul_inv,div_mul_eq_div_div,div_eq_mul_inv (c0 / _)]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : c0 / ((1 + ((maxDeg : ℝ) + 1) * M0) * U ^ D0) ≤
          |g.coeff j| / (1 + ∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i|) := by
        exact div_le_div₀ (by linarith) hnum hden_pos hden
      have h4 : (U ^ A)⁻¹ ≤ (U ^ (A_const + D0))⁻¹ := by
        apply inv_anti₀ (by positivity)
        apply pow_le_pow_right₀ hU1_ge
        exact le_trans (le_max_left _ 1) (le_max_left A1 A2)
      exact le_trans h4 (le_trans h2 h3)
    have h1_le : (U ^ A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hU1_ge)
    exact le_trans (le_min h1_le hfrac) (le_trans hlower hy₀_le)
  · -- Regime `U₀ ≤ U < Ustar`: monotonicity pushes directly to `Ustar`!
    push Not at hUbig
    have hy_star : ![Ustar, y] ∈ S := hmono U Ustar y hU hUbig.le hyS
    have hδy : δstar ≤ y := hSstar y hy_star
    have hpow : (U ^ A)⁻¹ ≤ ((2 : ℝ) ^ A2)⁻¹ := by
      apply inv_anti₀ (by positivity)
      calc (2 : ℝ) ^ A2 ≤ U ^ A2 := pow_le_pow_left₀ (by norm_num) hU2 A2
        _ ≤ U ^ A := pow_le_pow_right₀ hU1_ge (le_max_right A1 A2)
    exact le_trans hpow (le_trans hA2 hδy)

end RealQE
end Weyl
