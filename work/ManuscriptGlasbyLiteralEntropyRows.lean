import ManuscriptGlasbyProofAtoms

set_option autoImplicit false
open Set Finset Filter
open scoped Topology BigOperators
open PoweredBinomialRatios
namespace ManuscriptGlasby

/-- Standalone source statement of the numerator bound used before dividing
in the argument of (globalbound), with the unrestricted entropy maximum
on the continuous interval [0,r/n]. -/
theorem check_global_numerator_bound {a ell : ℝ} (ha : 0<a) (hell : 0<ell)
    {n r : ℕ} (hn : 0<n) (hr : r≤n) :
    numerator a ell n r ≤ ((n:ℝ)+1)*Real.exp (ell*(n:ℝ)*
      sSup ((fun u => sourceEntropy u+u*Real.log a) '' Icc 0 ((r:ℝ)/n))) := by
  let t := (r:ℝ)/n
  let A := sSup (weightedEntropy a '' Icc 0 t)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 ≤ t := by positivity
  have hBdd : BddAbove (weightedEntropy a '' Icc 0 t) :=
    (isCompact_Icc.image (weightedEntropy_continuous a)).bddAbove
  have hterm (i : ℕ) (hi : i ≤ r) : summand ell a n i ≤ Real.exp (ell*(n:ℝ)*A) := by
    let u := (i:ℝ)/n
    have hu : u ∈ Icc 0 t := ⟨by positivity, div_le_div_of_nonneg_right
      (by exact_mod_cast hi) hn'.le⟩
    have hMu : weightedEntropy a u ≤ A := le_csSup hBdd ⟨u, hu, rfl⟩
    have hchoose := Real.rpow_le_rpow (by positivity : 0 ≤ (n.choose i:ℝ))
      (choose_entropy_bound hn (hi.trans hr)) hell.le
    unfold summand
    refine (mul_le_mul_of_nonneg_right hchoose (Real.rpow_nonneg ha.le _)).trans ?_
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.rpow_def_of_pos ha,
      ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he : (n:ℝ)*u = i := by dsimp [u]; field_simp
    calc
      (n:ℝ)*entropy u*ell + Real.log a*(ell*(i:ℝ)) =
          ell*(n:ℝ)*weightedEntropy a u := by
        unfold weightedEntropy
        linear_combination -(ell*Real.log a)*he
      _ ≤ ell*(n:ℝ)*A := mul_le_mul_of_nonneg_left hMu (by positivity)
  have hSum : rowPrefix (summand ell a n) r ≤ ((n:ℝ)+1)*Real.exp (ell*(n:ℝ)*A) := by
    calc
      rowPrefix (summand ell a n) r ≤ ∑ _i ∈ range (r+1), Real.exp (ell*(n:ℝ)*A) :=
        Finset.sum_le_sum fun i hi => hterm i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = ((r:ℝ)+1)*Real.exp (ell*(n:ℝ)*A) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hr)
        (Real.exp_pos _).le
  exact hSum

/-- The actual largest unpowered binomial term, not only an aggregate
lower bound for the powered denominator. -/
theorem check_denominator_largest_term (a : ℝ) (r : ℕ) :
    ∃ i≤r, (∀ j≤r, (r.choose j:ℝ)*a^j ≤ (r.choose i:ℝ)*a^i) ∧
      (1+a)^r/((r:ℝ)+1) ≤ (r.choose i:ℝ)*a^i := by
  let f (i : ℕ) := (r.choose i:ℝ)*a^i
  obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image (range (r+1)) f ⟨0,by simp⟩
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),fun j hj => hMax j (mem_range.mpr (Nat.lt_succ_of_le hj)),?_⟩
  have hsum : ∑ j ∈ range (r+1), f j = (1+a)^r := by
    rw [show (1+a)^r=(a+1)^r by rw [add_comm 1 a],add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp [f,mul_comm]
  have h := Finset.sum_le_sum (fun j hj => hMax j hj)
  rw [hsum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at h
  change (1+a)^r/((r:ℝ)+1) ≤ f i
  exact (div_le_iff₀ (by positivity : 0<((r:ℝ)+1))).2 (by simpa only [mul_comm] using h)

theorem check_denominator_polynomial_bound {a ell : ℝ} (ha : 0<a) (hell : 0<ell) (r : ℕ) :
    (1+a)^(ell*(r:ℝ))/((r:ℝ)+1)^ell ≤ numerator a ell r r :=
  denominator_polynomial_lower hell ha r

theorem check_finite_row_structure {a ell : ℝ} (ha : 0<a) (hell : 0<ell) (n : ℕ) :
    G a ell n 0 = 1 ∧ G a ell n n = 1 ∧
    (∀ i≤n, 0<numerator a ell i i ∧ 0<G a ell n i) ∧
    (∃ i≤n, G a ell n i=M a ell n) ∧
    (∀ i≤n, G a ell n i=M a ell n ↔ Maximizes a ell n i) := by
  exact ⟨ratio_zero hell ha n,ratio_diagonal hell ha n,
    fun i hi => ⟨denominator_pos hell ha,ratio_pos hell ha hi⟩,
    paperMaximum_attained ell a n,fun i hi => (paperMaximum_eq_peak_iff ell a n i hi).trans
      (check_maximizes a ell n i).symm⟩

theorem check_global_bound_including_zero_row {a ell : ℝ} (ha : 0<a) (hell : 0<ell)
    {n r : ℕ} (hr : r≤n) :
    G a ell n r ≤ ((n:ℝ)+1)*((r:ℝ)+1)^ell*Real.exp (ell*(n:ℝ)*sourceJ a ((r:ℝ)/n)) := by
  by_cases hn : n=0
  · subst n
    have he : r=0 := by omega
    subst r
    rw [(check_finite_row_structure ha hell 0).1]
    simp
  · exact check_global_bound ha hell (Nat.pos_of_ne_zero hn) hr

end ManuscriptGlasby
#print axioms ManuscriptGlasby.check_global_numerator_bound
#print axioms ManuscriptGlasby.check_denominator_largest_term
#print axioms ManuscriptGlasby.check_denominator_polynomial_bound
#print axioms ManuscriptGlasby.check_finite_row_structure
#print axioms ManuscriptGlasby.check_global_bound_including_zero_row
