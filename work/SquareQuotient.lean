import PrefixStrict

open Finset
namespace PoweredBinomialRatios

noncomputable def fullSum (ell a : ℝ) (r : ℕ) : ℝ := rowPrefix (summand ell a r) r

theorem ratio_strict_of_denominator {ell a : ℝ} (hell : 0 < ell) (ha : 0 < a)
    {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (hd : (fullSum ell a r)^2 ≤ fullSum ell a (r-1) * fullSum ell a (r+1)) :
    ratio ell a n (r-1) * ratio ell a n (r+1) < (ratio ell a n r)^2 := by
  have h₀ : 0 < fullSum ell a (r-1) := denominator_pos hell ha
  have h₁ : 0 < fullSum ell a r := denominator_pos hell ha
  have h₂ : 0 < fullSum ell a (r+1) := denominator_pos hell ha
  change (rowPrefix (summand ell a n) (r-1) / fullSum ell a (r-1)) *
    (rowPrefix (summand ell a n) (r+1) / fullSum ell a (r+1)) <
      (rowPrefix (summand ell a n) r / fullSum ell a r)^2
  rw [div_pow, ← mul_div_mul_comm]
  refine lt_of_lt_of_le (div_lt_div_of_pos_right (binomial_prefix_strict hell ha hr hrn)
    (mul_pos h₀ h₂)) ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos h₁) hd

theorem square_summand (a : ℝ) (_ha : 0 ≤ a) (n i : ℕ) :
    summand 2 a n i = (n.choose i : ℝ)^2 * (a^2)^i := by
  change ((n.choose i : ℝ) ^ (2 : ℝ)) * a ^ ((2:ℝ)*(i:ℝ)) = _
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← Nat.cast_mul, Real.rpow_natCast, pow_mul]

theorem five_ratio_one_two (a : ℝ) (ha : 0 ≤ a) :
    ratio 2 a 5 1 = (1 + 25*(a^2))/(1+a^2) ∧
      ratio 2 a 5 2 = (1 + 25*(a^2) + 100*(a^2)^2)/(1+4*(a^2)+(a^2)^2) := by
  unfold ratio
  simp only [square_summand a ha]
  norm_num [Finset.sum_range_succ, Nat.choose]

theorem five_difference (a : ℝ) (ha : 0 ≤ a) :
    ratio 2 a 5 1 - ratio 2 a 5 2 =
      (3*a^2*(1-8*a^2-25*a^4))/((1+a^2)*(1+4*a^2+a^4)) := by
  obtain ⟨h₁,h₂⟩ := five_ratio_one_two a ha
  rw [h₁,h₂]
  have ha₁ : 0 < 1+a^2 := by positivity
  have ha₂ : 0 < 1+4*(a^2)+(a^2)^2 := by positivity
  have ha₃ : 0 < 1+4*a^2+a^4 := by positivity
  field_simp [ha₁.ne',ha₂.ne',ha₃.ne']
  ring

theorem five_tie (a : ℝ) (ha : 0 ≤ a)
    (hw : a^2 = (Real.sqrt 41-4)/25) :
    ratio 2 a 5 1 = ratio 2 a 5 2 := by
  have hs : (Real.sqrt 41)^2 = 41 := Real.sq_sqrt (by positivity)
  have hp : 1-8*a^2-25*a^4=0 := by
    rw [show a^4 = (a^2)^2 by ring, hw]
    nlinarith
  have hd := five_difference a ha
  rw [hp, mul_zero, zero_div] at hd
  exact sub_eq_zero.mp hd

#print axioms ratio_strict_of_denominator
#print axioms five_tie
end PoweredBinomialRatios
