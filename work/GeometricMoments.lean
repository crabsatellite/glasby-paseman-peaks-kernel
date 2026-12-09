import PoweredBinomialRatios

namespace PoweredBinomialRatios
private lemma rising_pair_choose (j : ℕ) :
    ((j:ℝ)+1)*((j:ℝ)+2) = 2*(((j+2).choose 2 : ℕ) : ℝ) := by
  have h := Nat.choose_succ_right_eq (j+2) 1
  have h' := congrArg (fun z : ℕ => (z:ℝ)) h
  rw [Nat.choose_one_right, show j+2-1=j+1 by omega] at h'
  push_cast at h'
  nlinarith

theorem geometric_rising_pair {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    (∑' j : ℕ, ((j:ℝ)+1)*((j:ℝ)+2)*q^j) = 2/(1-q)^3 := by
  have hn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hq1
  simp_rw [rising_pair_choose, mul_assoc]
  rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one 2 hn]
  ring

lemma summable_moment₂ {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (c : ℝ) :
    Summable (fun j : ℕ => (j:ℝ)*((j:ℝ)+c)*q^j) := by
  have hn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  refine (h₂.add (h₁.mul_left c)).congr fun j => ?_
  simp only [pow_one]
  ring

theorem geometric_pair_plus {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    (∑' j : ℕ, (j:ℝ)*((j:ℝ)+1)*q^j) = 2*q/(1-q)^3 := by
  rw [(summable_moment₂ hq hq1 1).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_succ, pow_succ]
  have e (j : ℕ) : ((j:ℝ)+1)*((j:ℝ)+1+1)*(q^j*q) =
      q*(((j:ℝ)+1)*((j:ℝ)+2)*q^j) := by ring
  simp_rw [e, tsum_mul_left, geometric_rising_pair hq hq1]
  ring

theorem geometric_pair_minus {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    (∑' j : ℕ, (j:ℝ)*((j:ℝ)-1)*q^j) = 2*q^2/(1-q)^3 := by
  have hs := summable_moment₂ hq hq1 (-1)
  simp only [← sub_eq_add_neg] at hs
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_succ, pow_succ, add_sub_cancel_right]
  have e (j : ℕ) : ((j:ℝ)+1)*(j:ℝ)*(q^j*q) =
      q*((j:ℝ)*((j:ℝ)+1)*q^j) := by ring
  simp_rw [e, tsum_mul_left, geometric_pair_plus hq hq1]
  ring

#print axioms geometric_pair_plus
#print axioms geometric_pair_minus
end PoweredBinomialRatios
