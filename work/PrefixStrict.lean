import PoweredBinomialRatios

open Finset
namespace PoweredBinomialRatios

noncomputable def rowPrefix (u : ℕ → ℝ) (r : ℕ) : ℝ := ∑ i ∈ range (r+1), u i

theorem prefix_succ (u : ℕ → ℝ) (r : ℕ) : rowPrefix u (r+1) = rowPrefix u r+u (r+1) :=
  sum_range_succ _ _

theorem prefix_strict_logConcave_at (u : ℕ → ℝ) (r : ℕ)
    (hr : 0 < r) (h₀ : 0 < u 0) (hᵣ : 0 < u r)
    (hcross : ∀ i < r, u i*u (r+1) ≤ u (i+1)*u r) :
    rowPrefix u (r-1)*rowPrefix u (r+1) < (rowPrefix u r)^2 := by
  have hs := prefix_succ u (r-1)
  rw [Nat.sub_add_cancel hr] at hs
  have hsum : rowPrefix u (r-1)*u (r+1) ≤ (rowPrefix u r-u 0)*u r := by
    have he : rowPrefix u r-u 0 = ∑ i ∈ range r, u (i+1) := by
      unfold rowPrefix
      rw [Finset.sum_range_succ']
      ring
    rw [he,rowPrefix,Nat.sub_add_cancel hr,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_le_sum (fun i hi => hcross i (Finset.mem_range.mp hi))
  have h₁ := mul_pos h₀ hᵣ
  rw [prefix_succ]
  nlinarith [show rowPrefix u r*rowPrefix u (r-1) =
    (rowPrefix u r)^2-rowPrefix u r*u r by rw [hs]; ring]

end PoweredBinomialRatios
#print axioms PoweredBinomialRatios.prefix_strict_logConcave_at

open Finset
namespace PoweredBinomialRatios

theorem row_cross {ell a : ℝ} (hell : 0 < ell) (ha : 0 < a)
    {n i r : ℕ} (hir : i ≤ r) (hrn : r < n) :
    summand ell a n i * summand ell a n (r+1) ≤
      summand ell a n (i+1) * summand ell a n r := by
  have hin : i < n := Nat.lt_of_le_of_lt hir hrn
  have hd₁ : (0:ℝ) < ((i+1 : ℕ) : ℝ) := by positivity
  have hd₂ : (0:ℝ) < ((r+1 : ℕ) : ℝ) := by positivity
  have hnum : ((n-r : ℕ) : ℝ) ≤ ((n-i : ℕ) : ℝ) := by exact_mod_cast (show n-r ≤ n-i by omega)
  have hden : ((i+1 : ℕ) : ℝ) ≤ ((r+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hir
  have hbase : ((n-r : ℕ) : ℝ) / ((r+1 : ℕ) : ℝ) ≤
      ((n-i : ℕ) : ℝ) / ((i+1 : ℕ) : ℝ) := by
    apply (div_le_div_iff₀ hd₂ hd₁).mpr
    exact mul_le_mul hnum hden hd₁.le (by positivity)
  have hratio :
      summand ell a n (r+1) / summand ell a n r ≤
      summand ell a n (i+1) / summand ell a n i := by
    rw [summand_succ_ratio ha hrn, summand_succ_ratio ha hin]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hbase ha.le) hell.le
  simpa only [mul_comm (summand ell a n (r+1)) (summand ell a n i)] using
    (div_le_div_iff₀ (summand_pos hell ha hrn.le) (summand_pos hell ha hin.le)).mp hratio

theorem binomial_prefix_strict {ell a : ℝ} (hell : 0 < ell) (ha : 0 < a)
    {n r : ℕ} (hr : 0 < r) (hrn : r < n) :
    rowPrefix (summand ell a n) (r-1) * rowPrefix (summand ell a n) (r+1) <
      (rowPrefix (summand ell a n) r)^2 := by
  apply prefix_strict_logConcave_at _ _ hr (summand_pos hell ha (Nat.zero_le _))
    (summand_pos hell ha hrn.le)
  exact fun _ hi => row_cross hell ha hi.le hrn
#print axioms binomial_prefix_strict
end PoweredBinomialRatios
