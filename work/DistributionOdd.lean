import DistributionCubic
import ExponentialTaylor
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Filter Finset
open scoped Topology
namespace PoweredBinomialRatios

theorem central_profile_odd_weighted {a ell l u : ℝ} (ha : 0 < a) (hell : 0 < ell)
    (hl : 0 < l) (hρ : peakRho a ∈ Icc l u) (hu : u < binomP a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      (r:ℝ)/n ∈ Icc l u → |peakZ a n r| ≤ radius n →
      |profile ell a n r-peakGaussian ell a (peakZ a n r)*
        (1+peakOdd ell a (peakZ a n r)*mesh n)| ≤
        C*(1+|peakZ a n r|^6)*(mesh n)^2*peakGaussian ell a (peakZ a n r) := by
  obtain ⟨C,hC,h⟩ := local_log_gaussian_bound ha hell hl hρ hu
  obtain ⟨K,hK,hKc⟩ := local_log_cubic_bound ha hell hl hρ hu
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (8*C)
  have hsmall := hlim.eventually_lt_const (show (8*C)*0 < 1 by simp)
  refine ⟨6*C^2+2*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),h,hKc,hsmall] with n hn hN hK_n hsmall'
  intro r ht hz
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by linarith
  let z := peakZ a n r
  let e := mesh n
  have he : 0<e := mesh_pos hn'
  have hr : r≤n := by
    exact_mod_cast (div_le_one hn').mp (ht.2.trans (hu.trans (binomP_lt_one ha)).le)
  have hP : 0 < profile ell a n r := div_pos (ratio_pos hell ha hr)
    (by rw [← scaledPeakLead_log ha hell hn']; positivity)
  let d := Real.log (profile ell a n r)+z^2/(2*peakSigma2 ell a)
  have hd : |d|≤C*(1+|z|^3)*e := hN r ht
  have hPoly : 1+|z|^3 ≤ (1+|z|)^3 := by
    nlinarith [abs_nonneg z,pow_nonneg (abs_nonneg z) 2]
  have hds : |d|≤1 := by
    refine hd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly hC) he.le).trans ?_)
    exact (central_grading_bound hn1 hC hz).trans hsmall'.le
  have heq : profile ell a n r=peakGaussian ell a z*Real.exp d := by
    unfold peakGaussian
    rw [← Real.exp_add,show -z^2/(2*peakSigma2 ell a)+d = Real.log (profile ell a n r) by
      dsimp [d]; ring,Real.exp_log hP]
  have hExp0 := Complex.norm_exp_sub_sum_le_norm_mul_exp (d:ℂ) 2
  have hExp1 : Complex.exp (d:ℂ)-∑ m ∈ Finset.range 2, (d:ℂ)^m/(m.factorial:ℂ) =
      ((Real.exp d-(1+d) : ℝ):ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_exp]
    push_cast
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [hExp1,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hExp0
  have hExp : |Real.exp d-(1+d)| ≤ 6*C^2*(1+|z|^6)*e^2 := by
    have h₁ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg d) hd 2)
      ((Real.exp_le_exp.mpr hds).trans Real.exp_one_lt_d9.le |>.trans (by norm_num : (2.7182818286:ℝ) ≤ 3))
      (Real.exp_pos _).le (sq_nonneg _)
    refine (hExp0.trans h₁).trans ?_
    have hz₁ : 0≤(1-|z|^3)^2 := sq_nonneg _
    have hz₂ : (1+|z|^3)^2≤2*(1+|z|^6) := by nlinarith only [hz₁]
    have hz₃ := mul_le_mul_of_nonneg_left hz₂ (show 0≤3*C^2*e^2 by positivity)
    linear_combination (norm := (ring_nf; norm_num)) hz₃
  have hh : |d-peakOdd ell a z*e| ≤ K*(1+|z|^4)*e^2 := hK_n r ht
  have h₄ : |z|^4 ≤ 1+|z|^6 := by
    by_cases hz₁ : |z|≤1
    · have H := pow_le_pow_left₀ (abs_nonneg z) hz₁ 4
      linarith [pow_nonneg (abs_nonneg z) 6]
    · have H := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hz₁)) (by decide : 4≤6)
      linarith
  have hc : |Real.exp d-(1+peakOdd ell a z*e)| ≤ (6*C^2+2*K)*(1+|z|^6)*e^2 := by
    rw [show Real.exp d-(1+peakOdd ell a z*e) =
      (Real.exp d-(1+d))+(d-peakOdd ell a z*e) by ring]
    refine ((abs_add_le _ _).trans (add_le_add hExp hh)).trans ?_
    have hh₁ : 1+|z|^4 ≤ 2*(1+|z|^6) := by linarith [pow_nonneg (abs_nonneg z) 6]
    have hh₂ := mul_le_mul_of_nonneg_left hh₁ (show 0≤K*e^2 by positivity)
    linear_combination (norm := (ring_nf; norm_num)) hh₂
  change |profile ell a n r-peakGaussian ell a z*(1+peakOdd ell a z*e)| ≤ _
  have hG : 0<peakGaussian ell a z := Real.exp_pos _
  rw [heq,← mul_sub,abs_mul,abs_of_pos hG]
  exact (mul_le_mul_of_nonneg_left hc hG.le).trans_eq (by ring)

#print axioms central_profile_odd_weighted
end PoweredBinomialRatios
