import DistributionMean

open MeasureTheory Filter Finset
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def peakMean (ell a : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), (i:ℝ)*peakPMF ell a n i

lemma peak_prob_sum {ell a : ℝ} (ha : 0<a) (hell : 0<ell) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), peakPMF ell a n i = 1 := by
  unfold peakPMF
  rw [← Finset.sum_div,show (∑ i ∈ Finset.range (n+1), intWeight ell a n i) =
      totalWeight ell a n by
    unfold totalWeight
    apply Finset.sum_congr rfl
    intro i hi
    have H := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have H' : (i:ℤ)≤n := by exact_mod_cast H
    simp [intWeight,H']]
  exact div_self (totalWeight_pos ha hell n).ne'

lemma mean_center_identity {ell a : ℝ} (ha : 0<a) (hell : 0<ell) {n : ℕ} :
    peakTestExpectation ell a id n = mesh n*(peakMean ell a n-peakRho a*n) := by
  let c := peakRho a*(n:ℝ)
  have h (i : ℕ) : peakZ a n i = mesh n*((i:ℝ)-c) := by
    unfold peakZ centeredPoint c
    push_cast
    ring
  unfold peakTestExpectation peakMean
  simp only [id_eq]
  simp_rw [h,mul_assoc,← Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [peak_prob_sum ha hell,mul_one]


theorem peak_mean_correction {ell a : ℝ} (ha : 0<a) (hell : 0<ell) :
    Tendsto (fun n : ℕ => peakMean ell a n-peakRho a*n) atTop (𝓝 (peakMu ell a)) := by
  let D := Real.sqrt (2*Real.pi*peakSigma2 ell a)
  have hD : 0<D := by dsimp [D]; have := peakSigma2_pos ha hell; positivity
  have H := (raw_centered_mean_limit ha hell).div (normalized_total_limit ha hell) hD.ne'
  have H' : Tendsto (rawCenteredMean ell a / normalizedTotal ell a) atTop (𝓝 (peakMu ell a)) := by
    simpa only [D,mul_div_cancel_right₀ _ hD.ne'] using H
  refine H'.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn0 : 0<n := by omega
  have he := mesh_pos (show (0:ℝ)<n by exact_mod_cast hn0)
  have hE := (normalized_test_eq ha hell hn0 id).symm.trans (mean_center_identity ha hell (n := n))
  change mesh n*rawCenteredMean ell a n/normalizedTotal ell a n=
    mesh n*(peakMean ell a n-peakRho a*n) at hE
  exact mul_left_cancel₀ he.ne' (by rw [mul_div_assoc] at hE; exact hE)

noncomputable def peakVariance (ell a : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), ((i:ℝ)-peakMean ell a n)^2*peakPMF ell a n i

theorem peak_second_moment_limit {ell a : ℝ} (ha : 0<a) (hell : 0<ell) :
    Tendsto (peakTestExpectation ell a (fun x => x^2)) atTop (𝓝 (peakSigma2 ell a)) := by
  let σ := peakSigma2 ell a
  let b := 1/(2*σ)
  let D := Real.sqrt (2*Real.pi*σ)
  have hσ : 0<σ := peakSigma2_pos ha hell
  have hb : 0<b := by dsimp [b]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have h := peak_polynomial_growth_test_limit ha hell zero_le_one 2
    (f := fun x => x^2) (by fun_prop) (fun z => by
      simp only [abs_of_nonneg (sq_nonneg z),sq_abs,one_mul]
      linarith)
  have hInt : (∫ z : ℝ, z^2*peakDensity ell a z) = σ := by
    have he (z : ℝ) : z^2*peakDensity ell a z = gaussianPower b 2 z / D := by
      unfold peakDensity peakGaussian gaussianPower
      rw [← mul_div_assoc]
      congr 1
      congr 1
      congr 1
      dsimp [b,σ]
      ring
    simp_rw [he,div_eq_mul_inv,integral_mul_const]
    change gaussianIntegral b 2 * D⁻¹ = σ
    rw [(gaussian_first_even_moment_ratios hb).1]
    have h₀ : gaussianIntegral b 0 = D := by
      unfold gaussianIntegral gaussianPower D
      simp only [pow_zero,one_mul,integral_gaussian]
      congr 1
      dsimp [b]
      simp only [one_div]
      change Real.pi * (2*σ)⁻¹⁻¹ = _
      rw [inv_inv]
      ring
    rw [h₀,show 2*b=σ⁻¹ by dsimp [b]; ring,div_inv_eq_mul]
    rw [mul_comm D σ,mul_inv_cancel_right₀ hD.ne']
  simpa only [hInt] using h

lemma peak_variance_identity {ell a : ℝ} (ha : 0<a) (hell : 0<ell) {n : ℕ} (hn : 0<n) :
    peakVariance ell a n/(n:ℝ) =
      peakTestExpectation ell a (fun z => z^2) n - (peakTestExpectation ell a id n)^2 := by
  let c := peakRho a*(n:ℝ)
  let m := peakMean ell a n
  let e := mesh n
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hE : 1/(n:ℝ)=e^2 := (div_eq_iff hn'.ne').mpr (by linarith [mesh_sq_relation hn'])
  rw [mean_center_identity ha hell (n := n),div_eq_mul_one_div,hE]
  change peakVariance ell a n*e^2 = peakTestExpectation ell a (fun z => z^2) n-(e*(m-c))^2
  have hShift : (∑ i ∈ Finset.range (n+1), ((i:ℝ)-c)^2*peakPMF ell a n i) =
        peakVariance ell a n+(m-c)^2 := by
    have he (i : ℕ) : ((i:ℝ)-c)^2 * peakPMF ell a n i =
        ((i:ℝ)-m)^2 * peakPMF ell a n i +
          (2*(m-c)) * ((i:ℝ)*peakPMF ell a n i - m*peakPMF ell a n i) +
          (m-c)^2*peakPMF ell a n i := by ring
    simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [peak_prob_sum ha hell]
    change peakVariance ell a n+(2*(m-c))*(m-m*1)+(m-c)^2*1=_
    ring
  have hTest : peakTestExpectation ell a (fun z => z^2) n =
        e^2*(∑ i ∈ Finset.range (n+1), ((i:ℝ)-c)^2*peakPMF ell a n i) := by
    unfold peakTestExpectation
    simp_rw [peakZ,centeredPoint,Int.cast_natCast,mul_pow,mul_assoc]
    rw [← Finset.mul_sum]
    dsimp [c,e]
    rw [mul_comm (n:ℝ)]
  rw [hTest,hShift]
  ring

theorem peak_variance_asymptotic {ell a : ℝ} (ha : 0<a) (hell : 0<ell) :
    Tendsto (fun n : ℕ => peakVariance ell a n/(n:ℝ)) atTop (𝓝 (peakSigma2 ell a)) := by
  have he : Tendsto (fun n : ℕ => mesh n) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hC : Tendsto (peakTestExpectation ell a id) atTop (𝓝 0) := by
    have H := he.mul (peak_mean_correction ha hell)
    rw [zero_mul] at H
    refine H.congr' ?_
    filter_upwards with n
    exact (mean_center_identity ha hell (n := n)).symm
  have H := (peak_second_moment_limit ha hell).sub (hC.pow 2)
  simp only [zero_pow (by decide : 2≠0),sub_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (peak_variance_identity ha hell (show 0<n by omega)).symm

#print axioms peak_mean_correction
#print axioms peak_variance_asymptotic
end PoweredBinomialRatios
