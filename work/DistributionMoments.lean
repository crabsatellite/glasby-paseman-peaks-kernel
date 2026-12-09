import DistributionTest

open Set Finset MeasureTheory Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def peakTestExpectation (ell a : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), f (peakZ a n i)*peakPMF ell a n i

lemma normalized_test_eq {a ell : ℝ} (ha : 0<a) (hell : 0<ell) {n : ℕ} (hn : 0<n) (f : ℝ→ℝ) :
    peakTestExpectation ell a f n = normalizedTest ell a f n/normalizedTotal ell a n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hA := peak_A_pos hell ha (peakRho_pos ha) (peakRho_lt_p ha)
  have hB : 0<peakBase a^(ell*(n:ℝ)) := by unfold peakBase; positivity
  have hL : 0<scaledPeakLead ell a n := by rw [← scaledPeakLead_log ha hell hn']; positivity
  have hT := totalWeight_pos ha hell n
  have hE := mesh_pos hn'
  unfold peakTestExpectation peakPMF
  have hi (i : ℕ) (hi : i ∈ range (n+1)) : intWeight ell a n i = ratio ell a n i := by
    unfold intWeight
    have H := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have H' : (i:ℤ) ≤ (n:ℤ) := by exact_mod_cast H
    simp [H']
  calc
    _ = (∑ i ∈ range (n+1), f (peakZ a n i)*ratio ell a n i)/totalWeight ell a n := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i hi' => by rw [hi i hi',mul_div_assoc])
    _ = _ := by
      unfold normalizedTest normalizedTotal profile totalWeight
      simp_rw [← mul_div_assoc,← Finset.sum_div]
      field_simp [hE.ne',hL.ne',hA.ne',hB.ne', show (∑ r ∈ range (n+1), ratio ell a n r) ≠ 0 from hT.ne']

theorem peak_polynomial_growth_test_limit {a ell M : ℝ} (ha : 0<a) (hell : 0<ell)
    (hM : 0≤M) (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (hF : ∀ z, |f z|≤M*(1+|z|^k)) :
    Tendsto (peakTestExpectation ell a f) atTop (𝓝 (∫ z, f z*peakDensity ell a z)) := by
  let D := Real.sqrt (2*Real.pi*peakSigma2 ell a)
  have hD : 0<D := by dsimp [D]; have := peakSigma2_pos ha hell; positivity
  have h := (normalized_test_limit ha hell hM k hf hF).div (normalized_total_limit ha hell) hD.ne'
  have he : (∫ z, f z*peakDensity ell a z)=(∫ z, f z*peakGaussian ell a z)/D := by
    unfold peakDensity
    simp_rw [← mul_div_assoc,div_eq_mul_inv,integral_mul_const]
    rfl
  rw [he]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (normalized_test_eq ha hell (show 0<n by omega) f).symm

theorem peak_bounded_continuous_law_limit {a ell M : ℝ} (ha : 0<a) (hell : 0<ell)
    (hM : 0≤M) {f : ℝ → ℝ} (hf : Continuous f) (hF : ∀ z, |f z|≤M) :
    Tendsto (peakTestExpectation ell a f) atTop (𝓝 (∫ z, f z*peakDensity ell a z)) := by
  apply peak_polynomial_growth_test_limit ha hell hM 0 hf
  intro z
  refine (hF z).trans ?_
  simp only [pow_zero]
  linarith

theorem peak_absolute_moments {a ell q : ℝ} (ha : 0<a) (hell : 0<ell) (hq : 0<q) :
    Tendsto (peakTestExpectation ell a (fun z => |z|^q)) atTop
      (𝓝 (∫ z : ℝ, |z|^q*peakDensity ell a z)) := by
  obtain ⟨k,hk⟩ := exists_nat_ge q
  have hc : Continuous (fun z : ℝ => |z|^q) := continuous_abs.rpow_const (fun _ => Or.inr hq.le)
  apply peak_polynomial_growth_test_limit ha hell (show (0:ℝ)≤1 by norm_num) k hc
  intro z
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _),one_mul]
  by_cases h : |z|≤1
  · exact (Real.rpow_le_one (abs_nonneg z) h hq.le).trans
      (le_add_of_nonneg_right (pow_nonneg (abs_nonneg z) _))
  · have H := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hk
    rw [Real.rpow_natCast] at H
    exact H.trans (le_add_of_nonneg_left zero_le_one)

#print axioms peak_bounded_continuous_law_limit
#print axioms peak_absolute_moments
end PoweredBinomialRatios
