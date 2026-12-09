import DistributionMeanConstants
import DistributionOdd
import DistributionMoments

open Set Filter Finset Polynomial MeasureTheory
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def rawCenteredMean (ell a : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), peakZ a n i * profile ell a n i

theorem raw_centered_mean_limit {a ell : ℝ} (ha : 0<a) (hell : 0<ell) :
    Tendsto (rawCenteredMean ell a) atTop
      (𝓝 (peakMu ell a * Real.sqrt (2*Real.pi*peakSigma2 ell a))) := by
  let p := peakRho a
  let σ := peakSigma2 ell a
  let b := 1/(2*σ)
  let l := p/2
  let u := (p+binomP a)/2
  have hp : 0<p := peakRho_pos ha
  have hpp : p<binomP a := peakRho_lt_p ha
  have hp1 := hpp.trans (binomP_lt_one ha)
  have hσ : 0<σ := peakSigma2_pos ha hell
  have hb : 0<b := by dsimp [b]; positivity
  have hl : 0<l := by dsimp [l]; positivity
  have hlp : l<p := by dsimp [l]; linarith
  have hpu : p<u := by dsimp [u]; linarith
  have hu : u<binomP a := by dsimp [u]; linarith
  obtain ⟨C,hC,hC'⟩ := central_profile_odd_weighted ha hell hl ⟨hlp.le,hpu.le⟩ hu
  obtain ⟨K,hK,hK'⟩ := central_Gaussian_abs_sum_bound hb p hp hp1 7
  obtain ⟨D,hD,hD'⟩ := gaussian_window_integral_error hb X p hp hp1
  obtain ⟨E,hE,hE'⟩ := gaussian_window_integral_error hb (meanPoly ell a) p hp hp1
  have hG (z : ℝ) : peakGaussian ell a z=Real.exp (-b*z^2) := by
    unfold peakGaussian; congr 1; dsimp [b]; ring
  have h0 : (∫ z : ℝ, polynomialGaussian b X z)=0 := gaussian_integral_of_odd X (by simp)
  have hI : (∫ z : ℝ, polynomialGaussian b (meanPoly ell a) z) =
      peakMu ell a * Real.sqrt (2*Real.pi*σ) := by
    rw [meanPoly_integral ha hell]
    congr 1
    unfold gaussianIntegral gaussianPower
    simp only [pow_zero,one_mul,integral_gaussian]
    congr 1
    dsimp [b]
    simp only [one_div]
    change Real.pi * (2 * σ)⁻¹⁻¹ = _
    rw [inv_inv]
    ring
  have h1 (z : ℝ) : polynomialGaussian b X z = z*peakGaussian ell a z := by
    simp [polynomialGaussian,hG]
  have h2 (z : ℝ) : polynomialGaussian b (meanPoly ell a) z =
      z*peakGaussian ell a z*peakOdd ell a z := by
    rw [polynomialGaussian,meanPoly_eval,hG]; ring
  have hIdWeight (z : ℝ) : |id z|≤(1:ℝ)*(1+|z|^1) := by simp
  have hEvt : ∀ᶠ n : ℕ in atTop, |rawCenteredMean ell a n-peakMu ell a*Real.sqrt (2*Real.pi*σ)|≤
      (2*C*K+D)*mesh n+E/(n:ℝ)^2+4/(n:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ),hC',hK',hD',hE',
      profile_weighted_tail ha hell zero_le_one 1 1 hIdWeight,eventually_peak_window_compact hlp hpu]
      with n hn hCn hKn hDn hEn hTn hIn
    let W := centralIndices p n
    let U := (Finset.range (n+1)).filter (fun i : ℕ => radius n < |peakZ a n i|)
    let e := mesh n
    have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have he : 0<e := mesh_pos hn'
    have he1 : e≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
    have hInv : 1/(n:ℝ)=e^2 := (div_eq_iff hn'.ne').mpr (by linarith [mesh_sq_relation hn'])
    let z (i : ℕ) := peakZ a n i
    let A := ∑ i ∈ W, z i*peakGaussian ell a (z i)
    let B := e*(∑ i ∈ W, z i*peakGaussian ell a (z i)*peakOdd ell a (z i))
    let R := ∑ i ∈ W, z i*(profile ell a n i-
      peakGaussian ell a (z i)*(1+peakOdd ell a (z i)*e))
    have hA : |A|≤D*e := by
      rw [h0,sub_zero] at hDn
      simp_rw [h1] at hDn
      change |e*A|≤D/(n:ℝ)^2 at hDn
      rw [abs_mul,abs_of_pos he,div_eq_mul_one_div,← one_div_pow,hInv] at hDn
      have h₄ : (e^2)^2≤e^2 := by
        rw [← pow_mul]; exact pow_le_pow_of_le_one he.le he1 (by decide : 2≤2*2)
      have H := hDn.trans (mul_le_mul_of_nonneg_left h₄ hD)
      apply le_of_mul_le_mul_left (a := e) _ he
      exact H.trans_eq (by ring)
    have hB : |B-peakMu ell a*Real.sqrt (2*Real.pi*σ)|≤E/(n:ℝ)^2 := by
      rw [hI] at hEn
      simpa only [h2] using hEn
    have hR : |R|≤2*C*K*e := by
      dsimp only [R]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hTerm (i : ℕ) (hi : i ∈ W) : |z i*(profile ell a n i-
          peakGaussian ell a (z i)*(1+peakOdd ell a (z i)*e))| ≤
          2*C*e^2*((1+|z i|^7)*Real.exp (-b*(z i)^2)) := by
        have hz : |z i|≤radius n := (Finset.mem_filter.mp hi).2
        have hh := hCn i (hIn i hz) hz
        change |profile ell a n i-peakGaussian ell a (z i)*(1+peakOdd ell a (z i)*e)| ≤
          C*(1+|z i|^6)*e^2*peakGaussian ell a (z i) at hh
        rw [abs_mul,hG] at ⊢
        rw [hG] at hh
        refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
        have hP : |z i| *(1+|z i|^6)≤2*(1+|z i|^7) := by
          have H : |z i|≤1+|z i|^7 := by
            by_cases hw : |z i|≤1
            · linarith [pow_nonneg (abs_nonneg (z i)) 7]
            · have H := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hw)) (by decide : 1≤7)
              rw [pow_one] at H
              linarith
          nlinarith only [H,pow_nonneg (abs_nonneg (z i)) 7]
        have H := mul_le_mul_of_nonneg_left hP (show 0≤C*e^2*Real.exp (-b*(z i)^2) by positivity)
        linear_combination (norm := (ring_nf; norm_num)) H
      refine (Finset.sum_le_sum hTerm).trans ?_
      rw [← Finset.mul_sum]
      have H : e*(∑ i ∈ W, (1+|z i|^7)*Real.exp (-b*(z i)^2))≤K := hKn
      linear_combination (norm := (ring_nf; norm_num)) (2*C*e)*H
    have T : |∑ i ∈ U,z i*profile ell a n i|≤4/(n:ℝ) := by simpa using hTn
    have hSplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range (n+1))
      (p := fun i : ℕ => |z i|≤radius n) (fun i => z i*profile ell a n i)
    simp only [not_le] at hSplit
    change (∑ i ∈ W, _) + (∑ i ∈ U, _) = rawCenteredMean ell a n at hSplit
    have hSum : (∑ i ∈ W, z i*profile ell a n i)=R+A+B := by
      unfold R A B
      simp_rw [mul_sub,mul_add,mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        Finset.mul_sum]
      have H (i : ℕ) : z i * (peakGaussian ell a (z i) * (peakOdd ell a (z i) * e)) =
          e * z i * peakGaussian ell a (z i) * peakOdd ell a (z i) := by ring
      simp_rw [H]
      ring
    rw [← hSplit,hSum,show R+A+B+(∑ i ∈ U, z i*profile ell a n i) -
        peakMu ell a*Real.sqrt (2*Real.pi*σ) = ((R+A)+(B-peakMu ell a*Real.sqrt (2*Real.pi*σ)))+
        (∑ i ∈ U,z i*profile ell a n i) by ring]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hR hA)) hB)) T)).trans_eq (by dsimp [e]; ring)
  have he : Tendsto (fun n : ℕ => mesh n) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hN := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have hN' := tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun n : ℕ => (2*C*K+D)*mesh n+E/(n:ℝ)^2+4/(n:ℝ))
    (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [hEvt] with n hn
    simpa only [Real.dist_eq] using hn
  · have H := ((he.const_mul (2*C*K+D)).add ((hN.pow 2).const_mul E)).add hN'
    simpa only [mul_zero,zero_pow (by decide : 2≠0),zero_add,one_div,inv_pow,← div_eq_mul_inv] using H

#print axioms raw_centered_mean_limit
end PoweredBinomialRatios
