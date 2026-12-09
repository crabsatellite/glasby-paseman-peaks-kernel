import DistributionCubic
import FullSumPolynomials

open Polynomial MeasureTheory
namespace PoweredBinomialRatios

noncomputable def peakMu (ell a : ℝ) :=
  peakRho a*(ell-1)/(2*ell)+1/((1+a)^ell-1)

theorem peak_fpp_hasDeriv {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    HasDerivAt peakFpp ((1-2*t)/(t^2*(1-t)^2)) t := by
  have h := (hasDerivAt_const t (-1:ℝ)).div
    ((hasDerivAt_id t).mul ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)))
    (mul_ne_zero ht.ne' (sub_ne_zero.mpr ht1.ne'))
  convert h using 1
  simp only [id_eq,Pi.mul_apply,Pi.sub_apply]
  field_simp [ht.ne', (sub_ne_zero.mpr ht1.ne')]
  ring

theorem peak_mean_coefficient {a ell : ℝ} (ha : 0<a) (hell : 0<ell) :
    peakSigma2 ell a * peakGSlope ell a (peakRho a) +
      ell * deriv peakFpp (peakRho a) * (peakSigma2 ell a)^2/2 = peakMu ell a := by
  have h := peakRho_pos ha
  have h1 := (peakRho_lt_p ha).trans (binomP_lt_one ha)
  rw [peak_delta_formula ha hell,(peak_fpp_hasDeriv h h1).deriv]
  unfold peakSigma2 peakDelta peakMu
  field_simp [h.ne', (sub_ne_zero.mpr h1.ne'), hell.ne']
  ring

noncomputable def meanPoly (ell a : ℝ) : ℝ[X] :=
  Polynomial.C (peakGSlope ell a (peakRho a))*X^2+
    Polynomial.C (ell*deriv peakFpp (peakRho a)/6)*X^4

theorem meanPoly_eval (ell a z : ℝ) : (meanPoly ell a).eval z = z*peakOdd ell a z := by
  simp [meanPoly,peakOdd]
  ring

theorem meanPoly_integral {a ell : ℝ} (ha : 0<a) (hell : 0<ell) :
    let b := 1/(2*peakSigma2 ell a)
    (∫ z : ℝ, polynomialGaussian b (meanPoly ell a) z) =
      peakMu ell a * gaussianIntegral b 0 := by
  dsimp only
  let b := 1/(2*peakSigma2 ell a)
  let A := peakGSlope ell a (peakRho a)
  let B := ell*deriv peakFpp (peakRho a)/6
  have hσ := peakSigma2_pos ha hell
  have hb : 0<b := by dsimp [b]; positivity
  have he (z : ℝ) : polynomialGaussian b (meanPoly ell a) z =
      A*gaussianPower b 2 z+B*gaussianPower b 4 z := by
    simp only [polynomialGaussian,meanPoly,eval_add,eval_mul,eval_C,eval_pow,eval_X,gaussianPower]
    dsimp [A,B]
    ring
  change (∫ z : ℝ, polynomialGaussian b (meanPoly ell a) z) = _
  simp_rw [he]
  rw [integral_add ((gaussianPower_integrable hb 2).const_mul A)
    ((gaussianPower_integrable hb 4).const_mul B)]
  simp only [integral_const_mul]
  change A*gaussianIntegral b 2+B*gaussianIntegral b 4 = _
  obtain ⟨h₂,h₄,_⟩ := gaussian_first_even_moment_ratios hb
  have hbσ : 2*b = (peakSigma2 ell a)⁻¹ := by dsimp [b]; ring
  rw [h₂,h₄,hbσ,div_inv_eq_mul,inv_pow,div_inv_eq_mul]
  have hC := peak_mean_coefficient ha hell
  dsimp [A,B]
  linear_combination (norm := ring) gaussianIntegral b 0 * hC

#print axioms peak_mean_coefficient
#print axioms meanPoly_integral
end PoweredBinomialRatios
