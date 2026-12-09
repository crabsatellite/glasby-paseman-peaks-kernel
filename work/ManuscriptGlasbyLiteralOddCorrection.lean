import ManuscriptGlasbyLiteralLocalPeaks
import DistributionMeanConstants
import DistributionTest

set_option autoImplicit false
open Set Filter
open scoped Topology
open PoweredBinomialRatios
namespace ManuscriptGlasby

noncomputable def exponentThird (t : ℝ) := (1-2*t)/(t^2*(1-t)^2)

theorem check_exponent_third {t : ℝ} (ht : 0<t) (hu : t<1) :
    HasDerivAt exponentCurvature (exponentThird t) t :=
  peak_fpp_hasDeriv ht hu

theorem check_variance_literal {a : ℝ} (ha : 0<a) (ell : ℝ) :
    variance a ell=peakSigma2 ell a := by
  simp only [variance,peakSigma2,peakRho_formula ha,rho]

theorem check_mu_literal {a : ℝ} (ha : 0<a) (ell : ℝ) :
    mu a ell=peakMu ell a := by
  simp only [mu,peakMu,peakRho_formula ha,rho,D]

theorem check_literal_odd_coefficient {a ell : ℝ} (ha : 0<a) (z : ℝ) :
    peakOdd ell a z = logAmplitudeSlope a ell (rho a)*z +
      ell*exponentThird (rho a)*z^3/6 := by
  have hp := peakRho_pos ha
  have hu := peakRho_lt_p ha
  have hρ : peakRho a=rho a := peakRho_formula ha
  unfold peakOdd
  rw [(peak_fpp_hasDeriv hp (hu.trans (binomP_lt_one ha))).deriv,hρ]
  simp only [logAmplitudeSlope,check_q,peakGSlope]
  unfold exponentThird
  ring

/-- Equation (oddcorrection) on its literal window n^(1/30), with the central
quantity written exactly as sqrt(n) G_n(r)/(C B^(ell n)). The envelope
actually obtained here has the original Gaussian exponent itself. -/
theorem check_literal_odd_correction {a ell : ℝ} (ha : 0<a) (he : 0<ell) :
    ∃ K≥0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, let z := coord a n (r:ℤ)
    |z|≤(n:ℝ)^(1/30:ℝ) →
    |Real.sqrt n*G a ell n r/(C a ell*(B a)^(ell*(n:ℝ))) -
      Real.exp (-z^2/(2*variance a ell))*
        (1+(logAmplitudeSlope a ell (rho a)*z+ell*exponentThird (rho a)*z^3/6)/Real.sqrt n)|
      ≤ K/(n:ℝ)*(1+|z|^6)*Real.exp (-z^2/(2*variance a ell)) := by
  let l := peakRho a/2
  let u := (peakRho a+binomP a)/2
  have hρ := peakRho_pos ha
  have hp := peakRho_lt_p ha
  have hl : 0<l := half_pos hρ
  have hlρ : l<peakRho a := half_lt_self hρ
  have hρu : peakRho a<u := by dsimp [u]; linarith
  have hup : u<binomP a := by dsimp [u]; linarith
  obtain ⟨K,hK,hE⟩ := central_profile_odd_weighted ha he hl ⟨hlρ.le,hρu.le⟩ hup
  refine ⟨K,hK,?_⟩
  filter_upwards [hE,eventually_peak_window_compact hlρ hρu,eventually_ge_atTop (1:ℕ)]
    with n hE hI hn r
  dsimp only
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [check_coord ha (by omega),check_G,check_variance_literal ha]
  intro hz
  have H := hE r (hI r hz) hz
  have hProfile : profile ell a n r =
      Real.sqrt n*ratio ell a n r/(C a ell*(B a)^(ell*(n:ℝ))) := by
    unfold profile scaledPeakLead
    rw [peak_A_at_rho ha he,peakBase_formula ha]
    change _ = Real.sqrt n * ratio ell a n r /
      (C a ell * (((1+2*a)/(1+a)):ℝ)^(ell*(n:ℝ)))
    have hs : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
    rw [show C a ell=paperPeakConstant ell a from rfl]
    rw [div_mul_eq_mul_div,div_div_eq_mul_div,mul_comm (ratio ell a n r)]
  have hm : (mesh (n:ℝ))^2 = 1/(n:ℝ) := by
    have hm := mesh_sq_relation hn'
    apply (eq_div_iff hn'.ne').2
    rwa [mul_comm]
  rw [hProfile,check_literal_odd_coefficient ha,hm,mesh_sqrt hn'] at H
  unfold peakGaussian at H
  simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,one_mul] using H

end ManuscriptGlasby
#print axioms ManuscriptGlasby.check_exponent_third
#print axioms ManuscriptGlasby.check_literal_odd_coefficient
#print axioms ManuscriptGlasby.check_literal_odd_correction
