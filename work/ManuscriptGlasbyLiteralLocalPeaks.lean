import ManuscriptGlasbyLiteralEntropyRows
import AdjacentRatio

set_option autoImplicit false
open Set Filter
open scoped Topology
open PoweredBinomialRatios
namespace ManuscriptGlasby

noncomputable def localExponent (a t : ℝ) :=
  sourceEntropy t + t*Real.log (a/(1+a))

noncomputable def localAmplitude (a ell t : ℝ) :=
  let p := a/(1+a)
  let v := p*(1-p)
  Real.sqrt ell / Real.sqrt (2*Real.pi) *
    (v^((ell-1)/2)/(Real.sqrt t*(1-t)^(ell/2)*(1-q a ell t)))

noncomputable def exponentSlope (a t : ℝ) := Real.log (a*(1-t)/((1+a)*t))
noncomputable def exponentCurvature (t : ℝ) := -1/(t*(1-t))
noncomputable def logAmplitudeSlope (a ell t : ℝ) :=
  -1/(2*t)+ell/(2*(1-t))+ell*q a ell t/((1-q a ell t)*t*(1-t))

theorem check_local_exponent (a t : ℝ) : localExponent a t = peakF a t := rfl

theorem check_local_amplitude (a ell t : ℝ) :
    localAmplitude a ell t = peakA ell a t := by
  simp only [localAmplitude,peakA,binomP,check_q]

theorem check_local_exponent_slope_eq {a t : ℝ} (ha : 0<a) (ht : 0<t) (h₁ : t<1) :
    exponentSlope a t=peakSlope a t := by
  have hp : 0<1+a := by positivity
  have hm : 0<1-t := by linarith
  rw [exponentSlope,peakSlope,Real.log_div (mul_ne_zero ha.ne' hm.ne') (mul_ne_zero hp.ne' ht.ne'),
    Real.log_mul ha.ne' hm.ne',Real.log_mul hp.ne' ht.ne',Real.log_div ha.ne' hp.ne']
  ring

theorem check_local_exponent_derivatives {a t : ℝ} (ha : 0<a) (ht : 0<t) (h₁ : t<1) :
    HasDerivAt (localExponent a) (exponentSlope a t) t ∧
      HasDerivAt (exponentSlope a) (exponentCurvature t) t := by
  constructor
  · rw [check_local_exponent_slope_eq ha ht h₁]
    exact peak_F_hasDeriv ha ht h₁
  · have hI : ∀ᶠ x : ℝ in 𝓝 t, x ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhds ht h₁
    have h : ∀ᶠ x : ℝ in 𝓝 t, exponentSlope a x = peakSlope a x :=
      hI.mono (fun _ hx => check_local_exponent_slope_eq ha hx.1 hx.2)
    exact (peak_slope_hasDeriv a ht h₁).congr_of_eventuallyEq h

theorem check_log_amplitude_derivative {a ell t : ℝ} (ha : 0<a) (he : 0<ell)
    (ht : 0<t) (hp : t<a/(1+a)) :
    HasDerivAt (fun x => Real.log (localAmplitude a ell x)) (logAmplitudeSlope a ell t) t := by
  have hI : ∀ᶠ x : ℝ in 𝓝 t, x ∈ Ioo 0 (a/(1+a)) := Ioo_mem_nhds ht hp
  have h : ∀ᶠ x : ℝ in 𝓝 t, Real.log (localAmplitude a ell x) = peakG ell a x :=
    hI.mono (fun x hx => by
      rw [check_local_amplitude]
      exact peak_log_A he ha hx.1 hx.2)
  simpa only [logAmplitudeSlope,check_q,peakGSlope] using
    (peak_G_hasDeriv he ha ht hp).congr_of_eventuallyEq h

theorem check_master_literal {a ell lo hi : ℝ} (ha : 0<a) (he : 0<ell)
    (hlo : 0<lo) (hLH : lo≤hi) (hhi : hi<a/(1+a)) :
    ∃ K≥0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      let t := (r:ℝ)/n
      t ∈ Icc lo hi →
      ∃ E : ℝ, |E|≤K/(n:ℝ)^2 ∧
        G a ell n r = localAmplitude a ell t / Real.sqrt n *
          Real.exp (ell*(n:ℝ)*localExponent a t)*(1+H a ell t/(n:ℝ)+E) := by
  simpa only [check_G,check_local_amplitude,check_local_exponent,check_H] using
    master_ratio_expansion he ha hlo hLH hhi

theorem check_adjacent_literal_log_quotient {a ell lo hi : ℝ} (ha : 0<a) (he : 0<ell)
    (hlo : 0<lo) (hLH : lo≤hi) (hhi : hi<a/(1+a)) :
    ∃ K≥0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      let t := (r:ℝ)/n
      t ∈ Icc lo hi → ((r+1:ℕ):ℝ)/n ∈ Icc lo hi →
      |Real.log (G a ell n (r+1)/G a ell n r) -
        (ell*exponentSlope a t + (ell*exponentCurvature t/2 + logAmplitudeSlope a ell t)/(n:ℝ))|
        ≤ K/(n:ℝ)^2 := by
  obtain ⟨K,hK,h⟩ := adjacent_log_expansion he ha hlo hLH hhi
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro r t ht hnext
  have hnp : 0<(n:ℝ) := by exact_mod_cast hn'
  have hi1 : hi < 1 := hhi.trans (binomP_lt_one ha)
  have hrow' : ((r+1:ℕ):ℝ) ≤ n := by
    exact (div_le_one hnp).mp (hnext.2.trans hi1.le)
  have hrow : r+1≤n := by exact_mod_cast hrow'
  have hPos := (check_finite_row_structure ha he n).2.2.1
  rw [Real.log_div (hPos _ hrow).2.ne' (hPos _ (by omega : r≤n)).2.ne',
    check_local_exponent_slope_eq ha (hlo.trans_le ht.1) (ht.2.trans_lt hi1)]
  simpa only [check_G,logAmplitudeSlope,check_q,peakGSlope,exponentCurvature,
    peakFpp,peakCorrectionSlope] using hn r ht hnext

end ManuscriptGlasby
#print axioms ManuscriptGlasby.check_local_exponent_derivatives
#print axioms ManuscriptGlasby.check_log_amplitude_derivative
#print axioms ManuscriptGlasby.check_master_literal
#print axioms ManuscriptGlasby.check_adjacent_literal_log_quotient
