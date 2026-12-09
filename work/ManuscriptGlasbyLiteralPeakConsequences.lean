import ManuscriptGlasbyLiteralOddCorrection
import PeakHalfGrid

set_option autoImplicit false
open Set Filter Finset
open scoped Topology BigOperators
open PoweredBinomialRatios
namespace ManuscriptGlasby
open Classical

theorem logAmplitudeSlope_transport (a ell t : ℝ) :
    logAmplitudeSlope a ell t=peakGSlope ell a t := by
  simp only [logAmplitudeSlope,check_q,peakGSlope]

theorem check_delta_from_derivative {a ell : ℝ} (ha : 0<a) (he : 0<ell) :
    variance a ell * logAmplitudeSlope a ell (rho a)=delta a ell := by
  simpa only [← check_variance_literal ha,← peakRho_formula ha,← logAmplitudeSlope_transport,
    peakDelta,rho,delta,D] using peak_delta_formula ha he

/-- Equation (localratio) with the actual log of a quotient and the
manuscript's derivative expression, uniformly on a bounded shift. -/
theorem check_literal_bounded_shift_ratio {a ell lo hi R : ℝ} (ha : 0<a) (he : 0<ell)
    (hlo : 0<lo) (hρ : rho a∈Icc lo hi) (hhi : hi<a/(1+a)) (hR : 0≤R) :
    ∃ K≥0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ((r:ℝ)/n)∈Icc lo hi →
      (((r+1:ℕ):ℝ)/n)∈Icc lo hi →
      let s := (r:ℝ)-rho a*n
      |s|≤R →
      |Real.log (G a ell n (r+1)/G a ell n r) -
        (-(s+1/2-variance a ell*logAmplitudeSlope a ell (rho a))/(variance a ell*(n:ℝ)))|
          ≤K/(n:ℝ)^2 := by
  have hρ' : peakRho a∈Icc lo hi := by rwa [peakRho_formula ha]
  obtain ⟨K,hK,h⟩ := local_adjacent_bounded_shift ha he hlo hρ' hhi hR
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro r hr hnext s hR'
  have hnp : (0:ℝ)<n := by exact_mod_cast hn'
  have hrow' : ((r+1:ℕ):ℝ)≤n :=
    (div_le_one hnp).mp (hnext.2.trans (hhi.trans (binomP_lt_one ha)).le)
  have hrow : r+1≤n := by exact_mod_cast hrow'
  have hPos := (check_finite_row_structure ha he n).2.2.1
  rw [Real.log_div (hPos _ hrow).2.ne' (hPos _ (by omega : r≤n)).2.ne',
    check_delta_from_derivative ha he,check_variance_literal ha]
  have hδ : peakDelta ell a=delta a ell := by simp only [peakDelta,delta,D,peakRho_formula ha,rho]
  simpa only [s,check_G,peakRho_formula ha,hδ] using
    hn r hr hnext (by simpa only [s,peakRho_formula ha] using hR')

/-- Equation (meanshiftcalculation): its displayed two-term scalar
coefficient is the observed offset of the literal integer-row law. -/
theorem check_literal_mean_shift {a ell : ℝ} (ha : 0<a) (he : 0<ell) :
    let c := variance a ell*logAmplitudeSlope a ell (rho a)+
      ell*exponentThird (rho a)*(variance a ell)^2/2
    c=mu a ell ∧ Tendsto (fun n : ℕ => mean a ell n-rho a*n) atTop (𝓝 c) := by
  let c := variance a ell*logAmplitudeSlope a ell (rho a)+
    ell*exponentThird (rho a)*(variance a ell)^2/2
  have hthird := (check_exponent_third (peakRho_pos ha)
    ((peakRho_lt_p ha).trans (binomP_lt_one ha))).deriv
  change deriv peakFpp (peakRho a)=exponentThird (peakRho a) at hthird
  have hc : c=mu a ell := by
    have h := peak_mean_coefficient ha he
    rw [hthird,peakRho_formula ha] at h
    simpa only [c,check_variance_literal ha,logAmplitudeSlope_transport,check_mu_literal ha] using h
  refine ⟨hc,?_⟩
  change Tendsto (fun n : ℕ => mean a ell n-rho a*n) atTop (𝓝 c)
  rw [hc]
  exact (check_distribution ha he).2.2.2.2.1

/-- Literal total contribution over any fixed closed off-peak portion of
the row. The extra counting factor is made explicit. -/
theorem check_closed_off_peak_total {a ell : ℝ} (ha : 0<a) (he : 0<ell) {F : Set ℝ}
    (hF : IsClosed F) (hI : F⊆Icc 0 1) (hne : rho a∉F) :
    ∃ c>0, ∀ n : ℕ, 0<n →
      (∑ r ∈ (Finset.range (n+1)).filter (fun (r : ℕ) => (r:ℝ)/n∈F), G a ell n r)
        ≤ ((n:ℝ)+1)*(((n:ℝ)+1)*((n:ℝ)+1)^ell*(B a)^(ell*(n:ℝ))*Real.exp (-c*(n:ℝ))) := by
  classical
  obtain ⟨c,hc,h⟩ := check_closed_off_peak ha he hF hI hne
  refine ⟨c,hc,fun n hn => ?_⟩
  let I := (Finset.range (n+1)).filter (fun (r : ℕ) => (r:ℝ)/n∈F)
  let b := ((n:ℝ)+1)*((n:ℝ)+1)^ell*(B a)^(ell*(n:ℝ))*Real.exp (-c*(n:ℝ))
  have hb : 0≤b := by unfold b B; positivity
  calc
    (∑ r ∈ I, G a ell n r) ≤ ∑ _r ∈ I, b := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hr,hFr⟩ := Finset.mem_filter.mp hr
      have hnr : r≤n := by have := Finset.mem_range.mp hr; omega
      apply (h n r hn hnr hFr).trans
      have e : (r:ℝ)+1 ≤ (n:ℝ)+1 := by
        have er : (r:ℝ)≤(n:ℝ) := by exact_mod_cast hnr
        linarith
      have e' := Real.rpow_le_rpow (by positivity) e he.le
      dsimp [b]
      have hnB : 0≤(B a)^(ell*(n:ℝ)) := by unfold B; positivity
      gcongr
    _ = (I.card:ℝ)*b := by simp
    _ ≤ ((n:ℝ)+1)*b := by
      apply mul_le_mul_of_nonneg_right _ hb
      have hz := Finset.card_filter_le (s := Finset.range (n+1)) (fun (r : ℕ) => (r:ℝ)/n∈F)
      rw [Finset.card_range] at hz
      exact_mod_cast (show I.card≤n+1 from hz)

end ManuscriptGlasby
#print axioms ManuscriptGlasby.check_delta_from_derivative
#print axioms ManuscriptGlasby.check_literal_bounded_shift_ratio
#print axioms ManuscriptGlasby.check_literal_mean_shift
#print axioms ManuscriptGlasby.check_closed_off_peak_total
