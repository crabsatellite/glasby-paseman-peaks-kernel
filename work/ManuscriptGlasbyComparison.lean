import ManuscriptGlasbySpec
import PaperLiteralLaws
import PaperConsequences
import SquareUnitExactPeak

/-! Acceptance tests against separately transcribed source propositions.
These are internal comparison checks, not a signed third-party receipt. -/
open Filter
open scoped BigOperators Topology
open PoweredBinomialRatios
namespace ManuscriptGlasby

theorem check_G (a l : ℝ) (n r : ℕ) : G a l n r = ratio l a n r := rfl

theorem check_M (a l : ℝ) (n : ℕ) : M a l n = paperMaximum l a n := rfl

theorem check_maximizes (a l : ℝ) (n r : ℕ) :
    Maximizes a l n r ↔ IsPeak l a n r := Iff.rfl

theorem check_cited_maximum {a l : ℝ} (ha : 0<a) (hl : 0<l) : Maximum a l := by
  have hρ := peakRho_formula ha
  have hB := peakBase_formula ha
  refine ⟨?_,?_,?_⟩
  · simpa only [check_M,leading,hB,C,D,paperPeakConstant,B] using paperMaximum_leading ha hl
  · simpa only [← check_maximizes, hρ,peakDelta] using all_peak_half_grid ha hl
  · intro n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    simpa only [citedLeading,leading,hB,scaledPeakLead,peak_A_at_rho ha hl,C,D,paperPeakConstant,B] using
      source_peak_constant ha hl hn'

theorem check_mass (a l : ℝ) (n : ℕ) (r : ℤ) : mass a l n r = peakPMF l a n r := by
  rw [paper_pmf_eq]
  rfl

theorem check_coord {a : ℝ} (ha : 0<a) {n : ℕ} (hn : 0<n) (r : ℤ) :
    coord a n r = peakZ a n r := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [coord,peakZ,centeredPoint,mesh_sqrt hn',div_eq_mul_inv,peakRho_formula ha,mul_comm]
  unfold rho
  ring

theorem check_phi {a : ℝ} (ha : 0<a) (l z : ℝ) :
    phi a l z = peakDensity l a z := by
  rw [phi,peakDensity,peakGaussian,peakSigma2,peakRho_formula ha]
  rfl

theorem check_distribution {a l : ℝ} (ha : 0<a) (hl : 0<l) : Distribution a l := by
  have hρ := peakRho_formula ha
  have hB := peakBase_formula ha
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact fun n => ⟨fun r => by rw [check_mass]; exact paper_pmf_nonneg ha hl n r,
      by simp only [check_mass]; exact paper_pmf_sum_one ha hl n⟩
  · simpa only [variance,peakSigma2,hρ,hB,← check_G,totalWeight] using total_weight_asymptotic ha hl
  · refine (paper_pmf_sup_local_clt ha hl).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [check_mass, check_coord ha hn,check_phi ha]
  · intro q hq
    rw [show (∫ z : ℝ, |z|^q*phi a l z) = ∫ z : ℝ, |z|^q*peakDensity l a z by simp only [check_phi ha]]
    refine (peak_absolute_moments ha hl hq).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [expectation,peakTestExpectation,check_mass,check_coord ha hn]
  · simpa only [mean,expectation,check_mass,peakMean,hρ,peakMu] using peak_mean_correction ha hl
  · simpa only [var,mean,expectation,check_mass,peakMean,peakVariance,variance,peakSigma2,hρ] using
      peak_variance_asymptotic ha hl

theorem check_fullsum {l p : ℝ} (hl : 0<l) (hp : 0<p) (hp' : p<1) : FullSum l p := by
  simpa only [FullSum,binomialMass,K,kappa] using powered_binomial_fullsum_expansion hp hp' hl

theorem check_q (a l t : ℝ) : q a l t = endpointQt l a t := by
  unfold q endpointQt
  rw [div_div, mul_comm (1-t) a]

theorem check_E1 (a l t : ℝ) : E1 a l t = endpointE₁ l a t := by
  simp only [E1,endpointE₁,check_q]

theorem check_H (a l t : ℝ) : H a l t = peakH l a t := by
  simp only [H,peakH, check_E1,binomP,kappa,K,terminalCorrection]
  ring

theorem check_endpoint {a l lo hi : ℝ} (ha : 0<a) (hl : 0<l)
    (hlo : 0<lo) (hI : lo≤hi) (hhi : hi<a/(1+a)) : Endpoint a l lo hi := by
  simpa only [Endpoint,check_q,check_E1,paper_powered_summand a l ha,paperRawTerm] using
    endpoint_lemma_compact hl ha hlo hI hhi

theorem check_lattice {a l : ℝ} (ha : 0<a) (hl : 0<l) : Lattice a l := by
  simpa only [Lattice,check_M,leading,check_H,peakRho_formula ha,peakBase_formula ha,peakDelta,peakSigma2]
    using paperMaximum_lattice ha hl

theorem check_square {a : ℝ} (ha : 0<a) : Square a := by
  intro n _ r hr hrn
  simp only [check_G]
  exact square_strict_logConcavity ha hr hrn

theorem check_example : ExampleRow := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := example_values
  exact ⟨h0,h1,h2,h3,h4,h5,
    fun r hr => (paper_example_maximum r hr).1, fun r hr => (paper_example_maximum r hr).2⟩

theorem check_integer_location {a l : ℕ} (ha : 1≤a) (hl : 1≤l) : IntegerLocation a l := by
  have h : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  simpa only [IntegerLocation,check_maximizes,peakRho_formula h,rho] using integer_location_three ha hl

theorem check_tie {a : ℝ} (ha : 0<a) : Tie a := by
  refine ⟨five_difference a ha.le,?_⟩
  intro hw r hr
  obtain ⟨hL,hE⟩ := five_exact_maximizers ha hw r hr
  rw [check_maximizes]
  constructor
  · intro hm
    exact hE.mp (hL.antisymm (hm.2 1 (by decide)))
  · intro he
    refine ⟨hr,?_⟩
    intro i hi
    exact ((five_exact_maximizers ha hw i hi).1).trans_eq (hE.mpr he).symm

theorem check_square_unit (n : ℕ) (hn : 2≤n) (r : ℕ) (hr : r≤n) (hne : r ≠ (n+2)/3) :
    G 1 2 n r < G 1 2 n ((n+2)/3) :=
  square_unit_exact_peak n hn r hr hne

/-- Negative control: keeping the upper limit but substituting row n in the
denominator cannot satisfy the pinned n=5, r=2 regression. -/
theorem reject_same_row_denominator :
    numerator 1 2 5 2 / numerator 1 2 5 2 ≠ G 1 2 5 2 := by
  have h := check_example.2.2.1
  rw [h]
  by_cases hz : numerator 1 2 5 2 = 0
  · simp [hz]
  · rw [div_self hz]
    norm_num

end ManuscriptGlasby
#print axioms ManuscriptGlasby.check_G
#print axioms ManuscriptGlasby.check_M
#print axioms ManuscriptGlasby.check_maximizes
#print axioms ManuscriptGlasby.check_cited_maximum
#print axioms ManuscriptGlasby.check_mass
#print axioms ManuscriptGlasby.check_distribution
#print axioms ManuscriptGlasby.check_fullsum
#print axioms ManuscriptGlasby.check_endpoint
#print axioms ManuscriptGlasby.check_lattice
#print axioms ManuscriptGlasby.check_square
#print axioms ManuscriptGlasby.check_example
#print axioms ManuscriptGlasby.check_integer_location
#print axioms ManuscriptGlasby.check_tie
#print axioms ManuscriptGlasby.check_square_unit
#print axioms ManuscriptGlasby.reject_same_row_denominator
