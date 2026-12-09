import ManuscriptGlasbyProofAtoms
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Literal law and native weak convergence for the assertion in the proof of
Theorem (distribution), between equations (profile) and (oddcorrection). -/
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology BoundedContinuousFunction ENNReal

namespace ManuscriptGlasby

theorem mass_on_row (a l : ℝ) (n i : ℕ) (hi : i ≤ n) :
    mass a l n i = G a l n i / T a l n := by
  have hi' : (i : ℤ) ≤ n := by exact_mod_cast hi
  simp [mass, hi']

theorem finite_mass_sum_one {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), mass a l n i) = 1 := by
  calc
    _ = ∑ i ∈ Finset.range (n+1), G a l n i / T a l n :=
      Finset.sum_congr rfl (fun i hi => mass_on_row a l n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ = T a l n / T a l n := (Finset.sum_div ..).symm
    _ = 1 := div_self (PoweredBinomialRatios.totalWeight_pos ha hl n).ne'

/-- The row law of R_n on the full integer carrier, not a surrogate Gaussian discretization. -/
noncomputable def rowMeasure (a l : ℝ) (n : ℕ) : Measure ℤ :=
  ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (mass a l n i) • Measure.dirac (i : ℤ)

/-- The law after the exact centering and scaling in Theorem (distribution). -/
noncomputable def centeredMeasure (a l : ℝ) (n : ℕ) : Measure ℝ :=
  ∑ i ∈ Finset.range (n+1), ENNReal.ofReal (mass a l n i) • Measure.dirac (coord a n i)

theorem centeredMeasure_map (a l : ℝ) (n : ℕ) :
    centeredMeasure a l n = Measure.map (coord a n) (rowMeasure a l n) := by
  have hm : Measurable (coord a n) := Measurable.of_discrete
  unfold centeredMeasure rowMeasure
  simp_rw [← Measure.mapₗ_apply_of_measurable hm]
  rw [map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hm, Measure.map_smul, Measure.map_dirac]

theorem rowMeasure_singleton (a l : ℝ) (n : ℕ) (r : ℤ) :
    rowMeasure a l n {r} = ENNReal.ofReal (mass a l n r) := by
  classical
  rw [rowMeasure, Measure.finsetSum_apply]
  by_cases h : 0 ≤ r ∧ r ≤ n
  · have hin : r.toNat ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have hcast : (r.toNat : ℤ) = r := by omega
    rw [Finset.sum_eq_single_of_mem r.toNat hin]
    · simp [hcast, Measure.smul_apply]
    · intro i _ hi
      have hn : (i:ℤ) ≠ r := by omega
      simp [Measure.smul_apply, hn]
  · rw [mass, if_neg h, ENNReal.ofReal_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hin := Finset.mem_range.mp hi
    have hn : (i:ℤ) ≠ r := by omega
    simp [Measure.smul_apply, hn]

theorem centeredMeasure_probability {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (n : ℕ) :
    IsProbabilityMeasure (centeredMeasure a l n) where
  measure_univ := by
    rw [centeredMeasure, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i : ℕ => mass a l n (i:ℤ))
      (fun i _ => (check_distribution ha hl).1 n |>.1 (i:ℤ)), finite_mass_sum_one ha hl]
    simp

noncomputable def centeredLaw {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (n : ℕ) :
    ProbabilityMeasure ℝ := ⟨centeredMeasure a l n, centeredMeasure_probability ha hl n⟩

theorem centeredMeasure_integral {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (n : ℕ)
    (f : ℝ →ᵇ ℝ) :
    (∫ z, f z ∂centeredMeasure a l n) = expectation a l n (fun r => f (coord a n r)) := by
  rw [centeredMeasure, integral_finsetSum_measure]
  · unfold expectation
    apply Finset.sum_congr rfl
    intro i _
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      ((check_distribution ha hl).1 n |>.1 (i:ℤ)), smul_eq_mul]
    exact mul_comm _ _
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma variance_pos {a l : ℝ} (ha : 0 < a) (hl : 0 < l) : 0 < variance a l := by
  simpa only [variance, PoweredBinomialRatios.peakSigma2, PoweredBinomialRatios.peakRho_formula ha]
    using PoweredBinomialRatios.peakSigma2_pos ha hl

noncomputable def normalLaw (a l : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (Real.toNNReal (variance a l)), inferInstance⟩

theorem normalLaw_integral {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (f : ℝ →ᵇ ℝ) :
    (∫ z, f z ∂(normalLaw a l : Measure ℝ)) = ∫ z, f z * phi a l z := by
  have hv := variance_pos ha hl
  have hV : Real.toNNReal (variance a l) ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr hv)
  change (∫ z, f z ∂gaussianReal 0 (Real.toNNReal (variance a l))) = _
  rw [integral_gaussianReal_eq_integral_smul hV]
  congr 1
  funext z
  rw [gaussianPDFReal, Real.coe_toNNReal _ hv.le]
  unfold phi
  simp only [sub_zero, smul_eq_mul]
  ring

/-- In Mathlib's weak topology on probability measures, the exact
source-centered row law converges to N(0, σ²). -/
theorem check_weak_normal_law {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    Tendsto (centeredLaw ha hl) atTop (𝓝 (normalLaw a l)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [centeredLaw, ProbabilityMeasure.coe_mk, centeredMeasure_integral ha hl, normalLaw_integral ha hl]
  rw [show (∫ z, f z * phi a l z) = ∫ z, f z * PoweredBinomialRatios.peakDensity l a z by
    simp only [check_phi ha]]
  refine (PoweredBinomialRatios.peak_bounded_continuous_law_limit ha hl (norm_nonneg f)
    f.continuous (fun z => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm z)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [expectation, PoweredBinomialRatios.peakTestExpectation, check_mass, check_coord ha hn]

/-- Both literal formulae for J, including equality of the two formulae at p. -/
theorem check_rate_pieces {a t : ℝ} (ha : 0 < a) :
    (0 ≤ t → t ≤ a/(1+a) → sourceJ a t =
      sourceEntropy t + t*Real.log (a/(1+a))) ∧
    (a/(1+a) ≤ t → t ≤ 1 → sourceJ a t = (1-t)*Real.log (1+a)) := by
  exact ⟨fun ht hp => PoweredBinomialRatios.paperRate_le_cutoff ha ht hp,
    fun hp ht => PoweredBinomialRatios.paperRate_ge_cutoff ha hp ht⟩

/-- Every choice of maximizers eventually in the literal finite row tends to ρ. -/
theorem check_all_maximizing_sequences {a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (r : ℕ → ℕ) (hr : ∀ᶠ n : ℕ in atTop, Maximizes a l n (r n)) :
    Tendsto (fun n : ℕ => (r n : ℝ)/n) atTop (𝓝 (rho a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hr, PoweredBinomialRatios.peaks_eventually_localized ha hl hε] with n hn hnear
  simpa only [Real.dist_eq, PoweredBinomialRatios.peakRho_formula ha] using
    hnear (r n) ((check_maximizes a l n (r n)).mp hn)

end ManuscriptGlasby
#print axioms ManuscriptGlasby.check_rate_pieces
#print axioms ManuscriptGlasby.check_all_maximizing_sequences
#print axioms ManuscriptGlasby.rowMeasure_singleton
#print axioms ManuscriptGlasby.centeredMeasure_map
#print axioms ManuscriptGlasby.check_weak_normal_law
