import DistributionUniform

open Filter Finset
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def totalWeight (ell a : ℝ) (n : ℕ) := ∑ r ∈ Finset.range (n+1), ratio ell a n r
noncomputable def intWeight (ell a : ℝ) (n : ℕ) (r : ℤ) :=
  if 0≤r ∧ r≤n then ratio ell a n r.toNat else 0
noncomputable def peakPMF (ell a : ℝ) (n : ℕ) (r : ℤ) :=
  intWeight ell a n r / totalWeight ell a n
noncomputable def peakDensity (ell a z : ℝ) :=
  peakGaussian ell a z / Real.sqrt (2*Real.pi*peakSigma2 ell a)

lemma mesh_sqrt {n : ℝ} (hn : 0<n) : mesh n=(Real.sqrt n)⁻¹ := by
  unfold mesh
  rw [Real.rpow_neg hn.le,Real.sqrt_eq_rpow]

lemma totalWeight_pos {a ell : ℝ} (ha : 0<a) (hell : 0<ell) (n : ℕ) :
    0 < totalWeight ell a n := by
  unfold totalWeight
  exact Finset.sum_pos' (fun i hi => (ratio_pos hell ha (Nat.le_of_lt_succ (mem_range.mp hi))).le)
    ⟨0,by simp,ratio_pos hell ha (Nat.zero_le _)⟩

lemma normalizedTotal_eq {a ell : ℝ} (ha : 0<a) (hell : 0<ell) {n : ℕ} (hn : 0<n) :
    normalizedTotal ell a n=totalWeight ell a n/(peakA ell a (peakRho a)*peakBase a^(ell*(n:ℝ))) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hA := peak_A_pos hell ha (peakRho_pos ha) (peakRho_lt_p ha)
  have hB : 0<peakBase a^(ell*(n:ℝ)) := by unfold peakBase; positivity
  unfold normalizedTotal profile totalWeight
  rw [← Finset.sum_div,mesh_sqrt hn']
  unfold scaledPeakLead
  field_simp [hA.ne',hB.ne',(Real.sqrt_pos_of_pos hn').ne']

theorem total_weight_asymptotic {a ell : ℝ} (ha : 0<a) (hell : 0<ell) :
    Tendsto (fun n : ℕ => totalWeight ell a n /
      (paperPeakConstant ell a*Real.sqrt (2*Real.pi*peakSigma2 ell a)*peakBase a^(ell*(n:ℝ))))
      atTop (𝓝 1) := by
  let D := Real.sqrt (2*Real.pi*peakSigma2 ell a)
  have hσ := peakSigma2_pos ha hell
  have hD : 0<D := by dsimp [D]; positivity
  have h := (normalized_total_limit ha hell).div_const D
  have hL : Tendsto (fun n => normalizedTotal ell a n/D) atTop (𝓝 1) := by simpa [D,hD.ne'] using h
  refine hL.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [normalizedTotal_eq ha hell (show 0<n by omega),peak_A_at_rho ha hell]
  dsimp [D]
  ring

lemma scaled_PMF_identity {a ell : ℝ} (ha : 0<a) (hell : 0<ell) {n : ℕ} (hn : 0<n) (r : ℤ) :
    Real.sqrt n*peakPMF ell a n r = intProfile ell a n r / normalizedTotal ell a n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hA := peak_A_pos hell ha (peakRho_pos ha) (peakRho_lt_p ha)
  have hB : 0<peakBase a^(ell*(n:ℝ)) := by unfold peakBase; positivity
  have hT := totalWeight_pos ha hell n
  rw [normalizedTotal_eq ha hell hn]
  unfold peakPMF intProfile intWeight
  split_ifs
  · unfold profile scaledPeakLead
    field_simp [hA.ne',hB.ne',hT.ne',(Real.sqrt_pos_of_pos hn').ne']
  · simp

theorem uniform_local_CLT {a ell : ℝ} (ha : 0<a) (hell : 0<ell) :
    ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ r : ℤ,
      |Real.sqrt n*peakPMF ell a n r-peakDensity ell a (peakZ a n r)|≤ε := by
  intro ε hε
  let D := Real.sqrt (2*Real.pi*peakSigma2 ell a)
  have hσ := peakSigma2_pos ha hell
  have hD : 0<D := by dsimp [D]; positivity
  have hL : Tendsto (normalizedTotal ell a) atTop (𝓝 D) := normalized_total_limit ha hell
  have hBound := hL.eventually_const_lt (show D/2<D by linarith)
  have hInv := (tendsto_iff_dist_tendsto_zero.mp (hL.inv₀ hD.ne')).eventually_lt_const
    (show 0<ε/2 by linarith)
  have hProfile := uniform_profile_limit ha hell (ε*D/4) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ),hBound,hInv,hProfile] with n hn hN hI hP
  intro r
  let T := normalizedTotal ell a n
  let g := peakGaussian ell a (peakZ a n r)
  have hT : 0<T := by change D/2<T at hN; linarith
  have hg : 0≤g := (Real.exp_pos _).le
  have hg1 : g≤1 := Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [scaled_PMF_identity ha hell (show 0<n by omega)]
  change |intProfile ell a n r/T-g/D|≤ε
  rw [show intProfile ell a n r/T-g/D =
    (intProfile ell a n r-g)/T + g*(T⁻¹-D⁻¹) by ring]
  have h₁ : |(intProfile ell a n r-g)/T|≤ε/2 := by
    rw [abs_div,abs_of_pos hT]
    apply (div_le_iff₀ hT).mpr
    exact (hP r).trans (by change D/2<T at hN; nlinarith only [mul_le_mul_of_nonneg_left hN.le hε.le])
  have h₂ : |g*(T⁻¹-D⁻¹)|≤ε/2 := by
    rw [abs_mul,abs_of_nonneg hg]
    have h' : |T⁻¹-D⁻¹|≤ε/2 := by exact (show dist T⁻¹ D⁻¹ < ε/2 from hI).le |> fun h => by simpa only [Real.dist_eq] using h
    exact (mul_le_mul hg1 h' (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
  exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

#print axioms total_weight_asymptotic
#print axioms uniform_local_CLT
end PoweredBinomialRatios
