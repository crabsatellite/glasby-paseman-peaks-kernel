import ManuscriptGlasbySpec
import PeakRounding
import PeakLeadingConstant

open Set Filter
open scoped Topology BigOperators
open PoweredBinomialRatios
namespace ManuscriptGlasby

private theorem nearest_G_eq (a l : ℝ) (n r : ℕ) : G a l n r = ratio l a n r := rfl

/-- The literal unshifted nearest-integer competitor used in the manuscript's
global localization argument. Uniform even if two nearest integers tie. -/
theorem check_unshifted_competitor {a l : ℝ} (ha : 0<a) (hl : 0<l) :
    ∃ K ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      |(r:ℝ)-rho a*(n:ℝ)| ≤ 1/2 →
      ∃ E : ℝ, |E|≤K/(n:ℝ) ∧ G a l n r=leading a l n*(1+E) := by
  let ρ := peakRho a
  let lo := ρ/2
  let hi := (ρ+binomP a)/2
  have hρ := peakRho_pos ha
  have hρp := peakRho_lt_p ha
  have hlo : 0<lo := half_pos hρ
  have hL : lo<ρ := by dsimp [lo,ρ]; linarith
  have hH : ρ<hi := by dsimp [hi,ρ]; linarith
  have hhi : hi<binomP a := by dsimp [hi,ρ]; linarith
  obtain ⟨C,hC,h⟩ := bounded_shift_value ha hl hlo ⟨hL.le,hH.le⟩ hhi (by norm_num : (0:ℝ)≤1/2)
  have hε : 0<min (ρ-lo) (hi-ρ) := lt_min (sub_pos.mpr hL) (sub_pos.mpr hH)
  have hLim := (tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).eventually_lt_const hε
  have hσ := peakSigma2_pos ha hl
  let A := |peakH l a ρ| + ((peakDelta l a)^2 + (1/2+|peakDelta l a|)^2)/(2*peakSigma2 l a)
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A+C,add_nonneg hA hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hLim,h] with n hn he hN
  intro r hr
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : (0:ℝ)<n := by linarith
  have hr' : |(r:ℝ)-ρ*(n:ℝ)|≤1/2 := by simpa only [ρ,peakRho_formula ha,rho] using hr
  have hT : |(r:ℝ)/n-ρ| ≤ (1/2)/(n:ℝ) := by
    rw [show (r:ℝ)/n-ρ=((r:ℝ)-ρ*(n:ℝ))/n by field_simp,abs_div,abs_of_pos hn₀]
    exact div_le_div_of_nonneg_right hr' hn₀.le
  have ht : (r:ℝ)/n∈Icc lo hi := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hT
    constructor
    · have hh := he.trans_le (min_le_left (ρ-lo) (hi-ρ)); linarith
    · have hh := he.trans_le (min_le_right (ρ-lo) (hi-ρ)); linarith
  obtain ⟨E,hE,hEq⟩ := hN r ht hr'
  let s := (r:ℝ)-ρ*(n:ℝ)
  have hsd : |s-peakDelta l a| ≤ 1/2+|peakDelta l a| :=
    (abs_sub _ _).trans (add_le_add_left hr' _)
  have hcorr : |peakValueCorrection l a s| ≤ A := by
    unfold peakValueCorrection
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (show 0<2*peakSigma2 l a by positivity)]
    have hsq : (s-peakDelta l a)^2 ≤ (1/2+|peakDelta l a|)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsd 2
    have hnum : |(peakDelta l a)^2 - (s-peakDelta l a)^2| ≤
        (peakDelta l a)^2+(1/2+|peakDelta l a|)^2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
      exact add_le_add le_rfl hsq
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hnum (by positivity))
  refine ⟨peakValueCorrection l a s/(n:ℝ)+E,?_,?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hn₀,add_div]
    refine add_le_add (div_le_div_of_nonneg_right hcorr hn₀.le) (hE.trans ?_)
    exact div_le_div_of_nonneg_left hC hn₀ (by nlinarith)
  · have elead : scaledPeakLead l a (n:ℝ)=leading a l n := by
      rw [scaledPeakLead,peak_A_at_rho ha hl,peakBase_formula ha]
      rfl
    simpa only [nearest_G_eq,elead, s, add_assoc] using hEq

theorem check_unshifted_nearest_exists {a : ℝ} (ha : 0<a) (n : ℕ) :
    ∃ r≤n, ∀ k : ℤ, |(r:ℝ)-rho a*(n:ℝ)| ≤ |(k:ℝ)-rho a*(n:ℝ)| := by
  let x := rho a*(n:ℝ)
  let j := peakRound x
  have hρ : 0 < rho a := by simpa only [peakRho_formula ha,rho] using peakRho_pos ha
  have hρ' : rho a ≤ 1 := by simpa only [peakRho_formula ha,rho] using ((peakRho_lt_p ha).trans (binomP_lt_one ha)).le
  have hx : 0≤x := by dsimp [x]; positivity
  have hx' : x≤(n:ℝ) := by dsimp [x]; exact (mul_le_mul_of_nonneg_right hρ' (by positivity)).trans_eq (one_mul _)
  have hjbound := abs_le.mp (peakRound_half x)
  change -(1/2:ℝ)≤(j:ℝ)-x ∧ (j:ℝ)-x≤1/2 at hjbound
  have hj : 0≤j := by
    by_contra! hn
    have hn' : (j:ℝ)≤-1 := by exact_mod_cast (show j≤-1 by omega)
    linarith [hjbound.1]
  have hju : j ≤ (n:ℤ) := by
    by_contra! hn
    have hn' : (n:ℝ)+1≤(j:ℝ) := by exact_mod_cast (show (n:ℤ)+1≤j by omega)
    linarith [hjbound.2]
  let r := j.toNat
  have hr : (r:ℤ)=j := Int.toNat_of_nonneg hj
  have hr' : (r:ℝ)=(j:ℝ) := by exact_mod_cast hr
  refine ⟨r,?_,fun k => ?_⟩
  · exact_mod_cast (show (r:ℤ)≤(n:ℤ) by rw [hr]; exact hju)
  · rw [hr']
    exact peakRound_min x k

end ManuscriptGlasby

#print axioms ManuscriptGlasby.check_unshifted_competitor
#print axioms ManuscriptGlasby.check_unshifted_nearest_exists
