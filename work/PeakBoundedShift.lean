import PeakLocalization

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

lemma peakFpp_le_four {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : peakFpp t ≤ -4 := by
  have h : 0 < t*(1-t) := mul_pos ht (sub_pos.mpr ht1)
  unfold peakFpp
  apply (div_le_iff₀ h).mpr
  nlinarith [sq_nonneg (2*t-1)]

lemma peakSlope_secant {a x y : ℝ} (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    peakSlope a y-peakSlope a x ≤ -4*(y-x) := by
  rcases eq_or_lt_of_le hxy with rfl | h
  · simp
  obtain ⟨z,hz,he⟩ :=
    exists_hasDerivAt_eq_slope (peakSlope a) peakFpp h
      (fun t ht => (peak_slope_hasDeriv a (hx.trans_le ht.1) (ht.2.trans_lt hy)).continuousAt.continuousWithinAt)
      (fun t ht => peak_slope_hasDeriv a (hx.trans ht.1) (ht.2.trans hy))
  have hh := peakFpp_le_four (hx.trans hz.1) (hz.2.trans hy)
  rw [he] at hh
  exact (div_le_iff₀ (sub_pos.mpr h)).mp hh

lemma compact_correction_slope {ell a l u : ℝ}
    (hell : 0 < ell) (ha : 0 < a) (hl : 0 < l) (hu : u < binomP a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc l u, |peakCorrectionSlope ell a x| ≤ C := by
  apply compact_bound_nonneg
  intro x hx
  have ht := hl.trans_le hx.1
  have htp := hx.2.trans_lt hu
  have h₁ := (peakSmoothFpp ht (htp.trans (binomP_lt_one ha)) 1).continuousAt
  have h₂ := (peakSmoothGSlope hell ha ht htp 1).continuousAt
  exact (((continuousAt_const.mul h₁).div_const 2).add h₂).continuousWithinAt

theorem peak_and_neighbors_local {a ell l u : ℝ} (ha : 0 < a) (hell : 0 < ell)
    (hl : 0 < l) (hlρ : l < peakRho a) (hρu : peakRho a < u) (hu : u < binomP a) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ r : ℕ, IsPeak ell a n r →
      0 < r ∧ r < n ∧ ((r:ℝ)/n) ∈ Icc l u ∧
      (((r-1:ℕ):ℝ)/n) ∈ Icc l u ∧ (((r+1:ℕ):ℝ)/n) ∈ Icc l u := by
  let e := min (peakRho a-l) (u-peakRho a)/2
  have he : 0 < e := div_pos (lt_min (sub_pos.mpr hlρ) (sub_pos.mpr hρu)) (by norm_num)
  have h₁ : 2*e ≤ peakRho a-l := by dsimp [e]; linarith [min_le_left (peakRho a-l) (u-peakRho a)]
  have h₂ : 2*e ≤ u-peakRho a := by dsimp [e]; linarith [min_le_right (peakRho a-l) (u-peakRho a)]
  have hf := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const he
  filter_upwards [eventually_ge_atTop (1:ℕ),peaks_eventually_localized ha hell he,hf] with n hn hLocal hStep
  have hn' : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn'
  refine ⟨hn',?_⟩
  intro r hr
  obtain ⟨hleft,hright⟩ := abs_lt.mp (hLocal r hr)
  have hT : ((r:ℝ)/n) ∈ Icc l u := ⟨by linarith,by linarith⟩
  have hR : 0 < r := by
    have h := (lt_div_iff₀ hnR).mp (hl.trans_le hT.1)
    have h' : (0:ℝ)<r := by simpa only [zero_mul] using h
    exact_mod_cast h'
  have hRN : r < n := by
    have h := (div_lt_one hnR).mp (hT.2.trans_lt (hu.trans (binomP_lt_one ha)))
    exact_mod_cast h
  have hPrev : (((r-1:ℕ):ℝ)/n) = (r:ℝ)/n-1/(n:ℝ) := by
    rw [Nat.cast_sub hR, Nat.cast_one,sub_div]
  have hNext : (((r+1:ℕ):ℝ)/n) = (r:ℝ)/n+1/(n:ℝ) := by push_cast; ring
  refine ⟨hR,hRN,hT,?_,?_⟩
  · rw [hPrev]
    exact ⟨by linarith,by linarith [show 0<(1:ℝ)/n by positivity]⟩
  · rw [hNext]
    exact ⟨by linarith [show 0<(1:ℝ)/n by positivity],by linarith⟩

theorem all_peak_shifts_bounded {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, IsPeak ell a n r →
      |(r:ℝ)-peakRho a*(n:ℝ)| ≤ C := by
  let ρ := peakRho a
  let l := ρ/2
  let u := (ρ+binomP a)/2
  have hp := peakRho_pos ha
  have hrp := peakRho_lt_p ha
  have hl : 0 < l := by dsimp [l,ρ]; linarith
  have hlρ : l < ρ := by dsimp [l,ρ]; linarith
  have hρu : ρ < u := by dsimp [u,ρ]; linarith
  have hu : u < binomP a := by dsimp [u,ρ]; linarith
  obtain ⟨K,hK,hAdj⟩ := adjacent_log_expansion hell ha hl (hlρ.trans hρu).le hu
  obtain ⟨B,hB,hBound⟩ := compact_correction_slope hell ha hl hu
  let C := (B+K)/(4*ell)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), hAdj,peak_and_neighbors_local ha hell hl hlρ hρu hu]
    with n hn hEq hLoc
  intro r hr
  have hnR : (0:ℝ)<n := by exact_mod_cast hLoc.1
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨hr0,hrn,ht,hb,hf⟩ := hLoc.2 r hr
  let t := (r:ℝ)/n
  let b := ((r-1:ℕ):ℝ)/n
  have ht0 : 0<t := hl.trans_le ht.1
  have hb0 : 0<b := hl.trans_le hb.1
  have ht1 : t<1 := ht.2.trans_lt (hu.trans (binomP_lt_one ha))
  have hb1 : b<1 := hb.2.trans_lt (hu.trans (binomP_lt_one ha))
  have hp1 : ρ<1 := hrp.trans (binomP_lt_one ha)
  have hback := hEq (r-1) hb (by simpa only [Nat.sub_add_cancel hr0] using ht)
  rw [Nat.sub_add_cancel hr0] at hback
  have hfront := hEq r ht hf
  have hFr : Real.log (ratio ell a n (r+1))-Real.log (ratio ell a n r) ≤ 0 :=
    sub_nonpos.mpr (Real.log_le_log (ratio_pos hell ha (Nat.succ_le_of_lt hrn))
      (hr.2 (r+1) (Nat.succ_le_of_lt hrn)))
  have hBr : 0 ≤ Real.log (ratio ell a n r)-Real.log (ratio ell a n (r-1)) :=
    sub_nonneg.mpr (Real.log_le_log (ratio_pos hell ha (by omega)) (hr.2 (r-1) (by omega)))
  have hK' : K/(n:ℝ)^2 ≤ K/(n:ℝ) := div_le_div_of_nonneg_left hK hnR (by nlinarith)
  have htSlope : ell*peakSlope a t ≤ (B+K)/(n:ℝ) := by
    have h := (abs_le.mp hfront).1
    have hB' := div_le_div_of_nonneg_right (abs_le.mp (hBound t ht)).1 hnR.le
    rw [neg_div] at hB'
    change -(K/(n:ℝ)^2) ≤ Real.log (ratio ell a n (r+1))-Real.log (ratio ell a n r) -
      (ell*peakSlope a t+peakCorrectionSlope ell a t/(n:ℝ)) at h
    rw [add_div]
    linarith only [h,hB',hFr,hK']
  have hbSlope : -((B+K)/(n:ℝ)) ≤ ell*peakSlope a b := by
    have h := (abs_le.mp hback).2
    have hB' := div_le_div_of_nonneg_right (abs_le.mp (hBound b hb)).2 hnR.le
    change Real.log (ratio ell a n r)-Real.log (ratio ell a n (r-1)) -
      (ell*peakSlope a b+peakCorrectionSlope ell a b/(n:ℝ)) ≤ K/(n:ℝ)^2 at h
    rw [add_div]
    linarith
  have htLo : ρ-t ≤ C/(n:ℝ) := by
    by_cases hρt : ρ ≤ t
    · exact (sub_nonpos.mpr hρt).trans (by positivity)
    · have hm := peakSlope_secant (a := a) ht0 hp1 (le_of_not_ge hρt)
      rw [peak_slope_zero ha] at hm
      have hm' := mul_le_mul_of_nonneg_left hm hell.le
      have h : 4*ell*(ρ-t) ≤ (B+K)/(n:ℝ) := by linarith
      dsimp [C]
      apply (le_div_iff₀ hnR).mpr
      apply (le_div_iff₀ (show 0<4*ell by positivity)).mpr
      have h' := (le_div_iff₀ hnR).mp h
      linarith
  have hbHi : b-ρ ≤ C/(n:ℝ) := by
    by_cases hbρ : b ≤ ρ
    · exact (sub_nonpos.mpr hbρ).trans (by positivity)
    · have hm := peakSlope_secant (a := a) hp hb1 (le_of_not_ge hbρ)
      rw [peak_slope_zero ha] at hm
      have hm' := mul_le_mul_of_nonneg_left hm hell.le
      have h : 4*ell*(b-ρ) ≤ (B+K)/(n:ℝ) := by linarith
      dsimp [C]
      apply (le_div_iff₀ hnR).mpr
      apply (le_div_iff₀ (show 0<4*ell by positivity)).mpr
      have h' := (le_div_iff₀ hnR).mp h
      linarith
  have hte : t*(n:ℝ)=r := by dsimp [t]; field_simp
  have hbe : b*(n:ℝ)=(r:ℝ)-1 := by dsimp [b]; rw [Nat.cast_sub hr0,Nat.cast_one]; field_simp
  have H₁ := (le_div_iff₀ hnR).mp htLo
  have H₂ := (le_div_iff₀ hnR).mp hbHi
  rw [sub_mul,hte] at H₁
  rw [sub_mul,hbe] at H₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms all_peak_shifts_bounded
end PoweredBinomialRatios
