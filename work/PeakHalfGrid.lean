import PeakBoundedShift

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

theorem local_adjacent_bounded_shift {a ell l u R : ℝ} (ha : 0 < a) (hell : 0 < ell)
    (hl : 0 < l) (hρ : peakRho a ∈ Icc l u) (hu : u < binomP a) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      ((r:ℝ)/n) ∈ Icc l u → (((r+1:ℕ):ℝ)/n) ∈ Icc l u →
      |(r:ℝ)-peakRho a*(n:ℝ)| ≤ R →
      |Real.log (ratio ell a n (r+1))-Real.log (ratio ell a n r) -
        (-((r:ℝ)-peakRho a*(n:ℝ)+1/2-peakDelta ell a)/(peakSigma2 ell a*(n:ℝ)))| ≤ C/(n:ℝ)^2 := by
  let ρ := peakRho a
  let σ := peakSigma2 ell a
  let δ := peakDelta ell a
  have hσ := peakSigma2_pos ha hell
  have htpos (x : ℝ) (hx : x ∈ Icc l u) := hl.trans_le hx.1
  have htp (x : ℝ) (hx : x ∈ Icc l u) := hx.2.trans_lt hu
  have ht1 (x : ℝ) (hx : x ∈ Icc l u) := (htp x hx).trans (binomP_lt_one ha)
  obtain ⟨B,hB,hB'⟩ := adjacent_log_expansion hell ha hl (hρ.1.trans hρ.2) hu
  have hf (x : ℝ) (hx : x ∈ Icc l u) := peakSmoothFpp (htpos x hx) (ht1 x hx) 2
  have hg (x : ℝ) (hx : x ∈ Icc l u) := peakSmoothGSlope hell ha (htpos x hx) (htp x hx) 2
  have hc (x : ℝ) (hx : x ∈ Icc l u) : ContDiffAt ℝ 2 (peakCorrectionSlope ell a) x := by
    unfold peakCorrectionSlope
    exact (((contDiffAt_const.mul (hf x hx)).div_const 2).add (hg x hx))
  obtain ⟨L,hL,hL'⟩ := derivative_bounds_compact hf
  obtain ⟨J,hJ,hJ'⟩ := derivative_bounds_compact hc
  refine ⟨B+ell*L*R^2+J*R,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hB'] with n hn hAdj
  intro r ht ht' hs
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let t := (r:ℝ)/n
  let s := (r:ℝ)-ρ*(n:ℝ)
  have htS : t-ρ=s/(n:ℝ) := by dsimp [t,s]; field_simp
  have hh : |t-ρ| ≤ R/(n:ℝ) := by
    rw [htS,abs_div,abs_of_pos hn']
    exact div_le_div_of_nonneg_right hs hn'.le
  have hferr := first_taylor_unordered (x := ρ) (y := t) hρ ht hL
    (fun x hx => peak_slope_hasDeriv a (htpos x hx) (ht1 x hx))
    (fun x hx => ((hf x hx).differentiableAt (by norm_num)).hasDerivAt)
    hL'
  rw [show peakSlope a ρ=0 from peak_slope_zero ha,sub_zero] at hferr
  have hff : |ell*(peakSlope a t-peakFpp ρ*(t-ρ))| ≤ ell*L*R^2/(n:ℝ)^2 := by
    rw [abs_mul,abs_of_pos hell]
    have hs2 : (t-ρ)^2 ≤ (R/(n:ℝ))^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hh _
    exact (mul_le_mul_of_nonneg_left (hferr.trans (mul_le_mul_of_nonneg_left hs2 hL)) hell.le).trans_eq (by ring)
  have hcerr := mvt_bound_unordered (x := ρ) (y := t) hρ ht
    (fun x hx => ((hc x hx).differentiableAt (by norm_num)).hasDerivAt) hJ'
  have hcc : |(peakCorrectionSlope ell a t-peakCorrectionSlope ell a ρ)/(n:ℝ)| ≤
      J*R/(n:ℝ)^2 := by
    rw [abs_div,abs_of_pos hn']
    exact (div_le_div_of_nonneg_right (hcerr.trans (mul_le_mul_of_nonneg_left hh hJ)) hn'.le).trans_eq (by ring)
  have hmain :
      ell*peakFpp ρ*(t-ρ)+peakCorrectionSlope ell a ρ/(n:ℝ) =
        -(s+1/2-δ)/(σ*(n:ℝ)) := by
    unfold peakCorrectionSlope
    rw [htS, fpp_sigma_identity ha hell]
    have hδ := peak_delta_formula ha hell
    change σ*peakGSlope ell a ρ = δ at hδ
    have hgEq : peakGSlope ell a ρ = δ/σ := (eq_div_iff hσ.ne').mpr (by rwa [mul_comm])
    rw [hgEq]
    change -σ⁻¹*(s/(n:ℝ))+(-σ⁻¹/2+δ/σ)/(n:ℝ) = _
    change 0 < σ at hσ
    field_simp [hσ.ne',hn'.ne']
    ring
  change |Real.log (ratio ell a n (r+1))-Real.log (ratio ell a n r) -
    (-(s+1/2-δ)/(σ*(n:ℝ)))| ≤ _
  rw [← hmain, show Real.log (ratio ell a n (r+1))-Real.log (ratio ell a n r) -
      (ell*peakFpp ρ*(t-ρ)+peakCorrectionSlope ell a ρ/(n:ℝ)) =
      (Real.log (ratio ell a n (r+1))-Real.log (ratio ell a n r) -
        (ell*peakSlope a t+peakCorrectionSlope ell a t/(n:ℝ))) +
      ell*(peakSlope a t-peakFpp ρ*(t-ρ))+
      (peakCorrectionSlope ell a t-peakCorrectionSlope ell a ρ)/(n:ℝ) by ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (hAdj r ht ht') hff)) hcc)).trans_eq (by ring)

#print axioms local_adjacent_bounded_shift
end PoweredBinomialRatios

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

theorem all_peak_half_grid {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, IsPeak ell a n r →
      |(r:ℝ)-peakRho a*(n:ℝ)-peakDelta ell a| ≤ 1/2+C/(n:ℝ) := by
  let ρ := peakRho a
  let σ := peakSigma2 ell a
  let δ := peakDelta ell a
  let l := ρ/2
  let u := (ρ+binomP a)/2
  have hp := peakRho_pos ha
  have hrp := peakRho_lt_p ha
  have hσ : 0<σ := peakSigma2_pos ha hell
  have hl : 0<l := by dsimp [l,ρ]; linarith
  have hlρ : l<ρ := by dsimp [l,ρ]; linarith
  have hρu : ρ<u := by dsimp [u,ρ]; linarith
  have hu : u<binomP a := by dsimp [u,ρ]; linarith
  obtain ⟨R,hR,hR'⟩ := all_peak_shifts_bounded ha hell
  obtain ⟨K,hK,hAdj⟩ := local_adjacent_bounded_shift ha hell hl ⟨hlρ.le,hρu.le⟩ hu
    (R := R+1) (by positivity)
  refine ⟨σ*K, mul_nonneg hσ.le hK,?_⟩
  filter_upwards [hR',hAdj,peak_and_neighbors_local ha hell hl hlρ hρu hu] with n hNb hA hLoc
  intro r hpeak
  have hn : (0:ℝ)<n := by exact_mod_cast hLoc.1
  obtain ⟨hr,hrn,ht,hb,hf⟩ := hLoc.2 r hpeak
  let s := (r:ℝ)-ρ*(n:ℝ)
  have he : ((r-1:ℕ):ℝ)=(r:ℝ)-1 := by rw [Nat.cast_sub hr,Nat.cast_one]
  have hs : |s|≤R := hNb r hpeak
  have hs' : |((r-1:ℕ):ℝ)-ρ*(n:ℝ)|≤R+1 := by
    rw [he,show (r:ℝ)-1-ρ*(n:ℝ)=s-1 by dsimp [s]; ring]
    exact (abs_sub s 1).trans (by simpa using add_le_add_right hs (1:ℝ))
  have hF := hA r ht hf (hs.trans (le_add_of_nonneg_right (by norm_num)))
  have hB := hA (r-1) hb (by simpa only [Nat.sub_add_cancel hr] using ht) hs'
  rw [Nat.sub_add_cancel hr,he] at hB
  let Y := Real.log (ratio ell a n (r+1))-Real.log (ratio ell a n r)
  let Z := Real.log (ratio ell a n r)-Real.log (ratio ell a n (r-1))
  let eF := Y- (-(s+1/2-δ)/(σ*(n:ℝ)))
  let eB := Z- (-(s-1/2-δ)/(σ*(n:ℝ)))
  have hY : Y≤0 := sub_nonpos.mpr (Real.log_le_log (ratio_pos hell ha (Nat.succ_le_of_lt hrn))
    (hpeak.2 (r+1) (Nat.succ_le_of_lt hrn)))
  have hZ : 0≤Z := sub_nonneg.mpr (Real.log_le_log (ratio_pos hell ha (by omega))
    (hpeak.2 (r-1) (by omega)))
  have hBF : |eF| ≤ K/(n:ℝ)^2 := hF
  have hBB : |eB| ≤ K/(n:ℝ)^2 := by
    have hEq : (r:ℝ)-1-ρ*(n:ℝ)+1/2-δ=s-1/2-δ := by dsimp [s]; ring
    change |Z- (-((r:ℝ)-1-ρ*(n:ℝ)+1/2-δ)/(σ*(n:ℝ)))| ≤ _ at hB
    rw [hEq] at hB
    exact hB
  exact shift_from_adjacent_signs hn hσ hBF hBB
    (show -(s+1/2-δ)/(σ*(n:ℝ))+eF≤0 by dsimp [eF]; linarith only [hY])
    (show 0≤-(s-1/2-δ)/(σ*(n:ℝ))+eB by dsimp [eB]; linarith only [hZ])

#print axioms all_peak_half_grid
end PoweredBinomialRatios
