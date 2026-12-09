import DistributionTotal

open Set Filter Finset
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def intProfile (ell a : ℝ) (n : ℕ) (r : ℤ) :=
  if 0 ≤ r ∧ r ≤ n then profile ell a n r.toNat else 0

theorem uniform_profile_limit {a ell : ℝ} (ha : 0<a) (hell : 0<ell) :
    ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ r : ℤ,
      |intProfile ell a n r-peakGaussian ell a (peakZ a n r)| ≤ ε := by
  let p := peakRho a
  let σ := peakSigma2 ell a
  let b := 1/(2*σ)
  let l := p/2
  let u := (p+binomP a)/2
  have hp : 0<p := peakRho_pos ha
  have hpp : p<binomP a := peakRho_lt_p ha
  have hp1 := hpp.trans (binomP_lt_one ha)
  have hσ : 0<σ := peakSigma2_pos ha hell
  have hb : 0<b := by dsimp [b]; positivity
  have hl : 0<l := by dsimp [l]; positivity
  have hlp : l<p := by dsimp [l]; linarith
  have hpu : p<u := by dsimp [u]; linarith
  have hu : u<binomP a := by dsimp [u]; linarith
  obtain ⟨C,hC,hC'⟩ := central_profile_weighted ha hell hl ⟨hlp.le,hpu.le⟩ hu
  obtain ⟨B,hB,hB'⟩ := gaussian_power_bound hb 3
  intro ε hε
  let ω := min (p-l) (u-p)
  have hω : 0<ω := lt_min (sub_pos.mpr hlp) (sub_pos.mpr hpu)
  have hI := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const hω
  have hmesh := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C*(1+B))
  have hLim := hmesh.eventually_lt_const (show C*(1+B)*0 < ε by simpa using hε)
  have hlim2 := ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).pow 2).const_mul 2
  have hL2 := hlim2.eventually_lt_const (show (2:ℝ)*0^2<ε by simpa using hε)
  filter_upwards [eventually_ge_atTop (1:ℕ),hC',hI,hLim,hL2,
    gaussian_window_sup_tail hb 1 (by norm_num),
    eventual_profile_tails ha hell hl hlp hpu hu,
    eventually_integer_window_inside hp hp1] with n hn hC_n hI_n hLim_n hL2_n hTailG hTailP hInside
  intro r
  have hn0 : 0<n := by omega
  have hn' : (0:ℝ)<n := by exact_mod_cast hn0
  let z := peakZ a n r
  have hGaussian : peakGaussian ell a z=Real.exp (-b*z^2) := by unfold peakGaussian; dsimp [b,σ]; congr 1; ring
  have hhalf : 2/(n:ℝ)^2 ≤ ε := by
    have hEq : (2:ℝ)*(1/(n:ℝ))^2=2/(n:ℝ)^2 := by ring
    rw [hEq] at hL2_n
    exact hL2_n.le
  by_cases hcen : |z|≤radius n
  · obtain ⟨hr₀,hr₁⟩ := hInside r hcen
    have hr := Int.toNat_of_nonneg hr₀
    have hRel := centeredPoint_relation (p := p) hn0 r
    change (r:ℝ)/n = p+z*mesh n at hRel
    have hShift := (central_shift_bound hn' hcen).trans_lt hI_n
    obtain ⟨hL,hU⟩ := abs_lt.mp hShift
    have htn : (r.toNat:ℝ)/n ∈ Icc l u := by
      have hcast : (r.toNat:ℝ)=(r:ℝ) := by exact_mod_cast hr
      rw [hcast,hRel]
      exact ⟨by linarith [show ω≤p-l from min_le_left _ _],
        by linarith [show ω≤u-p from min_le_right _ _]⟩
    have hzEq : peakZ a n (r.toNat:ℤ)=z := by rw [hr]
    have h := hC_n r.toNat htn (by rwa [hzEq])
    rw [hzEq,hGaussian] at h
    rw [intProfile,if_pos ⟨hr₀,hr₁⟩]
    change |profile ell a n r.toNat-peakGaussian ell a z| ≤ ε
    rw [hGaussian]
    refine h.trans ?_
    have hz0 : Real.exp (-b*z^2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hz3 := hB' z
    have hmul : (1+|z|^3)*Real.exp (-b*z^2)≤1+B := by rw [add_mul,one_mul]; linarith
    have hR := mul_le_mul_of_nonneg_left hmul (mul_nonneg hC (mesh_pos hn').le)
    have hlim : C*(1+B)*mesh n < ε := hLim_n
    nlinarith only [hR,hlim]
  · have hTail := hTailG z (lt_of_not_ge hcen)
    have hG : peakGaussian ell a z≤1/(n:ℝ)^2 := by rw [hGaussian]; simpa only [one_mul] using hTail
    have hG0 : 0≤peakGaussian ell a z := (Real.exp_pos _).le
    have hP : intProfile ell a n r≤1/(n:ℝ)^2 := by
      unfold intProfile
      split_ifs with hr
      · have he := Int.toNat_of_nonneg hr.1
        have hN : r.toNat≤n := by exact_mod_cast (show (r.toNat:ℤ)≤(n:ℤ) by rw [he]; exact hr.2)
        exact hTailP r.toNat hN (by rw [he]; exact lt_of_not_ge hcen)
      · positivity
    have hP0 : 0 ≤ intProfile ell a n r := by
      unfold intProfile
      split_ifs with hr
      · have he := Int.toNat_of_nonneg hr.1
        have hN : r.toNat≤n := by exact_mod_cast (show (r.toNat:ℤ)≤(n:ℤ) by rw [he]; exact hr.2)
        exact div_nonneg (ratio_pos hell ha hN).le
          (by rw [← scaledPeakLead_log ha hell hn']; positivity)
      · exact le_rfl
    change |intProfile ell a n r-peakGaussian ell a z|≤ε
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hP0,abs_of_nonneg hG0]
    exact (add_le_add hP hG).trans ((show 1/(n:ℝ)^2+1/(n:ℝ)^2=2/(n:ℝ)^2 by ring).le.trans hhalf)

#print axioms uniform_profile_limit
end PoweredBinomialRatios
