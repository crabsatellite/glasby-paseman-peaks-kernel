import DistributionEnvelope

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def peakGaussian (ell a z : ℝ) := Real.exp (-z^2/(2*peakSigma2 ell a))

theorem local_log_gaussian_bound {a ell l u : ℝ} (ha : 0 < a) (hell : 0 < ell)
    (hl : 0 < l) (hρ : peakRho a ∈ Icc l u) (hu : u < binomP a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (r:ℝ)/n ∈ Icc l u →
      |Real.log (profile ell a n r)+(peakZ a n r)^2/(2*peakSigma2 ell a)| ≤
        C*(1+|peakZ a n r|^3)*mesh n := by
  let ρ := peakRho a
  let σ := peakSigma2 ell a
  have hσ : 0 < σ := peakSigma2_pos ha hell
  have hpos (x : ℝ) (hx : x ∈ Icc l u) := hl.trans_le hx.1
  have htp (x : ℝ) (hx : x ∈ Icc l u) := hx.2.trans_lt hu
  have ht1 (x : ℝ) (hx : x ∈ Icc l u) := (htp x hx).trans (binomP_lt_one ha)
  obtain ⟨B,hB,hM⟩ := log_master_expansion hell ha hl (hρ.1.trans hρ.2) hu
  have hf (x : ℝ) (hx : x ∈ Icc l u) := peakSmoothFpp (hpos x hx) (ht1 x hx) 2
  obtain ⟨L,hL,hL'⟩ := derivative_bounds_compact hf
  obtain ⟨J,hJ,hJ'⟩ := compact_bound_nonneg (f := peakGSlope ell a) (fun x hx =>
    (peakSmoothGSlope hell ha (hpos x hx) (htp x hx) 1).continuousAt.continuousWithinAt)
  obtain ⟨K,hK,hK'⟩ := compact_bound_nonneg (f := peakH ell a) (fun x hx =>
    (peakSmoothH hell ha (hpos x hx) (htp x hx) 1).continuousAt.continuousWithinAt)
  refine ⟨B+ell*L+J+K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hM] with n hn hN
  intro r ht
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ)<n := by exact_mod_cast hn0
  let t := (r:ℝ)/n
  let z := peakZ a n r
  let e := mesh n
  have he : 0 < e := mesh_pos hn'
  have he1 : e≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have heN : (n:ℝ)*e^2=1 := mesh_sq_relation hn'
  have hr : r≤n := by exact_mod_cast (div_le_one hn').mp (ht1 t ht).le
  have hTe : t-ρ=z*e := by
    have h := centeredPoint_relation (p := peakRho a) hn0 (r:ℤ)
    push_cast at h
    change t = ρ+z*e at h
    linarith only [h]
  have hF := second_taylor_unordered (x := ρ) (y := t) hρ ht hL
    (fun x hx => peak_F_hasDeriv ha (hpos x hx) (ht1 x hx))
    (fun x hx => peak_slope_hasDeriv a (hpos x hx) (ht1 x hx))
    (fun x hx => ((hf x hx).differentiableAt (by norm_num)).hasDerivAt) hL'
  rw [show peakSlope a ρ = 0 from peak_slope_zero ha,zero_mul,sub_zero,
    show peakF a ρ=Real.log (peakBase a) from peak_F_value ha] at hF
  have hG := mvt_bound_unordered (x := ρ) (y := t) hρ ht
    (fun x hx => peak_G_hasDeriv hell ha (hpos x hx) (htp x hx)) hJ'
  let A := ell*(n:ℝ)*(peakF a t-Real.log (peakBase a)-peakFpp ρ/2*(t-ρ)^2)
  let G := peakG ell a t-peakG ell a ρ
  let H := peakH ell a t/(n:ℝ)
  let E := Real.log (ratio ell a n r) -
    (ell*(n:ℝ)*peakF a t+peakG ell a t-Real.log (Real.sqrt n)+H)
  have hA : |A|≤ell*L*|z|^3*e := by
    dsimp [A]
    rw [abs_mul,abs_of_pos (mul_pos hell hn')]
    refine (mul_le_mul_of_nonneg_left hF (mul_nonneg hell.le hn'.le)).trans_eq ?_
    rw [hTe,abs_mul,abs_of_pos he,mul_pow]
    calc
      _ = ell*L*|z|^3*e*((n:ℝ)*e^2) := by ring
      _ = _ := by rw [heN,mul_one]
  have hG' : |G|≤J*|z| * e := by
    have h := hG
    rw [hTe,abs_mul,abs_of_pos he] at h
    exact h.trans_eq (by ring)
  have hE : |E|≤B/(n:ℝ)^2 := hN r ht
  have hInv : 1/(n:ℝ)=e^2 := (div_eq_iff hn'.ne').mpr (by linarith [mul_comm (n:ℝ) (e^2)])
  have e2 : e^2≤e := by nlinarith
  have e4 : e^4≤e := by simpa only [pow_one] using pow_le_pow_of_le_one he.le he1 (by decide : 1≤4)
  have hH : |H|≤K*e := by
    dsimp [H]
    rw [abs_div,abs_of_pos hn']
    have h := div_le_div_of_nonneg_right (hK' t ht) hn'.le
    refine h.trans ?_
    rw [div_eq_mul_one_div,hInv]
    exact mul_le_mul_of_nonneg_left e2 hK
  have hE' : |E|≤B*e := by
    rw [div_eq_mul_one_div,show 1/(n:ℝ)^2=e^4 by rw [← one_div_pow,hInv]; ring] at hE
    exact hE.trans (mul_le_mul_of_nonneg_left e4 hB)
  have hD : ell*(n:ℝ)*(peakFpp ρ/2*(t-ρ)^2)=-z^2/(2*σ) := by
    rw [show ell*(n:ℝ)*(peakFpp ρ/2*(t-ρ)^2)=(ell*peakFpp ρ)/2*((n:ℝ)*(t-ρ)^2) by ring,
      fpp_sigma_identity ha hell,peakZ_nat_sq hn0]
    change -σ⁻¹/2*z^2=_
    ring
  have hL0 : 0<scaledPeakLead ell a n := by rw [← scaledPeakLead_log ha hell hn']; positivity
  have hEq : Real.log (profile ell a n r)+z^2/(2*σ)=E+A+G+H := by
    unfold profile
    rw [Real.log_div (ratio_pos hell ha hr).ne' hL0.ne',← scaledPeakLead_log ha hell hn',Real.log_exp]
    linear_combination (norm := (dsimp [peakLogLead,E,A,G,H,ρ]; ring)) hD
  rw [hEq]
  have hZ : |z|≤1+|z|^3 := by
    by_cases h : |z|≤1
    · linarith [pow_nonneg (abs_nonneg z) 3]
    · have hh := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (by decide : 1≤3)
      rw [pow_one] at hh
      linarith
  have hPos : 1 ≤ 1+|z|^3 := le_add_of_nonneg_right (pow_nonneg (abs_nonneg z) _)
  have hadd {x y u v : ℝ} (h₁ : |x|≤u) (h₂ : |y|≤v) : |x+y|≤u+v :=
    (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hS := hadd (hadd (hadd hE' hA) (hG'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hZ hJ) he.le))) hH
  refine hS.trans ?_
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPos (show 0≤B+K by positivity)) he.le
  have h'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show |z|^3≤1+|z|^3 by linarith)
    (show 0≤ell*L by positivity)) he.le
  nlinarith only [h',h'']

#print axioms local_log_gaussian_bound
end PoweredBinomialRatios

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

theorem central_profile_weighted {a ell l u : ℝ} (ha : 0 < a) (hell : 0 < ell)
    (hl : 0 < l) (hρ : peakRho a ∈ Icc l u) (hu : u < binomP a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      (r:ℝ)/n ∈ Icc l u → |peakZ a n r| ≤ radius n →
      |profile ell a n r-peakGaussian ell a (peakZ a n r)| ≤
        C*(1+|peakZ a n r|^3)*mesh n*peakGaussian ell a (peakZ a n r) := by
  obtain ⟨C,hC,h⟩ := local_log_gaussian_bound ha hell hl hρ hu
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (8*C)
  have hsmall := hlim.eventually_lt_const (show (8*C)*0 < 1 by simp)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),h,hsmall] with n hn hN hsmall'
  intro r ht hz
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by linarith
  let z := peakZ a n r
  let e := mesh n
  have he : 0<e := mesh_pos hn'
  have hr : r≤n := by
    exact_mod_cast (div_le_one hn').mp (ht.2.trans (hu.trans (binomP_lt_one ha)).le)
  have hP : 0 < profile ell a n r := div_pos (ratio_pos hell ha hr)
    (by rw [← scaledPeakLead_log ha hell hn']; positivity)
  let d := Real.log (profile ell a n r)+z^2/(2*peakSigma2 ell a)
  have hd : |d|≤C*(1+|z|^3)*e := hN r ht
  have hPoly : 1+|z|^3 ≤ (1+|z|)^3 := by
    nlinarith [abs_nonneg z,pow_nonneg (abs_nonneg z) 2]
  have hds : |d|≤1 := by
    refine hd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly hC) he.le).trans ?_)
    exact (central_grading_bound hn1 hC hz).trans hsmall'.le
  have heq : profile ell a n r=peakGaussian ell a z*Real.exp d := by
    unfold peakGaussian
    rw [← Real.exp_add,show -z^2/(2*peakSigma2 ell a)+d = Real.log (profile ell a n r) by
      dsimp [d]; ring,Real.exp_log hP]
  change |profile ell a n r-peakGaussian ell a z| ≤ _
  have hpos : 0<peakGaussian ell a z := Real.exp_pos _
  rw [heq,← mul_sub_one,abs_mul,abs_of_pos hpos]
  exact (mul_le_mul_of_nonneg_left ((Real.abs_exp_sub_one_le hds).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))) hpos.le).trans_eq (by ring)

#print axioms central_profile_weighted
end PoweredBinomialRatios
