import PeakConstant

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def profile (ell a : ℝ) (n r : ℕ) :=
  ratio ell a n r / scaledPeakLead ell a n

noncomputable def peakZ (a : ℝ) (n : ℕ) (r : ℤ) := centeredPoint (peakRho a) n r

lemma peakZ_nat_sq {a : ℝ} {n r : ℕ} (hn : 0 < n) :
    (n:ℝ)*((r:ℝ)/n-peakRho a)^2 = (peakZ a n r)^2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h := centeredPoint_relation (p := peakRho a) hn (r:ℤ)
  push_cast at h
  rw [show (r:ℝ)/n-peakRho a=peakZ a n r*mesh n by exact sub_eq_iff_eq_add.mpr (by
    unfold peakZ
    linarith only [h])]
  rw [mul_pow, ← mul_assoc, mul_comm (n:ℝ), mul_assoc, mesh_sq_relation hn',mul_one]

theorem gaussian_profile_envelope {ell a l u : ℝ} (hell : 0 < ell) (ha : 0 < a)
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < binomP a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (r:ℝ)/n ∈ Icc l u →
      0 ≤ profile ell a n r ∧ profile ell a n r ≤ C * Real.exp (-(2*ell)*(peakZ a n r)^2) := by
  obtain ⟨D,hD,hM⟩ := log_master_expansion hell ha hl hlu hu
  have hp := peakRho_pos ha
  have hp1 := peakRho_lt_p ha
  let G := peakG ell a (peakRho a)
  have hA := peak_A_pos hell ha hp hp1
  have hpos (x : ℝ) (hx : x ∈ Icc l u) := hl.trans_le hx.1
  have htp (x : ℝ) (hx : x ∈ Icc l u) := hx.2.trans_lt hu
  obtain ⟨C,hC,hCg⟩ := compact_bound_nonneg (f := peakG ell a)
    (fun x hx => (peak_G_hasDeriv hell ha (hpos x hx) (htp x hx)).continuousAt.continuousWithinAt)
  obtain ⟨L,hL,hCL⟩ := compact_bound_nonneg (f := peakH ell a)
    (fun x hx => (peakSmoothH hell ha (hpos x hx) (htp x hx) 1).continuousAt.continuousWithinAt)
  refine ⟨Real.exp (C+L+D-G),(Real.exp_pos _).le,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hM] with n hn hN
  intro r ht
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by linarith
  let t := (r:ℝ)/n
  have ht1 := (htp t ht).trans (binomP_lt_one ha)
  have hr : r≤n := by exact_mod_cast (div_le_one hn').mp ht1.le
  have hR := ratio_pos hell ha hr
  have hLead : 0 < scaledPeakLead ell a n := by rw [← scaledPeakLead_log ha hell hn']; positivity
  refine ⟨(div_pos hR hLead).le,?_⟩
  have hprof : profile ell a n r =
      Real.exp (Real.log (ratio ell a n r)-peakLogLead ell a n) := by
    unfold profile
    rw [Real.exp_sub,Real.exp_log hR,scaledPeakLead_log ha hell hn']
  rw [hprof,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hLog := (abs_le.mp (hN r ht)).2
  have hG := (abs_le.mp (hCg t ht)).2
  have hH := (abs_le.mp (hCL t ht)).2
  have hL' := div_le_div_of_nonneg_left hL (by norm_num : (0:ℝ)<1) hnR
  have hD' := div_le_div_of_nonneg_left hD (by norm_num : (0:ℝ)<1) (show 1≤(n:ℝ)^2 by nlinarith)
  have hHH := (div_le_div_of_nonneg_right hH hn'.le).trans (by simpa only [div_one] using hL')
  have hDD : D/(n:ℝ)^2≤D := by simpa only [div_one] using hD'
  have hF := mul_le_mul_of_nonneg_left (peak_F_gap ha (hpos t ht) ht1) (mul_pos hell hn').le
  change _ ≤ C+L+D-G+(-(2*ell)*(peakZ a n r)^2)
  rw [← peakZ_nat_sq (show 0<n by omega)]
  unfold peakLogLead G
  linarith

#print axioms gaussian_profile_envelope
end PoweredBinomialRatios
