import DistributionProfile
import CubicTaylor

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def peakOdd (ell a z : ℝ) :=
  peakGSlope ell a (peakRho a)*z+ell*deriv peakFpp (peakRho a)/6*z^3

theorem local_log_cubic_bound {a ell l u : ℝ} (ha : 0 < a) (hell : 0 < ell)
    (hl : 0 < l) (hρ : peakRho a ∈ Icc l u) (hu : u < binomP a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (r:ℝ)/n ∈ Icc l u →
      |Real.log (profile ell a n r)+(peakZ a n r)^2/(2*peakSigma2 ell a) -
        peakOdd ell a (peakZ a n r)*mesh n| ≤ C*(1+|peakZ a n r|^4)*(mesh n)^2 := by
  let ρ := peakRho a
  let σ := peakSigma2 ell a
  have hσ : 0 < σ := peakSigma2_pos ha hell
  have hpos (x : ℝ) (hx : x ∈ Icc l u) := hl.trans_le hx.1
  have htp (x : ℝ) (hx : x ∈ Icc l u) := hx.2.trans_lt hu
  have ht1 (x : ℝ) (hx : x ∈ Icc l u) := (htp x hx).trans (binomP_lt_one ha)
  obtain ⟨B,hB,hM⟩ := log_master_expansion hell ha hl (hρ.1.trans hρ.2) hu
  have hf (x : ℝ) (hx : x ∈ Icc l u) := peakSmoothFpp (hpos x hx) (ht1 x hx) 3
  obtain ⟨L,hL,hL'⟩ := derivative_bounds_compact (f := deriv peakFpp) (fun x hx => (hf x hx).derivWithin (by norm_num))
  obtain ⟨J,hJ,hJ'⟩ := derivative_bounds_compact (f := peakGSlope ell a) (fun x hx =>
    peakSmoothGSlope hell ha (hpos x hx) (htp x hx) 2)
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
  have hF := third_taylor_unordered (x := ρ) (y := t) hρ ht hL
    (fun x hx => peak_F_hasDeriv ha (hpos x hx) (ht1 x hx))
    (fun x hx => peak_slope_hasDeriv a (hpos x hx) (ht1 x hx))
    (fun x hx => ((hf x hx).differentiableAt (by norm_num)).hasDerivAt)
    (fun x hx => (((hf x hx).derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt) hL'
  rw [show peakSlope a ρ = 0 from peak_slope_zero ha,zero_mul,sub_zero,
    show peakF a ρ=Real.log (peakBase a) from peak_F_value ha] at hF
  have hG := first_taylor_unordered (x := ρ) (y := t) hρ ht hJ
    (fun x hx => peak_G_hasDeriv hell ha (hpos x hx) (htp x hx))
    (fun x hx => ((peakSmoothGSlope hell ha (hpos x hx) (htp x hx) 2).differentiableAt (by norm_num)).hasDerivAt) hJ'
  let A := ell*(n:ℝ)*(peakF a t-Real.log (peakBase a)-peakFpp ρ/2*(t-ρ)^2-deriv peakFpp ρ/6*(t-ρ)^3)
  let G := peakG ell a t-peakG ell a ρ-peakGSlope ell a ρ*(t-ρ)
  let H := peakH ell a t/(n:ℝ)
  let E := Real.log (ratio ell a n r) -
    (ell*(n:ℝ)*peakF a t+peakG ell a t-Real.log (Real.sqrt n)+H)
  have hA : |A|≤ell*L*|z|^4*e^2 := by
    dsimp [A]
    rw [abs_mul,abs_of_pos (mul_pos hell hn')]
    refine (mul_le_mul_of_nonneg_left hF (mul_nonneg hell.le hn'.le)).trans_eq ?_
    rw [hTe,abs_mul,abs_of_pos he,mul_pow]
    calc
      _ = ell*L*|z|^4*e^2*((n:ℝ)*e^2) := by ring
      _ = _ := by rw [heN,mul_one]
  have hG' : |G|≤J*|z|^2 * e^2 := by
    have h := hG
    rw [← sq_abs (t-ρ),hTe,abs_mul,abs_of_pos he,mul_pow] at h
    dsimp only [G]
    rw [hTe]
    exact h.trans_eq (by ring)
  have hE : |E|≤B/(n:ℝ)^2 := hN r ht
  have hInv : 1/(n:ℝ)=e^2 := (div_eq_iff hn'.ne').mpr (by linarith [mul_comm (n:ℝ) (e^2)])
  have e4 : e^4≤e^2 := pow_le_pow_of_le_one he.le he1 (by decide : 2≤4)
  have hH : |H|≤K*e^2 := by
    dsimp [H]
    rw [abs_div,abs_of_pos hn']
    have h := div_le_div_of_nonneg_right (hK' t ht) hn'.le
    refine h.trans ?_
    rw [div_eq_mul_one_div,hInv]
  have hE' : |E|≤B*e^2 := by
    rw [div_eq_mul_one_div,show 1/(n:ℝ)^2=e^4 by rw [← one_div_pow,hInv]; ring] at hE
    exact hE.trans (mul_le_mul_of_nonneg_left e4 hB)
  have hD : ell*(n:ℝ)*(peakFpp ρ/2*(t-ρ)^2)=-z^2/(2*σ) := by
    rw [show ell*(n:ℝ)*(peakFpp ρ/2*(t-ρ)^2)=(ell*peakFpp ρ)/2*((n:ℝ)*(t-ρ)^2) by ring,
      fpp_sigma_identity ha hell,peakZ_nat_sq hn0]
    change -σ⁻¹/2*z^2=_
    ring
  have hL0 : 0<scaledPeakLead ell a n := by rw [← scaledPeakLead_log ha hell hn']; positivity
  have hCube : ell*(n:ℝ)*(deriv peakFpp ρ/6*(t-ρ)^3) =
      ell*deriv peakFpp ρ/6*z^3*e := by
    rw [hTe]
    linear_combination (norm := ring) (ell*deriv peakFpp ρ/6*z^3*e)*heN
  have hEq : Real.log (profile ell a n r)+z^2/(2*σ)-peakOdd ell a z*e=E+A+G+H := by
    unfold profile
    rw [Real.log_div (ratio_pos hell ha hr).ne' hL0.ne',← scaledPeakLead_log ha hell hn',Real.log_exp]
    linear_combination (norm := (dsimp [peakLogLead,peakOdd,E,A,G,H,ρ] at *; rw [hTe]; ring)) hD + hCube
  rw [hEq]
  have hZ : |z|^2≤1+|z|^4 := by
    by_cases h : |z|≤1
    · have h2 := pow_le_pow_left₀ (abs_nonneg z) h 2
      linarith [pow_nonneg (abs_nonneg z) 4]
    · have hh := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (by decide : 2≤4)
      
      linarith
  have hPos : 1 ≤ 1+|z|^4 := le_add_of_nonneg_right (pow_nonneg (abs_nonneg z) _)
  have hadd {x y u v : ℝ} (h₁ : |x|≤u) (h₂ : |y|≤v) : |x+y|≤u+v :=
    (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hS := hadd (hadd (hadd hE' hA) (hG'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hZ hJ) (sq_nonneg e)))) hH
  refine hS.trans ?_
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPos (show 0≤B+K by positivity)) (sq_nonneg e)
  have h'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show |z|^4≤1+|z|^4 by linarith)
    (show 0≤ell*L by positivity)) (sq_nonneg e)
  nlinarith only [h',h'']

#print axioms local_log_cubic_bound
end PoweredBinomialRatios
