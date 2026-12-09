import UniformTaylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set
namespace PoweredBinomialRatios

lemma peakSmoothQ {ell a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t < 1)
    (k : ℕ) : ContDiffAt ℝ k (endpointQt ell a) t := by
  have h₁ := sub_pos.mpr ht1
  have h : ContDiffAt ℝ k (fun x : ℝ => x/(1-x)/a) t := by
    exact ((contDiffAt_id.div (by fun_prop) h₁.ne')).div_const a
  exact h.rpow_const_of_ne (div_pos (div_pos ht h₁) ha).ne'

lemma peakSmoothGSlope {ell a t : ℝ} (hell : 0 < ell) (ha : 0 < a)
    (ht : 0 < t) (htp : t < binomP a) (k : ℕ) :
    ContDiffAt ℝ k (peakGSlope ell a) t := by
  have ht1 := htp.trans (binomP_lt_one ha)
  have hq := sub_pos.mpr (endpointQt_lt_one hell ha ht htp)
  have h1 := sub_pos.mpr ht1
  have H := peakSmoothQ (ell := ell) ha ht ht1 k
  have htI : ContDiffAt ℝ k (fun x : ℝ => x) t := contDiffAt_id
  have htII : ContDiffAt ℝ k (fun x : ℝ => 1-x) t := contDiffAt_const.sub htI
  have hA : ContDiffAt ℝ k (fun x : ℝ => -1/(2*x)) t :=
    contDiffAt_const.div (contDiffAt_const.mul htI) (mul_ne_zero (by norm_num) ht.ne')
  have hB : ContDiffAt ℝ k (fun x : ℝ => ell/(2*(1-x))) t :=
    contDiffAt_const.div (contDiffAt_const.mul htII) (mul_ne_zero (by norm_num) h1.ne')
  have hC : ContDiffAt ℝ k (fun x => ell*endpointQt ell a x/((1-endpointQt ell a x)*x*(1-x))) t :=
    (contDiffAt_const.mul H).div (((contDiffAt_const.sub H).mul htI).mul htII)
      (mul_ne_zero (mul_ne_zero hq.ne' ht.ne') h1.ne')
  exact (hA.add hB).add hC

lemma peakSmoothH {ell a t : ℝ} (hell : 0 < ell) (ha : 0 < a)
    (ht : 0 < t) (htp : t < binomP a) (k : ℕ) :
    ContDiffAt ℝ k (peakH ell a) t := by
  have ht1 := htp.trans (binomP_lt_one ha)
  have hq := sub_pos.mpr (endpointQt_lt_one hell ha ht htp)
  have h1 := sub_pos.mpr ht1
  have H := peakSmoothQ (ell := ell) ha ht ht1 k
  have htI : ContDiffAt ℝ k (fun x : ℝ => x) t := contDiffAt_id
  have htII : ContDiffAt ℝ k (fun x : ℝ => 1-x) t := contDiffAt_const.sub htI
  have hA : ContDiffAt ℝ k (terminalCorrection ell) t :=
    (contDiffAt_const.mul (contDiffAt_const.sub
      (contDiffAt_const.div (htI.mul htII) (mul_ne_zero ht.ne' h1.ne')))).div_const 12
  have hB : ContDiffAt ℝ k (endpointE₁ ell a) t :=
    (contDiffAt_const.mul ((H.pow 2 |>.div htI ht.ne').add (H.div htII h1.ne'))).div
      ((contDiffAt_const.sub H).pow 2) (pow_ne_zero _ hq.ne')
  exact (hA.add hB).sub (contDiffAt_const.div htI ht.ne')

lemma peakSmoothFpp {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (k : ℕ) :
    ContDiffAt ℝ k (fun x : ℝ => -1/(x*(1-x))) t := by
  exact contDiffAt_const.div (by fun_prop) (mul_ne_zero ht.ne' (sub_pos.mpr ht1).ne')

lemma derivative_bounds_compact {f : ℝ → ℝ} {l u : ℝ} (h : ∀ t ∈ Icc l u, ContDiffAt ℝ 2 f t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc l u, |deriv f t| ≤ C := by
  apply compact_bound_nonneg
  intro t ht
  have hs : ContDiffAt ℝ 1 (deriv f) t := (h t ht).derivWithin (by norm_num)
  exact hs.continuousAt.continuousWithinAt

#print axioms peakSmoothGSlope
#print axioms peakSmoothH
end PoweredBinomialRatios
