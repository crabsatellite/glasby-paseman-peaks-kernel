import GeometricMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Intervals

open Finset
namespace PoweredBinomialRatios

theorem log_sub_linear_bound {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.log (1-x)+x| ≤ 2*x^2 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by linarith) 1
  norm_num [Finset.sum_range_succ] at h
  rw [add_comm] at h
  refine h.trans ?_
  refine (div_le_iff₀ (show 0 < 1-|x| by linarith)).mpr ?_
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*|x| by linarith)]

theorem exp_nonpos_taylor {x : ℝ} (hx : x ≤ 0) :
    |Real.exp x-1-x| ≤ x^2 := by
  by_cases h : |x| ≤ 1
  · exact Real.abs_exp_sub_one_sub_id_le h
  · rw [abs_of_nonpos hx] at h
    have he : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    have he' : 0 < Real.exp x := Real.exp_pos x
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ -x from neg_nonneg.mpr hx)
      (show 0 ≤ -x-1 by linarith)]

noncomputable def endpointQ (ell a : ℝ) (n r : ℕ) : ℝ :=
  (((r:ℝ)/((n:ℝ)-(r:ℝ)))/a) ^ ell

noncomputable def endpointX (r h : ℕ) : ℝ := (h:ℝ)/r
noncomputable def endpointY (n r h : ℕ) : ℝ := ((h:ℝ)+1)/((n:ℝ)-(r:ℝ))

lemma backwardFactor_normalize {ell a : ℝ} (ha : 0 < a) {n r h : ℕ}
    (hr : r < n) (hh : h < r) :
    backwardFactor ell a n (r-h-1) =
      endpointQ ell a n r * (((1-endpointX r h)/(1+endpointY n r h)):ℝ)^ell := by
  have hn : (r:ℝ) < n := by exact_mod_cast hr
  have hhr : (h:ℝ) < r := by exact_mod_cast hh
  have hR : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hi : r-h-1+1 = r-h := by omega
  have hnum : ((n-(r-h-1):ℕ):ℝ) = (n:ℝ)-(r:ℝ)+(h:ℝ)+1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hh.le]
    push_cast
    ring
  unfold backwardFactor endpointQ endpointX endpointY
  rw [hi, hnum, Nat.cast_sub hh.le]
  have hnr : 0 < (n:ℝ)-(r:ℝ) := sub_pos.mpr hn
  have hhr' : 0 < (r:ℝ)-(h:ℝ) := sub_pos.mpr hhr
  have ha₁ : 0 ≤ (r:ℝ)/((n:ℝ)-(r:ℝ))/a := by positivity
  have ha₂ : 0 ≤ (1-(h:ℝ)/r)/(1+((h:ℝ)+1)/((n:ℝ)-(r:ℝ))) := by
    apply div_nonneg _ (by positivity)
    have := (div_lt_one hR).mpr hhr
    linarith
  change ((((n:ℝ)-(r:ℝ)+(h:ℝ)+1)/((r:ℝ)-(h:ℝ))*a)^ell)⁻¹ = _
  rw [← Real.inv_rpow (by positivity), ← Real.mul_rpow ha₁ ha₂]
  congr 1
  have hc : 0 < (n:ℝ)-(r:ℝ)+(h:ℝ)+1 := by positivity
  field_simp [ha.ne', hnr.ne', hhr'.ne', hR.ne', hc.ne']
  ring

noncomputable def endpointLog (ell : ℝ) (n r j : ℕ) : ℝ :=
  ell * ∑ h ∈ range j, (Real.log (1-endpointX r h)-Real.log (1+endpointY n r h))

theorem backwardProduct_normalize {ell a : ℝ} (ha : 0 < a)
    {n r j : ℕ} (hr : r < n) (hj : j ≤ r) :
    backwardProduct ell a n r j = endpointQ ell a n r ^ j * Real.exp (endpointLog ell n r j) := by
  have hn : (r:ℝ) < n := by exact_mod_cast hr
  have hpos (h : ℕ) (hh : h < j) : 0 < 1-endpointX r h := by
    unfold endpointX
    have hc : (h:ℝ) < r := by exact_mod_cast (show h < r by omega)
    have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    exact sub_pos.mpr ((div_lt_one hp).mpr hc)
  have hpos' (h : ℕ) : 0 < 1+endpointY n r h := by unfold endpointY; positivity
  unfold backwardProduct endpointLog
  rw [mul_sum, Real.exp_sum]
  have hconst : (∏ _h ∈ range j, endpointQ ell a n r) = endpointQ ell a n r ^ j := by simp
  rw [← hconst, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro h hh
  have hh' := Finset.mem_range.mp hh
  rw [backwardFactor_normalize ha hr (Nat.lt_of_lt_of_le hh' hj), ← Real.log_div
    (hpos h hh').ne' (hpos' h).ne', Real.rpow_def_of_pos (div_pos (hpos h hh') (hpos' h)), mul_comm ell]
#print axioms backwardProduct_normalize
end PoweredBinomialRatios

open Finset
namespace PoweredBinomialRatios

theorem log_ratio_linear_bound {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    |Real.log (1-x)-Real.log (1+y)+(x+y)| ≤ 2*(x^2+y^2) := by
  have h := log_sub_linear_bound (x := -y) (by simpa using hy)
  rw [sub_neg_eq_add, neg_sq] at h
  have he : Real.log (1-x)-Real.log (1+y)+(x+y) =
      (Real.log (1-x)+x) - (Real.log (1+y)+ -y) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [log_sub_linear_bound hx])

theorem endpointLog_nonpos {ell : ℝ} (hell : 0 ≤ ell)
    {n r j : ℕ} (hr : r < n) (hj : j ≤ r) :
    endpointLog ell n r j ≤ 0 := by
  have hn : (r:ℝ) < n := by exact_mod_cast hr
  unfold endpointLog
  apply mul_nonpos_of_nonneg_of_nonpos hell
  apply Finset.sum_nonpos
  intro h hh
  have hh' : h < r := (Finset.mem_range.mp hh).trans_le hj
  have hc : (h:ℝ) < r := by exact_mod_cast hh'
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hx : 0 ≤ endpointX r h := by unfold endpointX; positivity
  have hx' : endpointX r h < 1 := (div_lt_one hp).mpr hc
  have hy : 0 ≤ endpointY n r h := by unfold endpointY; positivity
  apply sub_nonpos.mpr
  exact Real.log_le_log (by linarith) (by linarith)

noncomputable def endpointLinear (ell : ℝ) (n r j : ℕ) : ℝ :=
  ell * ∑ h ∈ range j, (endpointX r h+endpointY n r h)

theorem endpointLog_linear_error {ell : ℝ} (hell : 0 ≤ ell) (n r j : ℕ)
    (hx : ∀ h < j, |endpointX r h| ≤ 1/2) (hy : ∀ h < j, |endpointY n r h| ≤ 1/2) :
    |endpointLog ell n r j + endpointLinear ell n r j| ≤
      2*ell * ∑ h ∈ range j, ((endpointX r h)^2+(endpointY n r h)^2) := by
  unfold endpointLog endpointLinear
  rw [← mul_add, ← Finset.sum_add_distrib, abs_mul, abs_of_nonneg hell]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hell)
  rw [mul_comm (2:ℝ) ell, mul_assoc]
  simp only [Finset.mul_sum (a := (2:ℝ))]
  apply mul_le_mul_of_nonneg_left _ hell
  exact Finset.sum_le_sum fun h hh => log_ratio_linear_bound
    (hx h (mem_range.mp hh)) (hy h (mem_range.mp hh))

#print axioms endpointLog_linear_error
end PoweredBinomialRatios
