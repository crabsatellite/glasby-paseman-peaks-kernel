import EndpointTaylor
import Mathlib.Algebra.BigOperators.Field

open Finset
namespace PoweredBinomialRatios

lemma sum_index_real (j : ℕ) : (∑ h ∈ range j, (h:ℝ)) = (j:ℝ)*((j:ℝ)-1)/2 := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem endpointLinear_exact (ell : ℝ) (n r j : ℕ) :
    endpointLinear ell n r j =
      ell/2 * ((j:ℝ)*((j:ℝ)-1)/(r:ℝ) +
        (j:ℝ)*((j:ℝ)+1)/((n:ℝ)-(r:ℝ))) := by
  unfold endpointLinear endpointX endpointY
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_add_distrib, sum_index_real, Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul, mul_one]
  ring

lemma endpointLog_abs_le {ell : ℝ} (hell : 0 ≤ ell) {n r j : ℕ} (hr : r < n) (_hj : j ≤ r)
    {d : ℝ} (_hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hx : ∀ h < j, endpointX r h ≤ d) (hy : ∀ h < j, endpointY n r h ≤ d) :
    |endpointLog ell n r j| ≤ 4*ell*(j:ℝ)*d := by
  have hn : (r:ℝ) < n := by exact_mod_cast hr
  have hxn (h : ℕ) : 0 ≤ endpointX r h := by unfold endpointX; positivity
  have hyn (h : ℕ) : 0 ≤ endpointY n r h := by unfold endpointY; positivity
  have hX (h : ℕ) (hh : h < j) : |Real.log (1-endpointX r h)| ≤ 2*d := by
    have h₀ := hxn h
    have h₁ := hx h hh
    have hT := log_sub_linear_bound (x := endpointX r h) (by rw [abs_of_nonneg h₀]; linarith)
    have h₂ := abs_sub (Real.log (1-endpointX r h)+endpointX r h) (endpointX r h)
    rw [add_sub_cancel_right, abs_of_nonneg h₀] at h₂
    nlinarith [mul_nonneg h₀ (show 0 ≤ 1-2*endpointX r h by linarith)]
  have hY (h : ℕ) (hh : h < j) : |Real.log (1+endpointY n r h)| ≤ 2*d := by
    have h₀ := hyn h
    have h₁ := hy h hh
    have hT := log_sub_linear_bound (x := -endpointY n r h) (by rw [abs_neg, abs_of_nonneg h₀]; linarith)
    rw [sub_neg_eq_add, neg_sq] at hT
    have h₂ := abs_add_le (Real.log (1+endpointY n r h)+ -endpointY n r h) (endpointY n r h)
    rw [add_assoc, neg_add_cancel, add_zero, abs_of_nonneg h₀] at h₂
    nlinarith [mul_nonneg h₀ (show 0 ≤ 1-2*endpointY n r h by linarith)]
  unfold endpointLog
  rw [abs_mul, abs_of_nonneg hell]
  calc
    ell * |∑ h ∈ range j, (Real.log (1-endpointX r h)-Real.log (1+endpointY n r h))|
      ≤ ell * ∑ _h ∈ range j, 4*d := by
        apply mul_le_mul_of_nonneg_left _ hell
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro h hh
        exact (abs_sub _ _).trans (by linarith [hX h (mem_range.mp hh), hY h (mem_range.mp hh)])
    _ = _ := by simp; ring

theorem endpoint_product_error_small {ell a : ℝ} (hell : 0 ≤ ell) (ha : 0 < a)
    {n r j : ℕ} (hr : r < n) (hj : j ≤ r) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hx : ∀ h < j, endpointX r h ≤ d) (hy : ∀ h < j, endpointY n r h ≤ d) :
    |backwardProduct ell a n r j - endpointQ ell a n r ^ j * (1-endpointLinear ell n r j)| ≤
      endpointQ ell a n r ^ j * ((4*ell*(j:ℝ)*d)^2 + 4*ell*(j:ℝ)*d^2) := by
  have hn : (r:ℝ) < n := by exact_mod_cast hr
  have hxn (h : ℕ) : 0 ≤ endpointX r h := by unfold endpointX; positivity
  have hyn (h : ℕ) : 0 ≤ endpointY n r h := by unfold endpointY; positivity
  have hq : 0 ≤ endpointQ ell a n r ^ j := by unfold endpointQ; positivity
  have he := exp_nonpos_taylor (endpointLog_nonpos hell hr hj)
  have hnabs := endpointLog_abs_le hell hr hj hd hd' hx hy
  have hs : (endpointLog ell n r j)^2 ≤ (4*ell*(j:ℝ)*d)^2 := by
    rw [← sq_abs (endpointLog ell n r j)]
    exact pow_le_pow_left₀ (abs_nonneg _) hnabs _
  have hl := endpointLog_linear_error hell n r j
    (fun h hh => by rw [abs_of_nonneg (hxn h)]; exact (hx h hh).trans hd')
    (fun h hh => by rw [abs_of_nonneg (hyn h)]; exact (hy h hh).trans hd')
  have hb : 2*ell * (∑ h ∈ range j, ((endpointX r h)^2+(endpointY n r h)^2)) ≤
      4*ell*(j:ℝ)*d^2 := by
    calc
      _ ≤ 2*ell * ∑ _h ∈ range j, 2*d^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro h hh
        have h₁ := pow_le_pow_left₀ (hxn h) (hx h (mem_range.mp hh)) 2
        have h₂ := pow_le_pow_left₀ (hyn h) (hy h (mem_range.mp hh)) 2
        linarith
      _ = _ := by simp; ring
  rw [backwardProduct_normalize ha hr hj, ← mul_sub, abs_mul, abs_of_nonneg hq]
  apply mul_le_mul_of_nonneg_left _ hq
  have h := abs_add_le (Real.exp (endpointLog ell n r j)-1-endpointLog ell n r j)
    (endpointLog ell n r j+endpointLinear ell n r j)
  rw [show Real.exp (endpointLog ell n r j) - (1-endpointLinear ell n r j) =
    (Real.exp (endpointLog ell n r j)-1-endpointLog ell n r j)+
      (endpointLog ell n r j+endpointLinear ell n r j) by ring]
  exact h.trans (add_le_add (he.trans hs) (hl.trans hb))

#print axioms endpointLinear_exact
#print axioms endpoint_product_error_small
end PoweredBinomialRatios

open Finset
namespace PoweredBinomialRatios

/-- Explicit manuscript backward-product expansion on the lower half of the
compact endpoint window. The lower bounds on r and n-r encode compactness. -/
theorem endpoint_product_compact_bound {ell a c : ℝ} (hell : 0 ≤ ell) (ha : 0 < a)
    (hc : 0 < c) {n r j : ℕ} (hr : r < n) (hj : j ≤ r)
    (h₁ : c*(n:ℝ) ≤ r) (h₂ : c*(n:ℝ) ≤ (n:ℝ)-(r:ℝ))
    (hjcut : 2*(j:ℝ) ≤ c*(n:ℝ)) :
    |backwardProduct ell a n r j - endpointQ ell a n r ^ j * (1-endpointLinear ell n r j)| ≤
      endpointQ ell a n r ^ j *
        ((16*ell^2+4*ell)/c^2 * ((j:ℝ)+1)^4 / (n:ℝ)^2) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcn : 0 < c*(n:ℝ) := mul_pos hc hn
  let d := (j:ℝ)/(c*(n:ℝ))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd' : d ≤ 1/2 := (div_le_iff₀ hcn).mpr (by linarith)
  have hx (h : ℕ) (hh : h < j) : endpointX r h ≤ d := by
    have hcast : (h:ℝ) ≤ j := by exact_mod_cast hh.le
    exact (div_le_div_of_nonneg_right hcast (show 0 ≤ (r:ℝ) by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hcn h₁)
  have hy (h : ℕ) (hh : h < j) : endpointY n r h ≤ d := by
    have hcast : (h:ℝ)+1 ≤ j := by exact_mod_cast hh
    exact (div_le_div_of_nonneg_right hcast (show 0 ≤ (n:ℝ)-(r:ℝ) by linarith)).trans
      (div_le_div_of_nonneg_left (by positivity) hcn h₂)
  refine (endpoint_product_error_small hell ha hr hj hd hd' hx hy).trans
    (mul_le_mul_of_nonneg_left ?_ ?_)
  · dsimp [d]
    have hj0 : 0 ≤ (j:ℝ) := by positivity
    have hj3 : (j:ℝ)^3 ≤ ((j:ℝ)+1)^4 := by
      obtain h | h := Nat.eq_zero_or_pos j
      · simp [h]
      · have hpos : (1:ℝ) ≤ j := by exact_mod_cast h
        calc
          (j:ℝ)^3 ≤ (j:ℝ)^4 := by nlinarith [mul_nonneg (pow_nonneg hj0 3) (sub_nonneg.mpr hpos)]
          _ ≤ _ := pow_le_pow_left₀ hj0 (by linarith) _
    have hj4 : (j:ℝ)^4 ≤ ((j:ℝ)+1)^4 := pow_le_pow_left₀ hj0 (by linarith) _
    have he : (4*ell*(j:ℝ)*((j:ℝ)/(c*(n:ℝ))))^2 +
        4*ell*(j:ℝ)*((j:ℝ)/(c*(n:ℝ)))^2 =
        (16*ell^2*(j:ℝ)^4+4*ell*(j:ℝ)^3)/(c*(n:ℝ))^2 := by ring
    rw [he, show (16*ell^2+4*ell)/c^2 * ((j:ℝ)+1)^4 / (n:ℝ)^2 =
      ((16*ell^2+4*ell)*((j:ℝ)+1)^4)/(c*(n:ℝ))^2 by ring]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hj4 (by positivity))
      (mul_le_mul_of_nonneg_left hj3 (by positivity))
  · unfold endpointQ
    have hnr : (r:ℝ) < n := by exact_mod_cast hr
    positivity

#print axioms endpoint_product_compact_bound
end PoweredBinomialRatios
