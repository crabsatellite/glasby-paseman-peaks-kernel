import SquareIntegral

open MeasureTheory
open scoped Interval
namespace PoweredBinomialRatios

/-- The integral Cauchy–Schwarz estimate via the integral of a nonnegative square. -/
theorem square_denominator_logconvex {a : ℝ} (ha : 0 < a) {r : ℕ} (hr : 0 < r) :
    (fullSum 2 a r)^2 ≤ fullSum 2 a (r-1) * fullSum 2 a (r+1) := by
  let d := fullSum 2 a (r-1)
  let e := fullSum 2 a r
  let b := 2*Real.pi
  have hd : 0 < d := denominator_pos (by norm_num) ha
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : Continuous (circleBase a) := by unfold circleBase; fun_prop
  have hi (k : ℕ) : IntervalIntegrable (fun x => circleBase a x ^ k) volume 0 b :=
    (hc.pow k).intervalIntegrable _ _
  have hnonneg := intervalIntegral.integral_nonneg_of_forall (μ := volume) hb.le
    (f := fun x => circleBase a x ^ (r-1) * (d * circleBase a x-e)^2)
    (fun x => mul_nonneg (pow_nonneg (circleBase_nonneg ha.le x) _) (sq_nonneg _))
  have hx (x : ℝ) :
      circleBase a x ^ (r-1) * (d * circleBase a x-e)^2 =
      d^2 * circleBase a x ^ (r+1) - (2*d*e) * circleBase a x ^ r +
        e^2 * circleBase a x ^ (r-1) := by
    have h₁ : r = (r-1)+1 := by omega
    have h₂ : r+1 = (r-1)+2 := by omega
    have hpow₂ : circleBase a x ^ (r+1) = circleBase a x ^ (r-1) * circleBase a x^2 := by
      rw [← pow_add, h₂]
    have hpow₁ : circleBase a x ^ r = circleBase a x ^ (r-1) * circleBase a x := by
      rw [← pow_succ, ← h₁]
    rw [hpow₂, hpow₁]
    ring
  have hf (c : ℝ) (k : ℕ) : IntervalIntegrable (fun x => c*circleBase a x ^ k) volume 0 b :=
    (hi k).const_mul c
  simp_rw [hx] at hnonneg
  rw [intervalIntegral.integral_add ((hf _ _).sub (hf _ _)) (hf _ _),
    intervalIntegral.integral_sub (hf _ _) (hf _ _)] at hnonneg
  simp only [intervalIntegral.integral_const_mul] at hnonneg
  have hm (k : ℕ) : (∫ x in (0:ℝ)..b, circleBase a x ^ k) = b*fullSum 2 a k :=
    square_moment_integral ha.le k
  rw [hm, hm, hm] at hnonneg
  have hfactor : 0 ≤ (b*d)*(d*fullSum 2 a (r+1)-e^2) := by
    calc
      0 ≤ d^2*(b*fullSum 2 a (r+1)) - (2*d*e)*(b*e) + e^2*(b*d) := hnonneg
      _ = _ := by ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hfactor (mul_pos hb hd))

theorem square_strict_logConcavity {a : ℝ} (ha : 0 < a) {n r : ℕ}
    (hr : 0 < r) (hrn : r < n) :
    ratio 2 a n (r-1) * ratio 2 a n (r+1) < (ratio 2 a n r)^2 :=
  ratio_strict_of_denominator (by norm_num) ha hr hrn (square_denominator_logconvex ha hr)

#print axioms square_strict_logConcavity
end PoweredBinomialRatios

namespace PoweredBinomialRatios

lemma next_decreases {a : ℝ} (ha : 0 < a) {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (h : ratio 2 a n r ≤ ratio 2 a n (r-1)) :
    ratio 2 a n (r+1) < ratio 2 a n r := by
  have hp : 0 < ratio 2 a n (r-1) := ratio_pos (by norm_num) ha (by omega)
  have hp' : 0 < ratio 2 a n r := ratio_pos (by norm_num) ha hrn.le
  apply lt_of_mul_lt_mul_left _ hp.le
  calc
    ratio 2 a n (r-1) * ratio 2 a n (r+1) < (ratio 2 a n r)^2 :=
      square_strict_logConcavity ha hr hrn
    _ ≤ ratio 2 a n (r-1) * ratio 2 a n r := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right h hp'.le

theorem five_exact_maximizers {a : ℝ} (ha : 0 < a)
    (hw : a^2 = (Real.sqrt 41-4)/25) :
    ∀ r ≤ 5, ratio 2 a 5 r ≤ ratio 2 a 5 1 ∧
      (ratio 2 a 5 r = ratio 2 a 5 1 ↔ r=1 ∨ r=2) := by
  have h₀ : ratio 2 a 5 0 < ratio 2 a 5 1 := by
    rw [ratio_zero (by norm_num) ha, (five_ratio_one_two a ha.le).1]
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [sq_pos_of_pos ha]
  have h₂ := five_tie a ha.le hw
  have h₃ : ratio 2 a 5 3 < ratio 2 a 5 2 :=
    next_decreases ha (by decide) (by decide) h₂.ge
  have h₄ : ratio 2 a 5 4 < ratio 2 a 5 3 :=
    next_decreases ha (by decide) (by decide) h₃.le
  have h₅ : ratio 2 a 5 5 < ratio 2 a 5 4 :=
    next_decreases ha (by decide) (by decide) h₄.le
  rw [← h₂] at h₃
  intro r hr
  interval_cases r
  · simp [h₀.le,h₀.ne]
  · simp
  · simp [h₂.symm]
  · simp [h₃.le,h₃.ne]
  · have h := h₄.trans h₃
    simp [h.le,h.ne]
  · have h := h₅.trans (h₄.trans h₃)
    simp [h.le,h.ne]

theorem five_tie_weight_exists : ∃ a : ℝ, 0 < a ∧ a^2 = (Real.sqrt 41-4)/25 := by
  have hs : (Real.sqrt 41)^2 = 41 := Real.sq_sqrt (by positivity)
  have hp : 4 < Real.sqrt 41 := by nlinarith [Real.sqrt_nonneg 41]
  refine ⟨Real.sqrt ((Real.sqrt 41-4)/25), Real.sqrt_pos_of_pos (by positivity),
    Real.sq_sqrt (by positivity)⟩
#print axioms five_exact_maximizers
#print axioms five_tie_weight_exists
end PoweredBinomialRatios
