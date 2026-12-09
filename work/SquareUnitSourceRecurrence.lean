import SquareUnitAdjacent
import Mathlib.Algebra.Polynomial.Eval.Defs

open Finset Polynomial

namespace PoweredBinomialRatios

noncomputable def sourcePeakY : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => (X+C (1-(k:ℝ)))^2 * sourcePeakY k

noncomputable def sourcePeakX : ℕ → ℝ[X]
  | 0 => X+1
  | k+1 => (C 2*X+C (k:ℝ))^2 * sourcePeakX k - (C 3*X+1)*sourcePeakY (k+1)

theorem sourcePeakY_positive (q k : ℕ) (hk : k ≤ q+1) :
    0 < (sourcePeakY k).eval (q:ℝ) := by
  induction k with
  | zero => simp [sourcePeakY]
  | succ k ih =>
    simp only [sourcePeakY, eval_mul, eval_pow, eval_add, eval_X, eval_C]
    have hk' : (k:ℝ) ≤ q := by exact_mod_cast (show k ≤ q by omega)
    exact mul_pos (sq_pos_of_pos (by linarith)) (ih (by omega))

theorem square_choose_succ_ratio (n j : ℕ) (hj : j < n) :
    (n.choose (j+1):ℝ)^2 =
      (((n:ℝ)-j)/((j:ℝ)+1))^2 * (n.choose j:ℝ)^2 := by
  have h := summand_succ_ratio (ell := (2:ℝ)) (a := (1:ℝ)) zero_lt_one hj
  have hnz := (summand_pos (by norm_num : (0:ℝ)<2) zero_lt_one hj.le).ne'
  have hh := (div_eq_iff hnz).mp h
  simpa [square_summand 1 zero_le_one, Real.rpow_natCast, Nat.cast_sub hj.le] using hh

/-- Equation (2.13) of Byun–Poznanović, with a half-open finite sum so the
last sum is empty at k = q + 1. -/
theorem square_source_descent_recurrence (q k : ℕ) (hq : 0 < q) (hk : k ≤ q+1) :
    ((q:ℝ)+1)*((3*q).choose (q+1):ℝ)^2 <
        (3*(q:ℝ)+1)*∑ i ∈ range (q+1), ((3*q).choose i:ℝ)^2 ↔
      ((sourcePeakX k).eval (q:ℝ)/(sourcePeakY k).eval (q:ℝ))*
        ((3*q).choose (q+1-k):ℝ)^2 <
        (3*(q:ℝ)+1)*∑ i ∈ range (q+1-k), ((3*q).choose i:ℝ)^2 := by
  induction k with
  | zero => simp [sourcePeakX, sourcePeakY]
  | succ k ih =>
    have hkq : k ≤ q := by omega
    rw [ih (by omega)]
    let j := q-k
    have hj : j < 3*q := by dsimp [j]; omega
    have ha : q+1-k=j+1 := by dsimp [j]; omega
    have hb : q+1-(k+1)=j := by dsimp [j]; omega
    have hjR : (j:ℝ) = (q:ℝ)-k := by dsimp [j]; exact Nat.cast_sub hkq
    have cq : (0:ℝ)<q := by exact_mod_cast hq
    have ck : (k:ℝ)≤q := by exact_mod_cast hkq
    have hden : 0 < (q:ℝ)+1-k := by linarith
    have hY := sourcePeakY_positive q k (by omega)
    have hr := square_choose_succ_ratio (3*q) j hj
    have hr' : ((3*q).choose (j+1):ℝ)^2 =
        ((2*(q:ℝ)+k)/((q:ℝ)+1-k))^2*((3*q).choose j:ℝ)^2 := by
      have hn : ((3*q:ℕ):ℝ)-(j:ℝ) = 2*(q:ℝ)+k := by
        rw [Nat.cast_mul, Nat.cast_ofNat, hjR]
        ring
      have hd : (j:ℝ)+1 = (q:ℝ)+1-k := by rw [hjR]; ring
      simpa only [hn, hd] using hr
    rw [ha, hb, sum_range_succ, hr']
    have hcoeff : (sourcePeakX k).eval (q:ℝ)/(sourcePeakY k).eval (q:ℝ) *
          ((2*(q:ℝ)+k)/((q:ℝ)+1-k))^2-(3*(q:ℝ)+1) =
        (sourcePeakX (k+1)).eval (q:ℝ)/(sourcePeakY (k+1)).eval (q:ℝ) := by
      simp only [sourcePeakX, sourcePeakY, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X,
        eval_one]
      have he : (q:ℝ)+(1-(k:ℝ)) = (q:ℝ)+1-k := by ring
      rw [he]
      field_simp [hY.ne', hden.ne']
    rw [← hcoeff]
    constructor <;> intro h <;> linarith only [h]

theorem square_source_descent_at_last (q : ℕ) (hq : 0 < q) :
    0 > (sourcePeakX (q+1)).eval (q:ℝ) ↔
      ratio 2 1 (3*q) (q+1) < ratio 2 1 (3*q) q := by
  rw [square_unit_adjacent_falls_iff]
  have hrow : ∀ j : ℕ, summand 2 1 (3*q) j = ((3*q).choose j:ℝ)^2 := by
    intro j
    simp [square_summand 1 zero_le_one]
  simp_rw [rowPrefix, hrow]
  rw [square_source_descent_recurrence q (q+1) hq le_rfl]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one,
    range_zero, sum_empty, mul_zero]
  rw [div_lt_iff₀ (sourcePeakY_positive q (q+1) le_rfl), zero_mul]

#print axioms sourcePeakY_positive
#print axioms square_source_descent_recurrence
#print axioms square_source_descent_at_last
end PoweredBinomialRatios
