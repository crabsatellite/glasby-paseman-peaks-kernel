import SquareLogConcave
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde

open Finset

namespace PoweredBinomialRatios

theorem square_unit_denominator (r : ℕ) :
    fullSum 2 1 r = (r.centralBinom : ℝ) := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  unfold fullSum rowPrefix
  calc
    _ = ∑ i ∈ range (r+1), ((r.choose i:ℝ)^2) := by
      refine sum_congr rfl (fun i _ => ?_)
      simp [square_summand 1 zero_le_one]
    _ = _ := by exact_mod_cast Nat.sum_range_choose_sq r

theorem square_unit_adjacent_difference (n r : ℕ) :
    ratio 2 1 n (r+1)-ratio 2 1 n r =
      (((r:ℝ)+1)*summand 2 1 n (r+1)-
        (3*(r:ℝ)+1)*rowPrefix (summand 2 1 n) r) /
      (2*(2*(r:ℝ)+1)*(r.centralBinom:ℝ)) := by
  let D : ℝ := r.centralBinom
  let S := rowPrefix (summand 2 1 n) r
  let u := summand 2 1 n (r+1)
  have hR : 0 < (r:ℝ)+1 := by positivity
  have hN : 0 < 2*(2*(r:ℝ)+1) := by positivity
  have hD : 0 < D := by
    dsimp [D]
    rw [← square_unit_denominator]
    exact denominator_pos (by norm_num : (0:ℝ)<2) zero_lt_one
  have hC : ((r:ℝ)+1)*((r+1).centralBinom:ℝ) = 2*(2*(r:ℝ)+1)*D := by
    dsimp [D]
    exact_mod_cast Nat.succ_mul_centralBinom_succ r
  have he : ((r+1).centralBinom:ℝ) = 2*(2*(r:ℝ)+1)*D/((r:ℝ)+1) :=
    (eq_div_iff hR.ne').mpr (by linarith only [hC])
  change rowPrefix (summand 2 1 n) (r+1)/fullSum 2 1 (r+1)-S/fullSum 2 1 r =
    (((r:ℝ)+1)*u-(3*(r:ℝ)+1)*S)/(2*(2*(r:ℝ)+1)*D)
  rw [prefix_succ, square_unit_denominator, square_unit_denominator, he]
  change (S+u)/(2*(2*(r:ℝ)+1)*D/((r:ℝ)+1))-S/D =
    (((r:ℝ)+1)*u-(3*(r:ℝ)+1)*S)/(2*(2*(r:ℝ)+1)*D)
  field_simp [hR.ne', hD.ne', hN.ne']
  ring

theorem square_unit_adjacent_rises_iff (n r : ℕ) :
    ratio 2 1 n r < ratio 2 1 n (r+1) ↔
      (3*(r:ℝ)+1)*rowPrefix (summand 2 1 n) r < ((r:ℝ)+1)*summand 2 1 n (r+1) := by
  have hD : 0 < (r.centralBinom:ℝ) := by
    rw [← square_unit_denominator]
    exact denominator_pos (by norm_num : (0:ℝ)<2) zero_lt_one
  rw [← sub_pos, square_unit_adjacent_difference,
    div_pos_iff_of_pos_right (by positivity), sub_pos]

theorem square_unit_adjacent_falls_iff (n r : ℕ) :
    ratio 2 1 n (r+1) < ratio 2 1 n r ↔
      ((r:ℝ)+1)*summand 2 1 n (r+1) < (3*(r:ℝ)+1)*rowPrefix (summand 2 1 n) r := by
  have hD : 0 < (r.centralBinom:ℝ) := by
    rw [← square_unit_denominator]
    exact denominator_pos (by norm_num : (0:ℝ)<2) zero_lt_one
  rw [← sub_neg, square_unit_adjacent_difference,
    div_lt_iff₀ (by positivity), zero_mul, sub_neg]

#print axioms square_unit_denominator
#print axioms square_unit_adjacent_rises_iff
#print axioms square_unit_adjacent_falls_iff
end PoweredBinomialRatios
