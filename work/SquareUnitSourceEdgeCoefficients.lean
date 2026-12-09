import SquareUnitSourceCoefficients

set_option autoImplicit false
open Polynomial
namespace PoweredBinomialRatios

/-- The next coefficient below the leading Y monomial, Lemma 2.5. -/
theorem sourcePeakB_top1 (n : ℕ) :
    sourcePeakB n (2*(n:ℤ)-1) = 3*(n:ℝ)-(n:ℝ)^2 := by
  induction n with
  | zero => norm_num [sourcePeakB, squareSourceCoeff]
  | succ n ih =>
    rw [sourcePeakB_succ, show 2*((n+1:ℕ):ℤ)-1-2 = 2*(n:ℤ)-1 by omega, ih,
      show 2*((n+1:ℕ):ℤ)-1-1 = 2*(n:ℤ) by omega, sourcePeakB_lead,
      sourcePeakB_high _ _ (by omega)]
    push_cast
    ring

/-- Lemma 2.5, the coefficient two below the leading Y monomial. -/
theorem sourcePeakB_top2 (n : ℕ) :
    sourcePeakB n (2*(n:ℤ)-2) =
      (n:ℝ)/6*(3*(n:ℝ)^3-20*(n:ℝ)^2+36*(n:ℝ)-13) := by
  induction n with
  | zero => norm_num [sourcePeakB, squareSourceCoeff]
  | succ n ih =>
    rw [sourcePeakB_succ, show 2*((n+1:ℕ):ℤ)-2-2 = 2*(n:ℤ)-2 by omega, ih,
      show 2*((n+1:ℕ):ℤ)-2-1 = 2*(n:ℤ)-1 by omega, sourcePeakB_top1,
      show 2*((n+1:ℕ):ℤ)-2 = 2*(n:ℤ) by omega, sourcePeakB_lead]
    push_cast
    ring

/-- Lemma 2.5, the coefficient three below the leading Y monomial. -/
theorem sourcePeakB_top3 (n : ℕ) :
    sourcePeakB n (2*(n:ℤ)-3) =
      -(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*((n:ℝ)^2-5*(n:ℝ)+2)/6 := by
  induction n with
  | zero => norm_num [sourcePeakB, squareSourceCoeff]
  | succ n ih =>
    rw [sourcePeakB_succ, show 2*((n+1:ℕ):ℤ)-3-2 = 2*(n:ℤ)-3 by omega, ih,
      show 2*((n+1:ℕ):ℤ)-3-1 = 2*(n:ℤ)-2 by omega, sourcePeakB_top2,
      show 2*((n+1:ℕ):ℤ)-3 = 2*(n:ℤ)-1 by omega, sourcePeakB_top1]
    push_cast
    ring

private theorem sourcePeakA_top_four (n : ℕ) :
    sourcePeakA n (2*(n:ℤ)) =
      (n:ℝ)^2+(n:ℝ)+(2*(4:ℝ)^n-5)/3 := by
  induction n with
  | zero => norm_num [sourcePeakA, squareSourceCoeff, sourcePeakX]
  | succ n ih =>
    rw [sourcePeakA_succ, show 2*((n+1:ℕ):ℤ)-2 = 2*(n:ℤ) by omega, ih,
      show 2*((n+1:ℕ):ℤ)-1 = 2*(n:ℤ)+1 by omega, sourcePeakA_lead,
      sourcePeakA_high _ _ (by omega), sourcePeakB_lead]
    have hb := sourcePeakB_top1 (n+1)
    rw [show 2*(n:ℤ)+1 = 2*((n+1:ℕ):ℤ)-1 by omega, hb, pow_succ]
    push_cast
    ring

/-- The first expression of Lemma 2.6, for the highest lower coefficient of the same X. -/
theorem sourcePeakA_top (n : ℕ) :
    sourcePeakA n (2*(n:ℤ)) =
      (n:ℝ)^2+(n:ℝ)+((2:ℝ)^(2*n+1)-5)/3 := by
  rw [sourcePeakA_top_four, pow_succ (2:ℝ) (2*n), pow_mul]
  norm_num
  ring

/-- The next expression of Lemma 2.6, used to check the second upper edge of (2.23). -/
theorem sourcePeakA_top_next (n : ℕ) :
    sourcePeakA n (2*(n:ℤ)-1) =
      (3*(n:ℝ)^2-3*(n:ℝ)+29)*(4:ℝ)^n/9 -
      (9*(n:ℝ)^4+12*(n:ℝ)^3+24*(n:ℝ)^2+39*(n:ℝ)+58)/18 := by
  induction n with
  | zero => norm_num [sourcePeakA, squareSourceCoeff]
  | succ n ih =>
    rw [sourcePeakA_succ, show 2*((n+1:ℕ):ℤ)-1-2 = 2*(n:ℤ)-1 by omega, ih,
      show 2*((n+1:ℕ):ℤ)-1-1 = 2*(n:ℤ) by omega, sourcePeakA_top_four,
      sourcePeakB_top1]
    have ha := sourcePeakA_lead n
    have hb := sourcePeakB_top2 (n+1)
    rw [show 2*((n+1:ℕ):ℤ)-1 = 2*(n:ℤ)+1 by omega, ha,
      show 2*(n:ℤ) = 2*((n+1:ℕ):ℤ)-2 by omega, hb, pow_succ]
    push_cast
    ring

#print axioms sourcePeakA_top
#print axioms sourcePeakA_top_next
#print axioms sourcePeakB_top1
#print axioms sourcePeakB_top2
#print axioms sourcePeakB_top3
end PoweredBinomialRatios

