import SquareUnitSourceRecurrence
import Mathlib.Algebra.Polynomial.Eval.Degree

set_option autoImplicit false
open Finset Polynomial
namespace PoweredBinomialRatios

noncomputable def squareSourceCoeff (p : ℝ[X]) (j : ℤ) : ℝ :=
  if j < 0 then 0 else p.coeff j.toNat

noncomputable def sourcePeakA (n : ℕ) (j : ℤ) : ℝ :=
  -squareSourceCoeff (sourcePeakX n) j

noncomputable def sourcePeakB (n : ℕ) (j : ℤ) : ℝ :=
  squareSourceCoeff (sourcePeakY n) j

theorem squareSourceCoeff_neg_index (p : ℝ[X]) {j : ℤ} (h : j < 0) :
    squareSourceCoeff p j = 0 := by simp [squareSourceCoeff, h]

private theorem squareSourceCoeff_add (f g : ℝ[X]) (j : ℤ) :
    squareSourceCoeff (f+g) j = squareSourceCoeff f j + squareSourceCoeff g j := by
  by_cases h : j < 0 <;> simp [squareSourceCoeff, h, Polynomial.coeff_add]

private theorem squareSourceCoeff_sub (f g : ℝ[X]) (j : ℤ) :
    squareSourceCoeff (f-g) j = squareSourceCoeff f j - squareSourceCoeff g j := by
  by_cases h : j < 0 <;> simp [squareSourceCoeff, h, Polynomial.coeff_sub]

private theorem squareSourceCoeff_shift (p : ℝ[X]) (c : ℝ) (k : ℕ) (j : ℤ) :
    squareSourceCoeff (C c * (X^k*p)) j = c * squareSourceCoeff p (j-k) := by
  by_cases h : j < 0
  · have h' : j-(k:ℤ) < 0 := by omega
    simp [squareSourceCoeff, h, h']
  · have hj : (j.toNat:ℤ) = j := Int.toNat_of_nonneg (by omega)
    by_cases hk : j < (k:ℤ)
    · have hs : ¬k ≤ j.toNat := by omega
      have h' : j-(k:ℤ) < 0 := by omega
      simp [squareSourceCoeff, h, h', coeff_C_mul, coeff_X_pow_mul', hs]
    · have hs : k ≤ j.toNat := by omega
      have h' : ¬j-(k:ℤ) < 0 := by omega
      have he : (j-(k:ℤ)).toNat = j.toNat-k := by omega
      simp [squareSourceCoeff, h, h', coeff_C_mul, coeff_X_pow_mul', hs, he]

private theorem squareSourceCoeff_quadratic (p : ℝ[X]) (a b : ℝ) (j : ℤ) :
    squareSourceCoeff ((C a*X+C b)^2*p) j =
      a^2*squareSourceCoeff p (j-2) + (2*a*b)*squareSourceCoeff p (j-1) +
      b^2*squareSourceCoeff p j := by
  have he : (C a*X+C b)^2*p =
      C (a^2)*(X^2*p)+C (2*a*b)*(X^1*p)+C (b^2)*(X^0*p) := by
    simp only [map_mul, map_pow, map_ofNat, pow_zero, one_mul, pow_one]
    ring
  rw [he, squareSourceCoeff_add, squareSourceCoeff_add]
  rw [squareSourceCoeff_shift p (a^2) 2 j, squareSourceCoeff_shift p (2*a*b) 1 j,
    squareSourceCoeff_shift p (b^2) 0 j]
  norm_num

private theorem squareSourceCoeff_linear (p : ℝ[X]) (j : ℤ) :
    squareSourceCoeff ((C 3*X+1)*p) j =
      3*squareSourceCoeff p (j-1)+squareSourceCoeff p j := by
  have he : (C 3*X+1)*p = C 3*(X^1*p)+C 1*(X^0*p) := by simp [add_mul, mul_assoc]
  rw [he, squareSourceCoeff_add]
  rw [squareSourceCoeff_shift p 3 1 j, squareSourceCoeff_shift p 1 0 j]
  norm_num

/-- The literal coefficient recurrence (2.14)–(2.17), extended by zero below index zero. -/
theorem sourcePeakB_succ (n : ℕ) (j : ℤ) :
    sourcePeakB (n+1) j = sourcePeakB n (j-2) - (2*(n:ℝ)-2)*sourcePeakB n (j-1) +
      ((n:ℝ)-1)^2*sourcePeakB n j := by
  unfold sourcePeakB
  rw [sourcePeakY]
  have h : X + C (1-(n:ℝ)) = C 1*X + C (1-(n:ℝ)) := by simp
  rw [h, squareSourceCoeff_quadratic]
  ring

/-- (2.18)–(2.22) in a single recurrence; extending A by the negative of every actual X
coefficient means the monic coefficient contributes as A(n,2n+1) = −1. -/
theorem sourcePeakA_succ (n : ℕ) (j : ℤ) :
    sourcePeakA (n+1) j = 4*sourcePeakA n (j-2) + 4*(n:ℝ)*sourcePeakA n (j-1) +
      (n:ℝ)^2*sourcePeakA n j + (sourcePeakB (n+1) j + 3*sourcePeakB (n+1) (j-1)) := by
  unfold sourcePeakA sourcePeakB
  rw [sourcePeakX, squareSourceCoeff_sub, squareSourceCoeff_quadratic, squareSourceCoeff_linear]
  ring

theorem sourcePeakB_high (n : ℕ) (j : ℤ) (h : 2*(n:ℤ) < j) : sourcePeakB n j = 0 := by
  induction n generalizing j with
  | zero =>
    have hj : 0 < j := by simpa using h
    have hn : j.toNat ≠ 0 := by omega
    simp [sourcePeakB, squareSourceCoeff, sourcePeakY, not_lt.mpr hj.le, coeff_one, hn]
  | succ n ih =>
    rw [sourcePeakB_succ, ih (j-2) (by omega), ih (j-1) (by omega), ih j (by omega)]
    ring

theorem sourcePeakB_lead (n : ℕ) : sourcePeakB n (2*(n:ℤ)) = 1 := by
  induction n with
  | zero => norm_num [sourcePeakB, squareSourceCoeff, sourcePeakY]
  | succ n ih =>
    rw [sourcePeakB_succ, show 2*((n+1:ℕ):ℤ)-2 = 2*(n:ℤ) by omega, ih,
      sourcePeakB_high _ _ (by omega), sourcePeakB_high _ _ (by omega)]
    ring

theorem sourcePeakA_high (n : ℕ) (j : ℤ) (h : 2*(n:ℤ)+1 < j) : sourcePeakA n j = 0 := by
  induction n generalizing j with
  | zero =>
    have hj : 1 < j := by simpa using h
    have hn0 : j.toNat ≠ 0 := by omega
    have hn1 : j.toNat ≠ 1 := by omega
    simp [sourcePeakA, squareSourceCoeff, sourcePeakX, not_lt.mpr (by omega : 0 ≤ j),
      coeff_X, coeff_one, hn0, Ne.symm hn1]
  | succ n ih =>
    rw [sourcePeakA_succ, ih (j-2) (by omega), ih (j-1) (by omega), ih j (by omega),
      sourcePeakB_high _ _ (by omega), sourcePeakB_high _ _ (by omega)]
    ring

theorem sourcePeakA_lead (n : ℕ) : sourcePeakA n (2*(n:ℤ)+1) = -1 := by
  induction n with
  | zero => norm_num [sourcePeakA, squareSourceCoeff, sourcePeakX, coeff_one]
  | succ n ih =>
    rw [sourcePeakA_succ, show 2*((n+1:ℕ):ℤ)+1-2 = 2*(n:ℤ)+1 by omega, ih,
      sourcePeakA_high _ _ (by omega), sourcePeakA_high _ _ (by omega),
      sourcePeakB_high _ _ (by omega),
      show 2*((n+1:ℕ):ℤ)+1-1 = 2*((n+1:ℕ):ℤ) by omega, sourcePeakB_lead]
    ring

/-- The exact monic X and its negative lower coefficients, evaluated without a replacement polynomial. -/
theorem sourcePeakX_eval_charge (n : ℕ) (t : ℝ) :
    (sourcePeakX n).eval t = t^(2*n+1) -
      ∑ i ∈ range (2*n+1), sourcePeakA n (i:ℤ)*t^i := by
  have hd : (sourcePeakX n).natDegree ≤ 2*n+1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h := sourcePeakA_high n (k:ℤ) (by omega)
    simpa [sourcePeakA, squareSourceCoeff] using h
  rw [eval_eq_sum_range' (show (sourcePeakX n).natDegree < (2*n+1)+1 by omega), sum_range_succ]
  have hl := sourcePeakA_lead n
  have hl' : (sourcePeakX n).coeff (2*n+1) = 1 := by
    have he : 2*(n:ℤ)+1 = ((2*n+1:ℕ):ℤ) := by omega
    rw [he] at hl
    simpa [sourcePeakA, squareSourceCoeff] using hl
  rw [hl', one_mul]
  have hsum : (∑ i ∈ range (2*n+1), sourcePeakA n (i:ℤ)*t^i) =
      -(∑ i ∈ range (2*n+1), (sourcePeakX n).coeff i*t^i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp [sourcePeakA, squareSourceCoeff, not_lt.mpr (Int.natCast_nonneg i)]
  rw [hsum]
  ring

#print axioms sourcePeakB_succ
#print axioms sourcePeakA_succ
#print axioms sourcePeakX_eval_charge
end PoweredBinomialRatios

