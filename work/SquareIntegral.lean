import SquareQuotient
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Finset MeasureTheory
open scoped Interval
namespace PoweredBinomialRatios

lemma integral_integer_exponential (m : ℤ) :
    (∫ x in (0:ℝ)..(2*Real.pi), Complex.exp ((m:ℂ)*Complex.I*x)) =
      if m = 0 then ((2*Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · simp [hm]
  · have h : (m:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex h]
    have he : Complex.exp ((m:ℂ)*Complex.I*(↑(2*Real.pi):ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      use m
      push_cast
      ring_nf
    rw [he]; simp

noncomputable def circleBase (a t : ℝ) : ℝ := 1 + a^2 + 2*a*Real.cos t

lemma circleBase_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : 0 ≤ circleBase a t := by
  have h := mul_nonneg ha (show 0 ≤ 1+Real.cos t by linarith [Real.neg_one_le_cos t])
  unfold circleBase
  nlinarith [sq_nonneg (1-a)]

lemma circleBase_complex (a t : ℝ) :
    (circleBase a t : ℂ) =
      (1 + (a:ℂ)*Complex.exp (↑t*Complex.I)) *
      (1 + (a:ℂ)*Complex.exp (-(↑t*Complex.I))) := by
  have hm : Complex.exp (↑t*Complex.I)*Complex.exp (-(↑t*Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hs : Complex.exp (↑t*Complex.I)+Complex.exp (-(↑t*Complex.I)) =
      2*(Real.cos t : ℂ) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  unfold circleBase
  push_cast only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -(a:ℂ)^2*hm - (a:ℂ)*hs

end PoweredBinomialRatios

open Finset MeasureTheory
open scoped Interval
namespace PoweredBinomialRatios

noncomputable def circleCoeff (a : ℝ) (r i : ℕ) : ℂ :=
  (r.choose i : ℂ) * (a:ℂ)^i

lemma circle_expand (a t : ℝ) (r : ℕ) :
    (↑(circleBase a t)^r : ℂ) =
    ∑ i ∈ range (r+1), ∑ j ∈ range (r+1),
      circleCoeff a r i * circleCoeff a r j *
        Complex.exp (((i:ℂ)-(j:ℂ))*Complex.I*t) := by
  rw [circleBase_complex, mul_pow, add_comm (1:ℂ), add_comm (1:ℂ), add_pow, add_pow,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_pow, mul_one, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc]
  have he : Complex.exp (((i:ℂ)-(j:ℂ))*Complex.I*t) =
    Complex.exp ((i:ℂ)*(↑t*Complex.I)) * Complex.exp ((j:ℂ)*(-(↑t*Complex.I))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [he, circleCoeff]
  ring

#print axioms integral_integer_exponential
#print axioms circle_expand
end PoweredBinomialRatios

open Finset MeasureTheory
open scoped Interval
namespace PoweredBinomialRatios

lemma circleCoeff_diag {a : ℝ} (ha : 0 ≤ a) (r i : ℕ) :
    circleCoeff a r i * circleCoeff a r i = (summand 2 a r i : ℂ) := by
  rw [square_summand a ha, circleCoeff]
  push_cast
  rw [← pow_mul, mul_comm 2 i, pow_mul]
  ring

theorem square_moment_integral {a : ℝ} (ha : 0 ≤ a) (r : ℕ) :
    (∫ x in (0:ℝ)..(2*Real.pi), circleBase a x ^ r) = (2*Real.pi) * fullSum 2 a r := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast only [Complex.ofReal_pow,Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp_rw [circle_expand]
  have hcont (i j : ℕ) : Continuous (fun x : ℝ => circleCoeff a r i * circleCoeff a r j *
      Complex.exp (((i:ℂ)-(j:ℂ))*Complex.I*x)) := by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ fun j _ => hcont i j).intervalIntegrable _ _)]
  have hf (i j : ℕ) : (∫ x in (0:ℝ)..(2*Real.pi), circleCoeff a r i * circleCoeff a r j *
      Complex.exp (((i:ℂ)-(j:ℂ))*Complex.I*x)) =
      if j=i then ((2*Real.pi : ℝ) : ℂ) * (summand 2 a r i : ℂ) else 0 := by
    rw [intervalIntegral.integral_const_mul]
    have he := integral_integer_exponential ((i:ℤ)-(j:ℤ))
    push_cast at he
    rw [he]
    by_cases h : j=i
    · subst j
      simp only [sub_self, if_true]
      rw [circleCoeff_diag ha]
      push_cast
      ring_nf
    · have hn : (i:ℤ)-(j:ℤ) ≠ 0 := by omega
      simp [hn,h]
  conv_lhs =>
    arg 2
    intro i
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont i j).intervalIntegrable _ _)]
  simp_rw [hf]
  simp only [Finset.sum_ite_eq', fullSum, rowPrefix, Complex.ofReal_sum, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simp [hi]

#print axioms square_moment_integral
end PoweredBinomialRatios
