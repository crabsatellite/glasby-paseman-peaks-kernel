import GaussianMoments
import LatticeSummation
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open Polynomial Finset
open scoped SchwartzMap FourierTransform ENat
open MeasureTheory
namespace PoweredBinomialRatios

noncomputable def polynomialGaussian (b : ℝ) (P : ℝ[X]) (x : ℝ) :=
  P.eval x * Real.exp (-b*x^2)

noncomputable def gaussianD (b : ℝ) (P : ℝ[X]) : ℝ[X] :=
  P.derivative + C (-2*b)*X*P

lemma gaussian_hasDeriv (b : ℝ) (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (polynomialGaussian b P) (polynomialGaussian b (gaussianD b P) x) x := by
  have h₁ := P.hasDerivAt x
  have h₂ := (((hasDerivAt_id x).pow 2).const_mul (-b)).exp
  convert h₁.mul h₂ using 1
  simp [polynomialGaussian,gaussianD]
  ring

lemma gaussian_iterated (b : ℝ) (P : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (polynomialGaussian b P) = polynomialGaussian b ((gaussianD b)^[n] P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
      exact funext fun x => (gaussian_hasDeriv b _ x).deriv

lemma gaussian_power_bound {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x|^k * Real.exp (-b*x^2) ≤ C := by
  let C : ℝ := 1+(k.factorial:ℝ)/b^k
  refine ⟨C, by positivity,?_⟩
  intro x
  by_cases hx : |x| ≤ 1
  · have hp := pow_le_pow_left₀ (abs_nonneg x) hx k
    rw [one_pow] at hp
    have he : Real.exp (-b*x^2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _))
    have h := mul_le_mul hp he (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 1)
    exact h.trans (by dsimp [C]; linarith [show 0 ≤ (k.factorial:ℝ)/b^k by positivity])
  · have hx' : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have hs : |x| ≤ x^2 := by rw [← sq_abs]; nlinarith
    have hpow := pow_le_pow_left₀ (abs_nonneg x) hs k
    have he := Real.pow_div_factorial_le_exp (b*x^2) (show 0 ≤ b*x^2 by positivity) k
    have he' := (div_le_iff₀ (show 0 < (k.factorial:ℝ) by positivity)).mp he
    rw [mul_pow] at he'
    have hdiv : (x^2)^k ≤ ((k.factorial:ℝ)/b^k)*Real.exp (b*x^2) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos hb k)).mpr
      simpa only [mul_comm] using he'
    calc
      _ ≤ (((k.factorial:ℝ)/b^k)*Real.exp (b*x^2))*Real.exp (-b*x^2) :=
        mul_le_mul_of_nonneg_right (hpow.trans hdiv) (Real.exp_pos _).le
      _ = (k.factorial:ℝ)/b^k := by
        rw [mul_assoc,← Real.exp_add,show b*x^2 + -b*x^2=0 by ring,Real.exp_zero,mul_one]
      _ ≤ C := le_add_of_nonneg_left (by norm_num)

#print axioms gaussian_iterated
#print axioms gaussian_power_bound
end PoweredBinomialRatios

open Polynomial Finset
open scoped SchwartzMap FourierTransform ENat
open MeasureTheory
namespace PoweredBinomialRatios

theorem polynomial_gaussian_weighted_bounded {b : ℝ} (hb : 0 < b) (P : ℝ[X]) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x|^k*|polynomialGaussian b P x| ≤ C := by
  have h (i : ℕ) := gaussian_power_bound hb (k+i)
  choose B hB hbound using h
  refine ⟨∑ i ∈ P.support, |P.coeff i| * B i,?_⟩
  intro x
  unfold polynomialGaussian
  rw [abs_mul,abs_of_pos (Real.exp_pos _),P.eval_eq_sum,Polynomial.sum]
  calc
    _ ≤ |x|^k*((∑ i ∈ P.support, |P.coeff i*x^i|)*Real.exp (-b*x^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le) (by positivity)
    _ = ∑ i ∈ P.support, |P.coeff i| * (|x|^(k+i)*Real.exp (-b*x^2)) := by
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul,abs_pow,pow_add]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i x) (abs_nonneg _)

noncomputable def polynomialGaussianSchwartz {b : ℝ} (hb : 0 < b) (P : ℝ[X]) :
    𝓢(ℝ,ℝ) where
  toFun := polynomialGaussian b P
  smooth' := by
    unfold polynomialGaussian
    have hP : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => P.eval x) := by
      simp_rw [P.eval_eq_sum,Polynomial.sum]
      fun_prop
    have hE : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => Real.exp (-b*x^2)) := by fun_prop
    exact hP.mul hE
  decay' k n := by
    obtain ⟨C,hC⟩ := polynomial_gaussian_weighted_bounded hb ((gaussianD b)^[n] P) k
    refine ⟨C,fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, gaussian_iterated, Real.norm_eq_abs,Real.norm_eq_abs]
    exact hC x

noncomputable def polynomialGaussianComplex {b : ℝ} (hb : 0 < b) (P : ℝ[X]) :
    𝓢(ℝ,ℂ) := (polynomialGaussianSchwartz hb P).postcompCLM Complex.ofRealCLM

theorem gaussian_polynomial_lattice {b : ℝ} (hb : 0 < b) (P : ℝ[X])
    {h : ℝ} (hh : 0 < h) (x : ℝ) {k : ℕ} (hk : 1 < k) :
    ‖(h:ℂ)*(∑' n : ℤ, (polynomialGaussian b P (h*(x+n)):ℂ))-
        (∫ y : ℝ, (polynomialGaussian b P y:ℂ))‖ ≤
      ((SchwartzMap.seminorm ℂ k 0 (𝓕 (polynomialGaussianComplex hb P)))*
        ∑' n : ℤ, |(n:ℝ)|⁻¹^k)*h^k :=
  lattice_schwartz_integral_error (polynomialGaussianComplex hb P) hh x hk

#print axioms gaussian_polynomial_lattice
end PoweredBinomialRatios
