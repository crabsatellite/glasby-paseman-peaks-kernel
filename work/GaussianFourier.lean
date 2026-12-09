import GaussianSchwartz
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open Polynomial MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform

namespace PoweredBinomialRatios

noncomputable def complexPolynomialGaussian (b : ℝ) (P : ℂ[X]) (x : ℝ) : ℂ :=
  P.eval (x:ℂ) * (Real.exp (-b*x^2) : ℂ)

theorem complexPolynomialGaussian_hasDerivAt (b : ℝ) (P : ℂ[X]) (x : ℝ) :
    HasDerivAt (complexPolynomialGaussian b P)
      (complexPolynomialGaussian b (P.derivative + C (-2*(b:ℂ))*X*P) x) x := by
  have hP := (P.hasDerivAt (x:ℂ)).comp_ofReal
  have hG := ((((hasDerivAt_id x).pow 2).const_mul (-b)).exp).ofReal_comp
  convert hP.mul hG using 1
  simp [complexPolynomialGaussian]
  ring

private theorem fourier_gaussian_constant {b : ℝ} (hb : 0 < b) :
    ((𝓕 (polynomialGaussianComplex hb 1) : 𝓢(ℝ,ℂ)) : ℝ → ℂ) =
      complexPolynomialGaussian (Real.pi^2/b)
        (C (1/((b/Real.pi:ℝ):ℂ)^(1/2:ℂ))) := by
  let β : ℂ := ((b/Real.pi:ℝ):ℂ)
  have hβ : 0 < β.re := by simpa [β] using div_pos hb Real.pi_pos
  have hα : (Real.pi:ℂ)*β = b := by
    simp only [β, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hγ : (Real.pi:ℂ)/β = ((Real.pi^2/b:ℝ):ℂ) := by
    simp only [β, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hb.ne']
  have hF := fourier_gaussian_pi hβ
  have hf : (polynomialGaussianComplex hb 1 : ℝ → ℂ) =
      fun x : ℝ => Complex.exp (-Real.pi*β*x^2) := by
    funext x
    change (polynomialGaussian b 1 x:ℂ) = _
    simp only [polynomialGaussian, eval_one, one_mul, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow]
    rw [show -(Real.pi:ℂ)*β = -(b:ℂ) by simpa only [neg_mul] using congrArg Neg.neg hα, neg_mul]
  rw [SchwartzMap.fourier_coe, hf, hF]
  funext x
  simp only [complexPolynomialGaussian, eval_C, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_pow, neg_div, hγ]
  rfl

private theorem polynomialGaussian_fourier_mul_X {b : ℝ} (hb : 0 < b)
    (P : ℝ[X]) (Q : ℂ[X])
    (h : ((𝓕 (polynomialGaussianComplex hb P) : 𝓢(ℝ,ℂ)) : ℝ → ℂ) =
      complexPolynomialGaussian (Real.pi^2/b) Q) :
    ∃ R : ℂ[X], ((𝓕 (polynomialGaussianComplex hb (X*P)) : 𝓢(ℝ,ℂ)) : ℝ → ℂ) =
      complexPolynomialGaussian (Real.pi^2/b) R := by
  let f := polynomialGaussianComplex hb P
  let g := polynomialGaussianComplex hb (X*P)
  let k : ℂ := -2*Real.pi*Complex.I
  let c : ℝ := Real.pi^2/b
  let Q' := Q.derivative + C (-2*(c:ℂ))*X*Q
  have hk : k ≠ 0 := by dsimp [k]; exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hg (x : ℝ) : g x = (x:ℂ)*f x := by
    change (polynomialGaussian b (X*P) x:ℂ) = (x:ℂ)*(polynomialGaussian b P x:ℂ)
    simp [polynomialGaussian, mul_assoc]
  have hi : Integrable (fun x : ℝ => x • f x) := by
    have he : (fun x : ℝ => x • f x) = (g : ℝ → ℂ) := by
      funext x
      rw [hg, Complex.real_smul]
    rw [he]
    exact g.integrable
  have he : (fun x : ℝ => (-2*Real.pi*Complex.I*x) • f x) =
      ((k • g : 𝓢(ℝ,ℂ)) : ℝ → ℂ) := by
    funext x
    change (-2*Real.pi*Complex.I*x)*f x = k*g x
    rw [hg]
    simp only [k, mul_assoc]
  refine ⟨C k⁻¹*Q', ?_⟩
  funext x
  have hd := (Real.hasDerivAt_fourier f.integrable hi x).deriv
  rw [he, ← SchwartzMap.fourier_coe (k • g), FourierTransform.fourier_smul] at hd
  change deriv ((𝓕 f : 𝓢(ℝ,ℂ)) : ℝ → ℂ) x = k*(𝓕 g) x at hd
  rw [show ((𝓕 f : 𝓢(ℝ,ℂ)) : ℝ → ℂ) = complexPolynomialGaussian c Q from h,
    (complexPolynomialGaussian_hasDerivAt c Q x).deriv] at hd
  change (𝓕 g) x = _
  calc
    _ = complexPolynomialGaussian c Q' x / k := by
      apply (eq_div_iff hk).mpr
      rw [mul_comm]
      exact hd.symm
    _ = _ := by
      change complexPolynomialGaussian c Q' x / k = complexPolynomialGaussian c (C k⁻¹*Q') x
      simp only [complexPolynomialGaussian, eval_mul, eval_C, div_eq_mul_inv]
      ring

theorem polynomialGaussian_fourier_shape {b : ℝ} (hb : 0 < b) (P : ℝ[X]) :
    ∃ Q : ℂ[X], ((𝓕 (polynomialGaussianComplex hb P) : 𝓢(ℝ,ℂ)) : ℝ → ℂ) =
      complexPolynomialGaussian (Real.pi^2/b) Q := by
  induction P using Polynomial.induction_on with
  | C a =>
    have he : polynomialGaussianComplex hb (C a) =
        (a:ℂ) • polynomialGaussianComplex hb 1 := by
      ext x
      change (polynomialGaussian b (C a) x:ℂ) = (a:ℂ)*(polynomialGaussian b 1 x:ℂ)
      simp [polynomialGaussian]
    refine ⟨C ((a:ℂ)*(1/((b/Real.pi:ℝ):ℂ)^(1/2:ℂ))), ?_⟩
    rw [he, FourierTransform.fourier_smul]
    funext x
    have hg := congrFun (fourier_gaussian_constant hb) x
    change (a:ℂ)*(𝓕 (polynomialGaussianComplex hb 1)) x = _
    rw [hg]
    simp [complexPolynomialGaussian, mul_assoc]
  | add P₁ P₂ h₁ h₂ =>
    obtain ⟨Q₁, h₁⟩ := h₁
    obtain ⟨Q₂, h₂⟩ := h₂
    have he : polynomialGaussianComplex hb (P₁+P₂) =
        polynomialGaussianComplex hb P₁+polynomialGaussianComplex hb P₂ := by
      ext x
      change (polynomialGaussian b (P₁+P₂) x:ℂ) =
        (polynomialGaussian b P₁ x:ℂ)+(polynomialGaussian b P₂ x:ℂ)
      simp [polynomialGaussian, add_mul]
    refine ⟨Q₁+Q₂, ?_⟩
    rw [he, FourierTransform.fourier_add]
    funext x
    change (𝓕 (polynomialGaussianComplex hb P₁)) x+(𝓕 (polynomialGaussianComplex hb P₂)) x = _
    rw [congrFun h₁ x, congrFun h₂ x]
    simp [complexPolynomialGaussian, add_mul]
  | monomial n a h =>
    obtain ⟨Q, hQ⟩ := h
    simpa only [pow_succ, mul_left_comm, mul_comm, mul_assoc] using
      polynomialGaussian_fourier_mul_X hb (C a*X^n) Q hQ

theorem polynomialGaussian_fourier_exponential_bound {b : ℝ} (hb : 0 < b) (P : ℝ[X]) :
    ∃ C ≥ 0, ∀ x : ℝ,
      ‖(𝓕 (polynomialGaussianComplex hb P)) x‖ ≤ C*Real.exp (-(Real.pi^2/(2*b))*x^2) := by
  obtain ⟨Q, hQ⟩ := polynomialGaussian_fourier_shape hb P
  let d : ℝ := Real.pi^2/(2*b)
  have hd : 0 < d := by dsimp [d]; positivity [Real.pi_pos]
  have hpos (i : ℕ) := gaussian_power_bound hd i
  choose B hB hBd using hpos
  refine ⟨∑ i ∈ Q.support, ‖Q.coeff i‖*B i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hB i)), ?_⟩
  intro x
  have ht : ‖Q.eval (x:ℂ)‖ * Real.exp (-d*x^2) ≤
      ∑ i ∈ Q.support, ‖Q.coeff i‖*B i := by
    rw [Q.eval_eq_sum, Polynomial.sum]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBd i x) (norm_nonneg _)
  rw [congrFun hQ x, complexPolynomialGaussian, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [show -(Real.pi^2/b)*x^2 = -d*x^2+ -d*x^2 by dsimp [d]; ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le

#print axioms polynomialGaussian_fourier_shape
#print axioms polynomialGaussian_fourier_exponential_bound
end PoweredBinomialRatios
