import GaussianFourier

open MeasureTheory Polynomial
open scoped SchwartzMap FourierTransform

namespace PoweredBinomialRatios

set_option maxHeartbeats 120000 in
theorem gaussian_polynomial_lattice_via_fourier {b : ℝ} (hb : 0 < b)
    (P : ℝ[X]) {k : ℕ} (hk : 1 < k) :
    ∃ C ≥ 0, ∀ h : ℝ, 0 < h → ∀ x : ℝ,
      ‖(h:ℂ)*(∑' n : ℤ, (polynomialGaussian b P (h*(x+n)):ℂ))-
          (∫ y : ℝ, (polynomialGaussian b P y:ℂ))‖ ≤ C*h^k := by
  let f := polynomialGaussianComplex hb P
  let d : ℝ := Real.pi^2/(2*b)
  have hd : 0 < d := by dsimp [d]; positivity [Real.pi_pos]
  obtain ⟨U,hU,hF⟩ := polynomialGaussian_fourier_exponential_bound hb P
  obtain ⟨B,hB,hpow⟩ := gaussian_power_bound hd k
  let W := ∑' n : ℤ, |(n:ℝ)|⁻¹^k
  let C := U*B*W
  have hW : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  refine ⟨C, by dsimp [C]; positivity,?_⟩
  intro h hh x
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 h hh.ne')
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have hg (y : ℝ) : g y = f (h*y) := by simp [g,A,mul_comm]
  have hft (y : ℝ) : 𝓕 g y = (h⁻¹:ℝ) • (𝓕 f (y/h)) := by
    change 𝓕 (g : ℝ → ℂ) y = _
    have heq : (g : ℝ → ℂ) = fun x => f (h*x) := funext hg
    rw [heq]
    exact fourier_dilation f hh y
  have hzero : 𝓕 f 0 = ∫ y : ℝ, (polynomialGaussian b P y:ℂ) := by
    change 𝓕 (f : ℝ → ℂ) 0 = ∫ y : ℝ, f y
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp
  let M := h⁻¹*U*B*h^k
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hm (n : ℤ) (hn : n ≠ 0) : ‖𝓕 g (n:ℝ)‖ ≤ M*|(n:ℝ)|⁻¹^k := by
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    let w := (n:ℝ)/h
    have hw : 0 < |w| := abs_pos.mpr (div_ne_zero hn' hh.ne')
    have hE : Real.exp (-d*w^2) ≤ B / |w|^k :=
      (le_div_iff₀ (pow_pos hw k)).mpr (by simpa only [mul_comm] using hpow w)
    rw [hft, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    calc
      _ ≤ h⁻¹*(U*Real.exp (-d*w^2)) := mul_le_mul_of_nonneg_left (hF w) (inv_nonneg.mpr hh.le)
      _ ≤ h⁻¹*(U*(B/|w|^k)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hE hU) (inv_nonneg.mpr hh.le)
      _ = _ := by
        dsimp [w, M]
        rw [abs_div, abs_of_pos hh, div_pow, div_div_eq_mul_div]
        simp only [inv_pow, div_eq_mul_inv]
        ring
  have hbound := lattice_error_of_mode_bound g x hM hk hm
  simp_rw [hg] at hbound
  rw [hft, zero_div] at hbound
  have he :
      ‖(h:ℂ)*(∑' n : ℤ, f (h*(x+n)))-𝓕 f 0‖ =
        h*‖(∑' n : ℤ, f (h*(x+n)))-(h⁻¹:ℝ) • (𝓕 f 0)‖ := by
    rw [show (h:ℂ)*(∑' n : ℤ, f (h*(x+n)))-𝓕 f 0 =
      (h:ℂ)*((∑' n : ℤ, f (h*(x+n)))-(h⁻¹:ℝ) • (𝓕 f 0)) by
        rw [mul_sub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hh.ne', Complex.ofReal_one, one_mul],
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  change ‖(h:ℂ)*(∑' n : ℤ, f (h*(x+n)))-(∫ y : ℝ, (polynomialGaussian b P y:ℂ))‖ ≤ _
  rw [← hzero, he]
  refine (mul_le_mul_of_nonneg_left hbound hh.le).trans_eq ?_
  change h*(M*W) = C*h^k
  dsimp [M,C]
  field_simp [hh.ne']

#print axioms gaussian_polynomial_lattice_via_fourier
end PoweredBinomialRatios
