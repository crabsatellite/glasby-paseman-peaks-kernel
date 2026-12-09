import GaussianFourierLattice

open scoped SchwartzMap FourierTransform
open MeasureTheory Asymptotics Filter TopologicalSpace
namespace PoweredBinomialRatios

lemma lattice_gaussian_summable {b h : ℝ} (hb : 0 < b) (hh : 0 < h)
    (P : Polynomial ℝ) (x : ℝ) :
    Summable (fun n : ℤ => polynomialGaussian b P (h*(x+n))) := by
  let A := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 h hh.ne')
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A (polynomialGaussianSchwartz hb P)
  have hEq (n : ℤ) : g (x+n) = polynomialGaussian b P (h*(x+n)) := by
    simp [g,A,mul_comm]
    rfl
  let K : Compacts ℝ := ⟨{x}, isCompact_singleton⟩
  let G : C(ℝ,ℝ) := ⟨g,g.continuous⟩
  have hO := (isBigO_norm_restrict_cocompact G (by norm_num : (0:ℝ)<2)
    (g.isBigO_cocompact_rpow (-2)) K).comp_tendsto Int.tendsto_coe_cofinite
  have hsum := summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)) hO
  refine Summable.of_norm_bounded hsum fun n => ?_
  rw [← hEq]
  change ‖g (x+(n:ℝ))‖ ≤ ‖(G.comp (ContinuousMap.addRight (n:ℝ))).restrict K‖
  have h := ContinuousMap.norm_coe_le_norm ((G.comp (ContinuousMap.addRight (n:ℝ))).restrict K)
    ⟨x,by simp [K]⟩
  exact h

theorem gaussian_polynomial_real_lattice {b : ℝ} (hb : 0 < b) (P : Polynomial ℝ)
    {h : ℝ} (hh : 0 < h) (x : ℝ) {k : ℕ} (hk : 1 < k) :
    |h*(∑' n : ℤ, polynomialGaussian b P (h*(x+n)))-
        (∫ y : ℝ, polynomialGaussian b P y)| ≤
      ((SchwartzMap.seminorm ℂ k 0 (𝓕 (polynomialGaussianComplex hb P)))*
        ∑' n : ℤ, |(n:ℝ)|⁻¹^k)*h^k := by
  have hs := gaussian_polynomial_lattice hb P hh x hk
  have he := Complex.ofRealCLM.map_tsum (lattice_gaussian_summable hb hh P x)
  change Complex.ofReal (∑' n : ℤ, polynomialGaussian b P (h*(x+n))) =
    (∑' n : ℤ, (polynomialGaussian b P (h*(x+n)):ℂ)) at he
  rw [← he,
    integral_complex_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hs
  exact hs

#print axioms gaussian_polynomial_real_lattice

theorem gaussian_polynomial_real_lattice_via_fourier {b : ℝ} (hb : 0 < b)
    (P : Polynomial ℝ) {k : ℕ} (hk : 1 < k) :
    ∃ C ≥ 0, ∀ h > 0, ∀ x : ℝ,
      |h*(∑' n : ℤ, polynomialGaussian b P (h*(x+n)))-
        (∫ y : ℝ, polynomialGaussian b P y)| ≤ C*h^k := by
  obtain ⟨C,hC,hF⟩ := gaussian_polynomial_lattice_via_fourier hb P hk
  refine ⟨C,hC,?_⟩
  intro h hh x
  have hs := hF h hh x
  have he := Complex.ofRealCLM.map_tsum (lattice_gaussian_summable hb hh P x)
  change Complex.ofReal (∑' n : ℤ, polynomialGaussian b P (h*(x+n))) =
    (∑' n : ℤ, (polynomialGaussian b P (h*(x+n)):ℂ)) at he
  rw [← he, integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hs
  exact hs

#print axioms gaussian_polynomial_real_lattice_via_fourier
end PoweredBinomialRatios

open scoped SchwartzMap FourierTransform
open MeasureTheory
namespace PoweredBinomialRatios

theorem nonnegative_gaussian_lattice_bound {b : ℝ} (hb : 0 < b) (P : Polynomial ℝ)
    (hP : ∀ y : ℝ, 0 ≤ P.eval y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x : ℝ,
      h*(∑' n : ℤ, polynomialGaussian b P (h*(x+n))) ≤ K := by
  let C := (SchwartzMap.seminorm ℂ 2 0 (𝓕 (polynomialGaussianComplex hb P)))*
    ∑' n : ℤ, |(n:ℝ)|⁻¹^2
  have hC : 0 ≤ C := mul_nonneg (apply_nonneg _ _) (tsum_nonneg fun _ => by positivity)
  have hI : 0 ≤ ∫ y : ℝ, polynomialGaussian b P y :=
    integral_nonneg fun y => mul_nonneg (hP y) (Real.exp_pos _).le
  refine ⟨(∫ y : ℝ, polynomialGaussian b P y)+C, add_nonneg hI hC,?_⟩
  intro h hh h1 x
  have he := gaussian_polynomial_real_lattice hb P hh x (k := 2) (by decide)
  change |h*(∑' n : ℤ, polynomialGaussian b P (h*(x+n)))-(∫ y : ℝ, polynomialGaussian b P y)| ≤ C*h^2 at he
  have hm := (le_abs_self _).trans he
  have hpow : h^2 ≤ 1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hpow hC]

#print axioms nonnegative_gaussian_lattice_bound
end PoweredBinomialRatios
