import NormalizedTail

open Polynomial MeasureTheory
namespace PoweredBinomialRatios

noncomputable def deltaP (p : ℝ) : ℝ[X] :=
  C ((1-2*p)/(6*(p*(1-p))^2))*X^3-C ((1-2*p)/(2*(p*(1-p))))*X

noncomputable def deltaQ (p : ℝ) : ℝ[X] :=
  C (-(1-3*(p*(1-p)))/(12*(p*(1-p))^3))*X^4+
  C ((1-2*(p*(1-p)))/(4*(p*(1-p))^2))*X^2+C ((1-1/(p*(1-p)))/12)

noncomputable def deltaU (p : ℝ) : ℝ[X] :=
  C (-((1-p)⁻¹^4-p⁻¹^4)/20)*X^5+C (-(p⁻¹^3-(1-p)⁻¹^3)/6)*X^3+
  C ((p⁻¹^2-(1-p)⁻¹^2)/12)*X

noncomputable def gaussA (p ell : ℝ) : ℝ[X] := C ell*deltaP p
noncomputable def gaussB (p ell : ℝ) : ℝ[X] := C ell*deltaQ p + C (ell^2/2)*(deltaP p)^2
noncomputable def gaussC (p ell : ℝ) : ℝ[X] :=
  C ell*deltaU p + C (ell^2)*deltaP p*deltaQ p + C (ell^3/6)*(deltaP p)^3

lemma deltaP_eval (p y : ℝ) : (deltaP p).eval y = binomialP (1-2*p) (p*(1-p)) y := by
  simp [deltaP,binomialP]
  ring
lemma deltaQ_eval (p y : ℝ) : (deltaQ p).eval y = binomialQ (p*(1-p)) y := by
  simp [deltaQ,binomialQ]
  ring
lemma deltaU_eval (p y : ℝ) : (deltaU p).eval y = binomialU p y := by
  simp [deltaU,binomialU]
  ring

lemma bracket_polynomials (p ell e y : ℝ) :
    powerLocalBracket
        (ell*(binomialP (1-2*p) (p*(1-p)) y*e))
        (ell*(binomialQ (p*(1-p)) y*e^2))
        (ell*(binomialU p y*e^3)) 1 =
      1+e*(gaussA p ell).eval y+e^2*(gaussB p ell).eval y+e^3*(gaussC p ell).eval y := by
  simp [gaussA,gaussB,gaussC,powerLocalBracket,deltaP_eval,deltaQ_eval,deltaU_eval]
  ring

theorem gaussian_integral_of_odd {b : ℝ} (P : ℝ[X]) (hP : ∀ y : ℝ, P.eval (-y) = -P.eval y) :
    (∫ y : ℝ, polynomialGaussian b P y) = 0 := by
  have h := integral_neg_eq_self (polynomialGaussian b P) (volume : Measure ℝ)
  have hodd (x : ℝ) : polynomialGaussian b P (-x) = -polynomialGaussian b P x := by
    unfold polynomialGaussian
    rw [hP, neg_sq,neg_mul]
  simp_rw [hodd,integral_neg] at h
  linarith

lemma gaussA_integral (p ell b : ℝ) : (∫ y : ℝ, polynomialGaussian b (gaussA p ell) y) = 0 := by
  apply gaussian_integral_of_odd
  intro y
  simp [gaussA,deltaP]
  ring

lemma gaussC_integral (p ell b : ℝ) : (∫ y : ℝ, polynomialGaussian b (gaussC p ell) y) = 0 := by
  apply gaussian_integral_of_odd
  intro y
  simp [gaussC,deltaP,deltaQ,deltaU]
  ring

#print axioms bracket_polynomials
#print axioms gaussC_integral
end PoweredBinomialRatios

open Polynomial MeasureTheory
namespace PoweredBinomialRatios

theorem gaussB_integral {p ell : ℝ} (hp : 0 < p) (hp1 : p < 1) (hell : 0 < ell) :
    let v := p*(1-p)
    let b := ell/(2*v)
    (∫ y : ℝ, polynomialGaussian b (gaussB p ell) y) = kappa ell v * gaussianIntegral b 0 := by
  dsimp only
  let v := p*(1-p)
  let b := ell/(2*v)
  let w := 1-2*p
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  have hb : 0 < b := by dsimp [b]; positivity
  let d₀ := ell*((1-1/v)/12)
  let d₂ := ell*((1-2*v)/(4*v^2))+(ell^2/2*w^2)/(4*v^2)
  let d₄ := ell*(-(1-3*v)/(12*v^3))-(ell^2/2*w^2)/(6*v^3)
  let d₆ := (ell^2/2*w^2)/(36*v^4)
  have he (y : ℝ) : polynomialGaussian b (gaussB p ell) y =
      d₀*gaussianPower b 0 y+d₂*gaussianPower b 2 y+
      d₄*gaussianPower b 4 y+d₆*gaussianPower b 6 y := by
    unfold polynomialGaussian gaussB gaussianPower
    simp only [eval_add,eval_mul,eval_C,eval_pow,deltaP_eval,deltaQ_eval,pow_zero]
    dsimp [d₀,d₂,d₄,d₆,binomialP,binomialQ,v,w]
    field_simp [hp.ne',(sub_pos.mpr hp1).ne']
    ring
  change (∫ y : ℝ, polynomialGaussian b (gaussB p ell) y) = _
  simp_rw [he]
  have hi (d : ℝ) (k : ℕ) : Integrable (fun x => d*gaussianPower b k x) :=
    (gaussianPower_integrable hb k).const_mul d
  have h₀₂ : Integrable (fun y => d₀*gaussianPower b 0 y+d₂*gaussianPower b 2 y) :=
    (hi d₀ 0).add (hi d₂ 2)
  have h₀₂₄ : Integrable (fun y => d₀*gaussianPower b 0 y+d₂*gaussianPower b 2 y+
      d₄*gaussianPower b 4 y) := h₀₂.add (hi d₄ 4)
  rw [integral_add h₀₂₄ (hi d₆ 6),integral_add h₀₂ (hi d₄ 4),integral_add (hi d₀ 0) (hi d₂ 2)]
  simp only [integral_const_mul]
  change d₀*gaussianIntegral b 0+d₂*gaussianIntegral b 2+d₄*gaussianIntegral b 4+
    d₆*gaussianIntegral b 6 = kappa ell v * gaussianIntegral b 0
  obtain ⟨h₂,h₄,h₆⟩ := gaussian_first_even_moment_ratios hb
  rw [h₂,h₄,h₆]
  have hvar : 2*b=ell/v := by dsimp [b]; ring
  rw [hvar]
  have hw : w^2=1-4*v := by dsimp [w,v]; ring
  have hC := denominator_kappa_from_moments hell.ne' hv.ne' hw
  dsimp [d₀,d₂,d₄,d₆]
  linear_combination (norm := (field_simp [hell.ne',hv.ne',hp.ne',(sub_pos.mpr hp1).ne']; ring)) gaussianIntegral b 0 * hC

#print axioms gaussB_integral
end PoweredBinomialRatios
