import ExponentialTaylor

namespace PoweredBinomialRatios

noncomputable def massGaussianLead (p ell N y : ℝ) : ℝ :=
  Real.exp (ell*(-Real.log (2*Real.pi*N*(p*(1-p)))/2-y^2/(2*(p*(1-p)))))

theorem powered_local_mass_quantified {p ell c e y t : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hell : 0 < ell)
    (hc : 0 < c) {N i : ℕ} (hi : 0 < i) (hiN : i < N)
    (hl : c*(N:ℝ) ≤ i) (hu : c*(N:ℝ) ≤ (N:ℝ)-(i:ℝ))
    (hs : (i:ℝ)/N = p+y*e) (h₁ : |y*e| ≤ p/2) (h₂ : |y*e| ≤ (1-p)/2)
    (he : (N:ℝ)*e^2=1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : |ell*(binomialP (1-2*p) (p*(1-p)) y*e)| ≤ t)
    (hb : |ell*(binomialQ (p*(1-p)) y*e^2)| ≤ t^2)
    (hu₃ : |ell*(binomialU p y*e^3)| ≤ t^3)
    (hd : ell*(massLogC p c*(1+|y|^6)/(N:ℝ)^2) ≤ t^4) :
    |(binomialMass p N i)^ell -
      massGaussianLead p ell N y * powerLocalBracket
        (ell*(binomialP (1-2*p) (p*(1-p)) y*e))
        (ell*(binomialQ (p*(1-p)) y*e^2))
        (ell*(binomialU p y*e^3)) 1| ≤
      massGaussianLead p ell N y * ((81*Real.exp 3+Real.exp 4+8)*t^4) := by
  let A := ell*(binomialP (1-2*p) (p*(1-p)) y*e)
  let B := ell*(binomialQ (p*(1-p)) y*e^2)
  let C := ell*(binomialU p y*e^3)
  let D := ell*(Real.log (binomialMass p N i)-massLogGaussianPoly p N y e)
  have hD : |D| ≤ t^4 := by
    dsimp [D]
    rw [abs_mul, abs_of_pos hell]
    exact (mul_le_mul_of_nonneg_left (mass_log_gaussian_bound hp hp1 hc hi hiN hl hu hs h₁ h₂ he)
      hell.le).trans hd
  have hpos : 0 < binomialMass p N i := by
    have hch : 0 < (N.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hiN.le
    have hq := sub_pos.mpr hp1
    unfold binomialMass
    positivity
  have hm : (binomialMass p N i)^ell = massGaussianLead p ell N y * Real.exp (A+B+C+D) := by
    rw [Real.rpow_def_of_pos hpos]
    unfold massGaussianLead
    rw [← Real.exp_add]
    congr 1
    dsimp [A,B,C,D,massLogGaussianPoly]
    ring
  have hLead : 0 < massGaussianLead p ell N y := Real.exp_pos _
  rw [hm, ← mul_sub,abs_mul,abs_of_pos hLead]
  exact mul_le_mul_of_nonneg_left (exp_graded_error ht ht1 ha hb hu₃ hD) hLead.le

#print axioms powered_local_mass_quantified
end PoweredBinomialRatios
