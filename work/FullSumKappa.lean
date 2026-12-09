import PoweredBinomialRatios

namespace PoweredBinomialRatios

noncomputable def kappa (ell v : ℝ) : ℝ :=
  1/2 + (ell*(1-10*v)-(1+2*v)/ell)/(24*v)

noncomputable def binomialP (w v y : ℝ) : ℝ :=
  w*(y^3/(6*v^2)-y/(2*v))

noncomputable def binomialQ (v y : ℝ) : ℝ :=
  -(1-3*v)*y^4/(12*v^3)+(1-2*v)*y^2/(4*v^2)+(1-1/v)/12

/-- Integrating the coefficient polynomial against a normalized Gaussian
reduces to the exact second, fourth, and sixth Gaussian moments. -/
theorem denominator_kappa_from_moments {ell v w : ℝ} (hell : ell ≠ 0) (hv : v ≠ 0)
    (hw : w^2 = 1-4*v) :
    ell * (-(1-3*v)*(3*v^2/ell^2)/(12*v^3) + (1-2*v)*(v/ell)/(4*v^2) +
      (1-1/v)/12) +
    ell^2/2 * (w^2 * ((15*v^3/ell^3)/(36*v^4) -
      (3*v^2/ell^2)/(6*v^3)+(v/ell)/(4*v^2))) = kappa ell v := by
  rw [hw]
  unfold kappa
  field_simp [hell,hv]
  ring

#print axioms denominator_kappa_from_moments
end PoweredBinomialRatios
