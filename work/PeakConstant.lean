import PeakLattice

namespace PoweredBinomialRatios

theorem source_peak_constant {a ell n : ℝ} (ha : 0 < a) (hell : 0 < ell) (_hn : 0 < n) :
    scaledPeakLead ell a n =
      Real.sqrt ell/Real.sqrt (2*Real.pi*n) *
        (Real.sqrt (1+2*a)*(1+a)*a^((ell-2)/2)/((1+a)^ell-1)) *
        ((1+2*a)/(1+a))^(ell*(n+1/2)) := by
  let b := 1+a
  let c := 1+2*a
  have hb : 0<b := by dsimp [b]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hD : 0 < b^ell-1 := sub_pos.mpr (Real.one_lt_rpow (by dsimp [b]; linarith) hell)
  unfold scaledPeakLead
  rw [peak_A_at_rho ha hell,peakBase_formula ha, Real.sqrt_mul (by positivity : 0≤2*Real.pi)]
  change paperPeakConstant ell a/Real.sqrt n*(c/b)^(ell*n) =
    Real.sqrt ell/(Real.sqrt (2*Real.pi)*Real.sqrt n) *
        (Real.sqrt c*b*a^((ell-2)/2)/(b^ell-1)) * (c/b)^(ell*(n+1/2))
  have hj : (c/b)^(ell*(n+1/2))=(c/b)^(ell*n)*(c/b)^(ell/2) := by
    rw [← Real.rpow_add (div_pos hc hb)]
    congr 1
    ring
  rw [hj,Real.div_rpow hc.le hb.le (ell/2),Real.sqrt_eq_rpow c]
  have hb' : b^(1-ell/2) = b/b^(ell/2) := by rw [Real.rpow_sub hb, Real.rpow_one]
  have hc' : c^((ell+1)/2) = c^(1/2:ℝ)*c^(ell/2) := by
    rw [← Real.rpow_add hc]
    congr 1
    ring
  unfold paperPeakConstant
  change Real.sqrt ell/Real.sqrt (2*Real.pi) *
    (a^((ell-2)/2)*b^(1-ell/2)*c^((ell+1)/2)/(b^ell-1))/Real.sqrt n*(c/b)^(ell*n) = _
  rw [hb',hc']
  ring

#print axioms source_peak_constant
end PoweredBinomialRatios
