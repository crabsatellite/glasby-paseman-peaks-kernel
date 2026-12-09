import PeakValue

namespace PoweredBinomialRatios

noncomputable def paperPeakConstant (ell a : ℝ) :=
  Real.sqrt ell/Real.sqrt (2*Real.pi) *
    (a^((ell-2)/2)*(1+a)^(1-ell/2)*(1+2*a)^((ell+1)/2)/((1+a)^ell-1))

theorem peak_A_at_rho {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    peakA ell a (peakRho a)=paperPeakConstant ell a := by
  let b := 1+a
  let c := 1+2*a
  have hb : 0<b := by dsimp [b]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hpow : 1 < b^ell := Real.one_lt_rpow (by dsimp [b]; linarith) hell
  have hpow0 : 0<b^ell := zero_lt_one.trans hpow
  have hdiff := sub_pos.mpr hpow
  have hR : peakRho a=a/c := peakRho_formula ha
  have hS : 1-peakRho a=b/c := by rw [hR]; dsimp [b,c]; field_simp; ring
  have hV : binomP a*(1-binomP a)=a/b^2 := by
    unfold binomP
    dsimp [b]
    field_simp; ring
  have hq : 1-endpointQt ell a (peakRho a) = (b^ell-1)/b^ell := by
    rw [peak_q_at_rho ha]
    change 1-(b^ell)⁻¹ = _
    field_simp [hpow0.ne']
  unfold peakA paperPeakConstant
  rw [hV,hq,hS,hR,Real.sqrt_div ha.le,Real.sqrt_eq_rpow a,Real.sqrt_eq_rpow c]
  dsimp only
  rw [Real.div_rpow ha.le (sq_nonneg b),Real.div_rpow hb.le hc.le]
  change _ = Real.sqrt ell/Real.sqrt (2*Real.pi) *
    (a^((ell-2)/2)*b^(1-ell/2)*c^((ell+1)/2)/(b^ell-1))
  have he₁ : (b^2)^((ell-1)/2) = b^(ell-1) := by
    rw [← Real.rpow_natCast b 2,← Real.rpow_mul hb.le]
    congr 1
    ring
  rw [he₁]
  have ha' : a^((ell-1)/2) = a^((ell-2)/2)*a^(1/2:ℝ) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  have hb' : b^ell = b^(ell-1)*b^(ell/2)*b^(1-ell/2) := by
    rw [← Real.rpow_add hb,← Real.rpow_add hb]
    congr 1
    ring
  have hc' : c^((ell+1)/2) = c^(1/2:ℝ)*c^(ell/2) := by
    rw [← Real.rpow_add hc]
    congr 1
    ring
  have ha1 : 0 < a^(1/2:ℝ) := by positivity
  have hc1 : 0 < c^(1/2:ℝ) := by positivity
  have hc2 : 0 < c^(ell/2) := by positivity
  have hb1 : 0 < b^(ell-1) := by positivity
  have hb2 : 0 < b^(ell/2) := by positivity
  have hπ : 0 < Real.sqrt (2*Real.pi) := by positivity
  rw [ha',hc']
  field_simp [ha1.ne',hc1.ne',hc2.ne',hb1.ne',hb2.ne',hdiff.ne',hpow0.ne',hπ.ne']
  rw [show (2-ell)/2=1-ell/2 by ring, hb']

#print axioms peak_A_at_rho
end PoweredBinomialRatios

namespace PoweredBinomialRatios

lemma peakBase_formula {a : ℝ} (ha : 0 < a) : peakBase a=(1+2*a)/(1+a) := by
  unfold peakBase
  have h : (0:ℝ)<1+a := by positivity
  field_simp [h.ne']
  ring

end PoweredBinomialRatios
