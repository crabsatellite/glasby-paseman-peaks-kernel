import PaperEntropy

namespace PoweredBinomialRatios

noncomputable def peakSlope (a t : ℝ) :=
  Real.log (a/(1+a)) - Real.log t + Real.log (1-t)

noncomputable def peakG (ell a t : ℝ) :=
  Real.log (Real.sqrt ell / Real.sqrt (2*Real.pi)) +
    (ell-1)/2 * Real.log (binomP a*(1-binomP a)) -
    Real.log t/2 - ell*Real.log (1-t)/2 - Real.log (1-endpointQt ell a t)

lemma peak_A_pos {ell a t : ℝ} (hell : 0 < ell) (ha : 0 < a)
    (ht : 0 < t) (htp : t < binomP a) : 0 < peakA ell a t := by
  have hq := sub_pos.mpr (endpointQt_lt_one hell ha ht htp)
  have ht₁ := sub_pos.mpr (htp.trans (binomP_lt_one ha))
  have hv := mul_pos (binomP_pos ha) (sub_pos.mpr (binomP_lt_one ha))
  unfold peakA
  dsimp only
  positivity

theorem peak_log_A {ell a t : ℝ} (hell : 0 < ell) (ha : 0 < a)
    (ht : 0 < t) (htp : t < binomP a) : Real.log (peakA ell a t)=peakG ell a t := by
  have hq := sub_pos.mpr (endpointQt_lt_one hell ha ht htp)
  have ht₁ := sub_pos.mpr (htp.trans (binomP_lt_one ha))
  have hv := mul_pos (binomP_pos ha) (sub_pos.mpr (binomP_lt_one ha))
  unfold peakA peakG
  dsimp only
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (x := (binomP a*(1-binomP a))^((ell-1)/2)) (by positivity) (by positivity),
    Real.log_mul (by positivity) hq.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hv, Real.log_rpow ht₁,Real.log_sqrt ht.le]
  ring

theorem peak_F_hasDeriv {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (peakF a) (peakSlope a t) t := by
  let p := peakRho a
  have hp : 0 < p := peakRho_pos ha
  have hp₁ : p < 1 := (peakRho_lt_p ha).trans (binomP_lt_one ha)
  have hK := (kl_hasDerivAt hp hp₁ ht ht₁)
  have hD := (hasDerivAt_const t (Real.log (peakBase a))).sub hK
  have hLoc : (fun x => Real.log (peakBase a)-binomialKL p x) =ᶠ[nhds t] peakF a := by
    have hI : Set.Ioo (0:ℝ) 1 ∈ nhds t := isOpen_Ioo.mem_nhds ⟨ht,ht₁⟩
    filter_upwards [hI] with x hx using (peak_F_tilt ha hx.1 hx.2).symm
  have hf := hD.congr_of_eventuallyEq hLoc.symm
  convert hf using 1
  have hpr : p=(a/(1+a))/peakBase a := rfl
  have hpr' : 1-p=1/peakBase a := by
    rw [hpr]
    unfold peakBase
    field_simp
    ring
  have hb : 0 < peakBase a := by unfold peakBase; positivity
  unfold peakSlope
  simp only [zero_sub]
  rw [Real.log_div ht.ne' hp.ne',Real.log_div (sub_pos.mpr ht₁).ne' (sub_pos.mpr hp₁).ne',
    hpr',hpr,Real.log_div (by positivity) hb.ne',Real.log_div one_ne_zero hb.ne',Real.log_one]
  ring

theorem peak_slope_hasDeriv (a : ℝ) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (peakSlope a) (-1/(t*(1-t))) t := by
  have hd := (((hasDerivAt_const t (Real.log (a/(1+a)))).sub (Real.hasDerivAt_log ht.ne'))).add
    (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log (sub_pos.mpr ht₁).ne')
  unfold peakSlope
  convert hd using 1
  simp only [Pi.sub_apply,id_eq]
  field_simp [ht.ne',(sub_pos.mpr ht₁).ne']
  ring

#print axioms peak_F_hasDeriv
#print axioms peak_slope_hasDeriv
end PoweredBinomialRatios

namespace PoweredBinomialRatios

noncomputable def peakGSlope (ell a t : ℝ) :=
  -1/(2*t)+ell/(2*(1-t))+ell*endpointQt ell a t/((1-endpointQt ell a t)*t*(1-t))

lemma endpointQt_hasDeriv {ell a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (endpointQt ell a) (ell*endpointQt ell a t/(t*(1-t))) t := by
  have hu := sub_pos.mpr ht1
  have hp := div_pos (div_pos ht hu) ha
  have h := (((hasDerivAt_id t).div ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
    hu.ne').div_const a).rpow_const (Or.inl hp.ne') (p := ell)
  unfold endpointQt
  convert h using 1
  simp only [Pi.div_apply,Pi.sub_apply,id_eq,zero_sub]
  rw [Real.rpow_sub hp]
  simp only [Real.rpow_one]
  field_simp [ha.ne',ht.ne',hu.ne']
  ring

theorem peak_G_hasDeriv {ell a t : ℝ} (hell : 0 < ell) (ha : 0 < a)
    (ht : 0 < t) (htp : t < binomP a) :
    HasDerivAt (peakG ell a) (peakGSlope ell a t) t := by
  have ht1 := htp.trans (binomP_lt_one ha)
  have ht' := sub_pos.mpr ht1
  have hq := sub_pos.mpr (endpointQt_lt_one hell ha ht htp)
  have h₁ := (Real.hasDerivAt_log ht.ne').div_const 2
  have h₂ := ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log ht'.ne').const_mul ell).div_const 2
  have h₃ := (((hasDerivAt_const t (1:ℝ)).sub (endpointQt_hasDeriv (ell := ell) ha ht ht1)).log hq.ne')
  unfold peakG peakGSlope
  convert (((hasDerivAt_const t
    (Real.log (Real.sqrt ell / Real.sqrt (2*Real.pi)) +
      (ell-1)/2 * Real.log (binomP a*(1-binomP a)))).sub h₁).sub h₂).sub h₃ using 1
  simp only [Pi.sub_apply,id_eq]
  field_simp [ht.ne',ht'.ne',hq.ne']
  ring

#print axioms peak_G_hasDeriv
end PoweredBinomialRatios

namespace PoweredBinomialRatios
noncomputable def peakSigma2 (ell a : ℝ) := peakRho a*(1-peakRho a)/ell
noncomputable def peakDelta (ell a : ℝ) :=
  peakRho a/2-(1-peakRho a)/(2*ell)+1/((1+a)^ell-1)

lemma peak_q_at_rho {a ell : ℝ} (ha : 0 < a) :
    endpointQt ell a (peakRho a) = ((1+a)^ell)⁻¹ := by
  have hb : 0 < 1+a := by positivity
  unfold endpointQt
  rw [peakRho_formula ha]
  have h₀ : 0 < 1+2*a := by positivity
  have h₁ : 0 < 1-a/(1+2*a) := by
    apply sub_pos.mpr (div_lt_one h₀ |>.mpr _)
    linarith
  rw [show a/(1+2*a)/(1-a/(1+2*a))/a = (1+a)⁻¹ by
    field_simp [ha.ne',hb.ne',h₀.ne',h₁.ne']
    calc
      _ = (a+1)*(1+a)⁻¹ := by ring
      _ = 1 := by rw [add_comm, mul_inv_cancel₀ hb.ne'], Real.inv_rpow hb.le]

theorem peak_delta_formula {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    peakSigma2 ell a * peakGSlope ell a (peakRho a) = peakDelta ell a := by
  have hr := peakRho_pos ha
  have hr1 := sub_pos.mpr ((peakRho_lt_p ha).trans (binomP_lt_one ha))
  have hpow : 1 < (1+a)^ell := Real.one_lt_rpow (by linarith) hell
  have hpow' : 0 < (1+a)^ell := zero_lt_one.trans hpow
  have hh : 0 < (1+a)^ell-1 := sub_pos.mpr hpow
  have hq : 0 < 1-((1+a)^ell)⁻¹ := sub_pos.mpr ((inv_lt_one₀ hpow').mpr hpow)
  unfold peakSigma2 peakGSlope peakDelta
  rw [peak_q_at_rho ha]
  field_simp [hr.ne',hr1.ne',hell.ne',hpow'.ne',hh.ne',hq.ne']
  ring

lemma peak_slope_zero {a : ℝ} (ha : 0 < a) : peakSlope a (peakRho a)=0 := by
  have hp := peakRho_pos ha
  have hp1 := (peakRho_lt_p ha).trans (binomP_lt_one ha)
  have hq : 0 < a/(1+a) := by positivity
  have he : (a/(1+a))*(1-peakRho a)=peakRho a := by
    rw [peakRho_formula ha]
    have h : (0:ℝ)<1+2*a := by positivity
    field_simp [h.ne']
    ring
  unfold peakSlope
  have h := Real.log_mul hq.ne' (sub_pos.mpr hp1).ne'
  rw [he] at h
  linarith

#print axioms peak_delta_formula
#print axioms peak_slope_zero
end PoweredBinomialRatios
