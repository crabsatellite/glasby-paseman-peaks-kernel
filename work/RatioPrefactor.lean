import TerminalStirling

namespace PoweredBinomialRatios

noncomputable def peakF (a t : ℝ) := entropy t + t*Real.log (a/(1+a))
noncomputable def peakA (ell a t : ℝ) :=
  let v := binomP a*(1-binomP a)
  Real.sqrt ell / Real.sqrt (2*Real.pi) *
    (v^((ell-1)/2)/(Real.sqrt t*(1-t)^(ell/2)*(1-endpointQt ell a t)))

noncomputable def peakH (ell a t : ℝ) :=
  terminalCorrection ell t+endpointE₁ ell a t-kappa ell (binomP a*(1-binomP a))/t

lemma endpointQt_lt_one {ell a t : ℝ} (hell : 0 < ell) (ha : 0 < a)
    (ht : 0 < t) (htp : t < binomP a) : endpointQt ell a t < 1 := by
  have ht1 := htp.trans (binomP_lt_one ha)
  have hq := sub_pos.mpr ht1
  have h := (lt_div_iff₀ (show 0 < 1+a by positivity)).mp htp
  have hbase : t/(1-t)/a < 1 := (div_lt_one ha).mpr ((div_lt_iff₀ hq).mpr (by linarith))
  unfold endpointQt
  simpa using Real.rpow_lt_rpow (show 0 ≤ t/(1-t)/a by positivity) hbase hell

theorem peak_prefactor_identity {ell a n t : ℝ} (hell : 0 < ell) (ha : 0 < a)
    (hn : 0 < n) (ht : 0 < t) (htp : t < binomP a) :
    (terminalLead ell a n t / (1-endpointQt ell a t)) /
      ((1+a)^(ell*(n*t)) *
        ((2*Real.pi*(n*t)*(binomP a*(1-binomP a)))^(-(ell-1)/2)/Real.sqrt ell)) =
      peakA ell a t / Real.sqrt n * Real.exp (ell*n*peakF a t) := by
  let v := binomP a*(1-binomP a)
  let q := endpointQt ell a t
  have hv : 0 < v := mul_pos (binomP_pos ha) (sub_pos.mpr (binomP_lt_one ha))
  have ht1 := htp.trans (binomP_lt_one ha)
  have hq := sub_pos.mpr (endpointQt_lt_one hell ha ht htp)
  have htm := sub_pos.mpr ht1
  have hπ : 0 < 2*Real.pi := by positivity
  have h1a : 0 < 1+a := by positivity
  have hS := Real.sqrt_pos_of_pos hell
  have ht' : Real.sqrt t ≠ 0 := (Real.sqrt_pos_of_pos ht).ne'
  have hn' : Real.sqrt n ≠ 0 := (Real.sqrt_pos_of_pos hn).ne'
  have hπ' : Real.sqrt (2*Real.pi) ≠ 0 := (Real.sqrt_pos_of_pos hπ).ne'
  have heLog : Real.log (a/(1+a)) = Real.log a-Real.log (1+a) := Real.log_div ha.ne' h1a.ne'
  let X := Real.exp (ell*n*peakF a t)
  have hX : X ≠ 0 := Real.exp_ne_zero _
  let Y := (1+a)^(ell*(n*t))
  have hY : Y ≠ 0 := by dsimp [Y]; positivity
  let s := (ell-1)/2
  have hs : ell/2=s+1/2 := by dsimp [s]; ring
  have hstirling :
      terminalLead ell a n t =
        X*Y / ((2*Real.pi)^(ell/2)*n^(ell/2)*t^(ell/2)*(1-t)^(ell/2)) := by
    unfold terminalLead
    dsimp [X,Y,peakF]
    rw [heLog, Real.rpow_def_of_pos h1a,← Real.exp_add,
      Real.rpow_def_of_pos hπ,Real.rpow_def_of_pos hn,Real.rpow_def_of_pos ht,
      Real.rpow_def_of_pos htm,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_sub]
    congr 1
    ring
  have hpow : (2*Real.pi*(n*t)*v)^(-s) =
      ((2*Real.pi)^s*n^s*t^s*v^s)⁻¹ := by
    rw [Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) hv.le,
      Real.mul_rpow hπ.le (by positivity),Real.mul_rpow hn.le ht.le]
    congr 1
    ring
  rw [show -(ell-1)/2 = -s by dsimp [s]; ring]
  change (terminalLead ell a n t / (1-q))/(Y*((2*Real.pi*(n*t)*v)^(-s)/Real.sqrt ell)) = _
  rw [hstirling,hpow,hs,Real.rpow_add hπ,Real.rpow_add hn,Real.rpow_add ht,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  unfold peakA
  rw [hs]
  change _ = ((Real.sqrt ell/Real.sqrt (2*Real.pi))*
    (v^s/(Real.sqrt t*(1-t)^(s+1/2)*(1-q))))/Real.sqrt n*X
  have hvp : v^s ≠ 0 := by positivity
  have hnp : n^s ≠ 0 := by positivity
  have htp' : t^s ≠ 0 := by positivity
  have hπp : (2*Real.pi)^s ≠ 0 := by positivity
  have htm' : (1-t)^(s+1/2) ≠ 0 := by positivity
  field_simp [hq.ne',hS.ne',ht',hn',hπ',hY,hvp,hnp,htp',hπp,htm']

#print axioms peak_prefactor_identity
end PoweredBinomialRatios
