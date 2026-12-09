import MasterRatio
import GlobalRatio

namespace PoweredBinomialRatios

lemma peakRho_lt_p {a : ℝ} (ha : 0 < a) : peakRho a < binomP a := by
  rw [peakRho_formula ha]
  unfold binomP
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1+2*a := by positivity
  apply (div_lt_div_iff₀ h₂ h₁).mpr
  nlinarith [sq_pos_of_pos ha]

lemma peakRho_pos {a : ℝ} (ha : 0 < a) : 0 < peakRho a :=
  binomP_pos (by positivity)

theorem peak_F_tilt {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t < 1) :
    peakF a t = Real.log (peakBase a)-binomialKL (peakRho a) t := by
  let q := a/(1+a)
  have hq : 0 < q := by dsimp [q]; positivity
  have hp := peakRho_pos ha
  have hp1 := (peakRho_lt_p ha).trans (binomP_lt_one ha)
  have hb : 0 < peakBase a := by unfold peakBase; positivity
  have hpr : peakRho a=q/peakBase a := rfl
  have hpr' : 1-peakRho a=1/peakBase a := by
    rw [hpr]
    change 1-q/(1+q)=1/(1+q)
    field_simp
    ring
  unfold peakF entropy binomialKL
  rw [Real.log_div ht.ne' hp.ne',Real.log_div (sub_pos.mpr ht1).ne' (sub_pos.mpr hp1).ne',
    hpr',hpr,Real.log_div hq.ne' hb.ne',Real.log_div one_ne_zero hb.ne',Real.log_one]
  change -t*Real.log t-(1-t)*Real.log (1-t)+t*Real.log q = _
  ring

theorem peak_F_value {a : ℝ} (ha : 0 < a) : peakF a (peakRho a)=Real.log (peakBase a) := by
  have hp := peakRho_pos ha
  have hp1 := (peakRho_lt_p ha).trans (binomP_lt_one ha)
  rw [peak_F_tilt ha hp hp1]
  simp [binomialKL, div_self hp.ne', div_self (sub_pos.mpr hp1).ne']

theorem peak_F_gap {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t < 1) :
    peakF a t ≤ Real.log (peakBase a)-2*(t-peakRho a)^2 := by
  rw [peak_F_tilt ha ht ht1]
  linarith [kl_quadratic_lower (peakRho_pos ha) ((peakRho_lt_p ha).trans (binomP_lt_one ha)) ht ht1]

#print axioms peak_F_value
#print axioms peak_F_gap
end PoweredBinomialRatios
