import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Set
namespace PoweredBinomialRatios

noncomputable def gaussianPower (b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  x^k*Real.exp (-b*x^2)

noncomputable def gaussianIntegral (b : ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, gaussianPower b k x

lemma gaussianPower_integrable {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (gaussianPower b k) := by
  unfold gaussianPower
  simpa only [Real.rpow_natCast,neg_mul] using
    (integrable_rpow_mul_exp_neg_mul_sq hb (show (-1:ℝ) < (k:ℝ) by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)))

lemma gaussian_half_moments {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (∫ x in Ioi (0:ℝ), gaussianPower b (2*k) x) =
      ((1/b)^((k:ℝ)+1/2)*Real.Gamma ((k:ℝ)+1/2))/2 := by
  let g := fun t : ℝ => t^((k:ℝ)+1/2-1)*Real.exp (-(b*t))
  have h := integral_comp_rpow_Ioi_of_pos (g := g) (p := 2) (by norm_num)
  have he : (∫ x in Ioi (0:ℝ), (2*x^((2:ℝ)-1)) • g (x^(2:ℝ))) =
      2 * (∫ x in Ioi (0:ℝ), gaussianPower b (2*k) x) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    dsimp [g,gaussianPower]
    have hpow : x*(x^(2:ℝ))^((k:ℝ)+1/2-1) = x^(2*k) := by
      rw [← Real.rpow_mul hx'.le, ← Real.rpow_natCast x (2*k)]
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx']
      congr 1
      push_cast
      ring
    rw [show (2:ℝ)-1=1 by norm_num, Real.rpow_one]
    calc
      _ = 2*(x*(x^(2:ℝ))^((k:ℝ)+1/2-1))*Real.exp (-(b*x^(2:ℝ))) := by ring
      _ = _ := by simp only [hpow,neg_mul,mul_assoc]; exact congrArg (fun y : ℝ => 2 * (x^(2*k) * Real.exp (-(b*y)))) (by simp)
  rw [he] at h
  have hm := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (k:ℝ)+1/2 by positivity) hb
  change _ = _ at hm
  change 2 * (∫ x in Ioi (0:ℝ), gaussianPower b (2*k) x) = _ at h
  rw [show (∫ x in Ioi (0:ℝ), g x) = (1/b)^((k:ℝ)+1/2)*Real.Gamma ((k:ℝ)+1/2) from hm] at h
  linarith

#print axioms gaussian_half_moments
end PoweredBinomialRatios

open MeasureTheory Set
namespace PoweredBinomialRatios

theorem gaussian_odd_integral (b : ℝ) (k : ℕ) :
    gaussianIntegral b (2*k+1) = 0 := by
  unfold gaussianIntegral
  have h := integral_neg_eq_self (gaussianPower b (2*k+1)) (volume : Measure ℝ)
  have he (x : ℝ) : gaussianPower b (2*k+1) (-x) = -gaussianPower b (2*k+1) x := by
    unfold gaussianPower
    have hpow : (-x)^(2*k) = x^(2*k) := by rw [pow_mul,pow_mul,neg_sq]
    rw [neg_sq, pow_succ (-x), pow_succ x, hpow]; ring
  simp_rw [he, integral_neg] at h
  linarith

end PoweredBinomialRatios

open MeasureTheory Set
namespace PoweredBinomialRatios

theorem gaussian_even_integral {b : ℝ} (hb : 0 < b) (k : ℕ) :
    gaussianIntegral b (2*k) = (1/b)^((k:ℝ)+1/2)*Real.Gamma ((k:ℝ)+1/2) := by
  let f := gaussianPower b (2*k)
  have hfint : Integrable f := gaussianPower_integrable hb _
  have he (x : ℝ) : f (-x) = f x := by
    dsimp [f,gaussianPower]
    rw [neg_sq,pow_mul,pow_mul,neg_sq]
  have hneg : (∫ x in Iic (0:ℝ), f x) = ∫ x in Ici (0:ℝ), f x := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self (indicator (Iic (0:ℝ)) f) (volume : Measure ℝ)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : 0 ≤ x
    · have hn : -x ∈ Iic (0:ℝ) := neg_nonpos.mpr hx
      rw [indicator_of_mem hn,indicator_of_mem (show x ∈ Ici (0:ℝ) from hx),he]
    · have hn : -x ∉ Iic (0:ℝ) := fun h => hx (neg_nonpos.mp h)
      rw [indicator_of_notMem hn,indicator_of_notMem (show x ∉ Ici (0:ℝ) from hx)]
  have hc : (Ioi (0:ℝ))ᶜ = Iic 0 := compl_Ioi
  have hparts := integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hfint
  rw [hc,hneg,integral_Ici_eq_integral_Ioi] at hparts
  have hh := gaussian_half_moments hb k
  unfold gaussianIntegral
  change (∫ x : ℝ, f x) = _
  change (∫ x in Ioi (0:ℝ), f x) = _ at hh
  linarith

#print axioms gaussian_even_integral
#print axioms gaussian_odd_integral
end PoweredBinomialRatios

namespace PoweredBinomialRatios

theorem gaussian_moment_recurrence {b : ℝ} (hb : 0 < b) (k : ℕ) :
    gaussianIntegral b (2*(k+1)) =
      ((k:ℝ)+1/2)/b * gaussianIntegral b (2*k) := by
  rw [gaussian_even_integral hb (k+1), gaussian_even_integral hb k, Nat.cast_succ,
    show (k:ℝ)+1+1/2=(k:ℝ)+1/2+1 by ring,
    Real.Gamma_add_one (show (k:ℝ)+1/2 ≠ 0 by positivity),
    Real.rpow_add (by positivity),Real.rpow_one]
  ring

theorem gaussian_first_even_moment_ratios {b : ℝ} (hb : 0 < b) :
    gaussianIntegral b 2 = gaussianIntegral b 0 / (2*b) ∧
    gaussianIntegral b 4 = 3*gaussianIntegral b 0 / (2*b)^2 ∧
    gaussianIntegral b 6 = 15*gaussianIntegral b 0 / (2*b)^3 := by
  have h₁ := gaussian_moment_recurrence hb 0
  have h₂ := gaussian_moment_recurrence hb 1
  have h₃ := gaussian_moment_recurrence hb 2
  norm_num at h₁ h₂ h₃
  rw [h₁] at h₂
  rw [h₂] at h₃
  exact ⟨h₁.trans (by ring),h₂.trans (by ring),h₃.trans (by ring)⟩

#print axioms gaussian_first_even_moment_ratios
end PoweredBinomialRatios
