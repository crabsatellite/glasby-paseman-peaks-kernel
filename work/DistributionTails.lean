import DistributionProfile

open Set Filter Finset
open scoped Topology
namespace PoweredBinomialRatios

theorem global_profile_exponential {a ell ε : ℝ} (ha : 0 < a) (hell : 0 < ell) (hε : 0 < ε)
    {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (hsep : ε ≤ |(r:ℝ)/n-peakRho a|) :
    let c := min (ell*ε^2/2) (ell*ε*Real.log (1+a)/2)
    0 < c ∧ profile ell a n r ≤
      ((2:ℝ)^(ell+1)/peakA ell a (peakRho a))*((n:ℝ)^(ell+3/2))*Real.exp (-c*(n:ℝ)) := by
  let c := min (ell*ε^2/2) (ell*ε*Real.log (1+a)/2)
  have hlog : 0 < Real.log (1+a) := Real.log_pos (by linarith)
  have hC : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨hC,?_⟩
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hA := peak_A_pos hell ha (peakRho_pos ha) (peakRho_lt_p ha)
  have hB : 0<peakBase a^(ell*(n:ℝ)) := by unfold peakBase; positivity
  have hs := Real.sqrt_pos_of_pos hn'
  have hBound := paper_ratio_global_off_peak ha hell hε hn hr hsep
  have hrn : ((r:ℝ)+1) ≤ 2*(n:ℝ) := by
    have h : (r:ℝ)≤n := by exact_mod_cast hr
    linarith
  have hn2 : (n:ℝ)+1≤2*(n:ℝ) := by linarith
  have hPow := Real.rpow_le_rpow (show (0:ℝ)≤(r:ℝ)+1 by positivity) hrn hell.le
  unfold profile scaledPeakLead
  refine (div_le_div_of_nonneg_right hBound (show 0 ≤ peakA ell a (peakRho a)/Real.sqrt n*
    peakBase a^(ell*(n:ℝ)) by positivity)).trans ?_
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hn2 hPow (by positivity) (by positivity)) hB.le)
    (Real.exp_pos (-c*(n:ℝ))).le
  refine (div_le_div_of_nonneg_right H (show 0 ≤ peakA ell a (peakRho a)/Real.sqrt n*
    peakBase a^(ell*(n:ℝ)) by positivity)).trans_eq ?_
  change _ = ((2:ℝ)^(ell+1)/peakA ell a (peakRho a))*((n:ℝ)^(ell+3/2))*Real.exp (-c*(n:ℝ))
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one,Real.rpow_add hn',Real.sqrt_eq_rpow,
    Real.mul_rpow (by norm_num) hn'.le, show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hn',Real.rpow_one]
  have h : (n:ℝ)^(1/2:ℝ) ≠ 0 := by positivity
  field_simp [hA.ne',hB.ne',h]
  ring
  rw [mul_comm (n:ℝ) ell,mul_inv_cancel₀ hB.ne']

theorem exponential_any_polynomial {b : ℝ} (hb : 0 < b) (d M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M*(n:ℝ)^d*Real.exp (-b*(n:ℝ)) ≤ 1 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d b hb).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul M
  filter_upwards [h.eventually_lt_const (show M*0 < 1 by simp)] with n hn
  exact (show M*((n:ℝ)^d*Real.exp (-b*(n:ℝ))) < 1 from hn).le |> fun h => le_of_eq_of_le (by ring) h

theorem gaussian_window_sup_tail {b : ℝ} (hb : 0 < b) (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, radius n < |z| →
      M*Real.exp (-b*z^2) ≤ 1/(n:ℝ)^2 := by
  have hb₁ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 30 b hb).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/15)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul M
  filter_upwards [eventually_ge_atTop (1:ℕ),hb₁.eventually_lt_const
    (show M*0 < 1 by simp)] with n hn hN
  intro z hz
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hR : 0 < radius n := by unfold radius; positivity
  have hz2 := pow_le_pow_left₀ hR.le hz.le 2
  rw [sq_abs,show radius n^2 = (n:ℝ)^(1/15:ℝ) by
    unfold radius
    rw [← Real.rpow_natCast,← Real.rpow_mul hn'.le]
    norm_num] at hz2
  have ha := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hz2 (neg_nonpos.mpr hb.le))) hM
  refine ha.trans ((le_div_iff₀ (sq_pos_of_pos hn')).mpr ?_)
  change M*(((n:ℝ)^(1/15:ℝ))^(30:ℝ)*Real.exp (-b*(n:ℝ)^(1/15:ℝ))) < 1 at hN
  rw [← Real.rpow_mul hn'.le,show (1/15:ℝ)*30=(2:ℕ) by norm_num,Real.rpow_natCast] at hN
  exact hN.le |> fun h => le_of_eq_of_le (by ring) h

#print axioms global_profile_exponential
#print axioms gaussian_window_sup_tail
end PoweredBinomialRatios
