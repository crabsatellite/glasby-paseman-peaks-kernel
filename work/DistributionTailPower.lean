import DistributionTotal

open Set Filter Finset
namespace PoweredBinomialRatios

theorem gaussian_window_sup_tail_pow {b : ℝ} (hb : 0 < b) (M : ℝ) (hM : 0 ≤ M) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, radius n < |z| →
      M*Real.exp (-b*z^2) ≤ 1/(n:ℝ)^m := by
  have hb₁ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (15*(m:ℝ)) b hb).comp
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
  refine ha.trans ((le_div_iff₀ (pow_pos hn' m)).mpr ?_)
  change M*(((n:ℝ)^(1/15:ℝ))^(15*(m:ℝ))*Real.exp (-b*(n:ℝ)^(1/15:ℝ))) < 1 at hN
  rw [← Real.rpow_mul hn'.le,show (1/15:ℝ)*(15*(m:ℝ))=(m:ℝ) by ring,Real.rpow_natCast] at hN
  exact hN.le |> fun h => le_of_eq_of_le (by ring) h

theorem eventual_profile_tails_pow {a ell l u : ℝ} (ha : 0<a) (hell : 0<ell)
    (hl : 0<l) (hlρ : l<peakRho a) (hρu : peakRho a<u) (hu : u<binomP a) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ n, radius n < |peakZ a n r| →
      profile ell a n r ≤ 1/(n:ℝ)^m := by
  let ε := min (peakRho a-l) (u-peakRho a)
  have hε : 0<ε := lt_min (sub_pos.mpr hlρ) (sub_pos.mpr hρu)
  have hLog : 0<Real.log (1+a) := Real.log_pos (by linarith)
  let b := min (ell*ε^2/2) (ell*ε*Real.log (1+a)/2)
  have hb : 0<b := lt_min (by positivity) (by positivity)
  let M := (2:ℝ)^(ell+1)/peakA ell a (peakRho a)
  have hA := peak_A_pos hell ha (peakRho_pos ha) (peakRho_lt_p ha)
  obtain ⟨C,hC,hE⟩ := gaussian_profile_envelope hell ha hl (hlρ.trans hρu).le hu
  filter_upwards [eventually_ge_atTop (1:ℕ),hE, gaussian_window_sup_tail_pow (b := 2*ell) (by positivity) C hC m,
    exponential_any_polynomial hb (ell+3/2+m) M] with n hn he htail hExp
  intro r hr hz
  by_cases ht : (r:ℝ)/n ∈ Icc l u
  · have h := (he r ht).2.trans (htail (peakZ a n r) hz)
    simpa only [neg_mul] using h
  · have hsep : ε ≤ |(r:ℝ)/n-peakRho a| := by
      by_contra! h
      obtain ⟨hL,hU⟩ := abs_lt.mp h
      apply ht
      exact ⟨by linarith [show ε≤peakRho a-l from min_le_left _ _],
        by linarith [show ε≤u-peakRho a from min_le_right _ _]⟩
    have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have h := (global_profile_exponential ha hell hε (show 0<n by omega) hr hsep).2
    refine h.trans ((le_div_iff₀ (pow_pos hN m)).mpr ?_)
    change M*(n:ℝ)^(ell+3/2)*Real.exp (-b*(n:ℝ))*(n:ℝ)^m≤1
    rw [Real.rpow_add hN,Real.rpow_natCast] at hExp
    exact le_of_eq_of_le (by ring) hExp

#print axioms gaussian_window_sup_tail_pow
#print axioms eventual_profile_tails_pow
end PoweredBinomialRatios
