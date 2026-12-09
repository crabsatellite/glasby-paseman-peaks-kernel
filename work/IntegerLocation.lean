import PeakHalfGrid

open Set Filter
namespace PoweredBinomialRatios

theorem peak_integer_three_from_delta {a ell : ℝ} (ha : 0<a) (hell : 0<ell)
    (hδl : 0≤peakDelta ell a) (hδu : peakDelta ell a≤5/6)
    {c : ℝ} (hc : 1/2<c) (hc1 : c≤1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, IsPeak ell a n r →
      |(r:ℤ)-⌊peakRho a*(n:ℝ)+c⌋|≤1 := by
  obtain ⟨C,hC,hE⟩ := all_peak_half_grid ha hell
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const
    (show (0:ℝ) < 1/6 by norm_num)
  filter_upwards [hE,hsmall] with n hn hs
  intro r hr
  let v := peakRho a*(n:ℝ)
  let m : ℤ := ⌊v+c⌋
  have h := abs_le.mp (hn r hr)
  change -(1/2+C/(n:ℝ))≤(r:ℝ)-v-peakDelta ell a ∧ _ at h
  have hm := Int.floor_le (v+c)
  have hm' := Int.lt_floor_add_one (v+c)
  change |(r:ℤ)-m|≤1
  apply abs_le.mpr
  constructor
  · by_contra! hh
    have H : (r:ℤ)≤m-2 := by omega
    have H' : (r:ℝ)≤(m:ℝ)-2 := by exact_mod_cast H
    linarith [h.1]
  · by_contra! hh
    have H : m+2≤(r:ℤ) := by omega
    have H' : (m:ℝ)+2≤(r:ℝ) := by exact_mod_cast H
    linarith [h.2]

theorem integer_location_three {a ell : ℕ} (ha : 1≤a) (hell : 1≤ell) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, IsPeak ell a n r →
      |(r:ℤ)-⌊peakRho (a:ℝ)*(n:ℝ)+((a:ℝ)+2)/(2*(a:ℝ)+1)⌋|≤1 := by
  have ha1 : (1:ℝ)≤a := by exact_mod_cast ha
  have he1 : (1:ℝ)≤ell := by exact_mod_cast hell
  have ha0 : (0:ℝ)<a := by linarith
  have he0 : (0:ℝ)<ell := by linarith
  let r := peakRho (a:ℝ)
  have hR : r=(a:ℝ)/(1+2*(a:ℝ)) := peakRho_formula ha0
  have hDen : 0<1+2*(a:ℝ) := by positivity
  have hr1 : 1/3≤r := by rw [hR,le_div_iff₀ hDen]; linarith
  have hr2 : r≤1/2 := by rw [hR,div_le_iff₀ hDen]; linarith
  have hPow : 1<(1+(a:ℝ))^(ell:ℝ) := Real.one_lt_rpow (by linarith) he0
  have hDen' := sub_pos.mpr hPow
  have hR1 : 0≤1-r := by linarith
  have hc : (1:ℝ)/2<((a:ℝ)+2)/(2*(a:ℝ)+1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hc1 : ((a:ℝ)+2)/(2*(a:ℝ)+1)≤1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hδ : 0≤peakDelta (ell:ℝ) (a:ℝ) ∧ peakDelta (ell:ℝ) (a:ℝ)≤5/6 := by
    by_cases he : ell=1
    · subst ell
      have heq : peakDelta (1:ℝ) (a:ℝ) = 1/(a:ℝ)-1/(2+4*(a:ℝ)) := by
        unfold peakDelta
        rw [Real.rpow_one,peakRho_formula ha0]
        have H : 0<2+4*(a:ℝ) := by positivity
        field_simp [ha0.ne',hDen.ne',H.ne']
        ring
      have hpos : 1/(2+4*(a:ℝ)) ≤ 1/(a:ℝ) :=
        one_div_le_one_div_of_le ha0 (by linarith)
      have hδbound : 1/(a:ℝ)-1/(2+4*(a:ℝ))≤5/6 := by
        have hD : 0<2+4*(a:ℝ) := by positivity
        rw [div_sub_div _ _ ha0.ne' hD.ne']
        apply (div_le_iff₀ (mul_pos ha0 hD)).mpr
        have H : (a:ℝ)*((a:ℝ)-1) ≥ 0 := mul_nonneg ha0.le (by linarith)
        nlinarith only [H,ha1]
      simpa only [Nat.cast_one,heq] using And.intro (sub_nonneg.mpr hpos) hδbound
    · have he2' : 2≤ell := by omega
      have he2 : (2:ℝ)≤ell := by exact_mod_cast he2'
      have hB := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤1+(a:ℝ) by linarith) he2
      have hB' := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) (show (2:ℝ)≤1+(a:ℝ) by linarith) 2
      rw [show (2:ℝ)=(2:ℕ) by norm_num, Real.rpow_natCast] at hB
      have hInv : 1/((1+(a:ℝ))^(ell:ℝ)-1)≤1/3 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hNeg : (1-r)/(2*(ell:ℝ)) ≤ (1-r)/4 :=
        div_le_div_of_nonneg_left hR1 (by norm_num) (by linarith)
      change 0≤r/2-(1-r)/(2*(ell:ℝ))+1/((1+(a:ℝ))^(ell:ℝ)-1) ∧
        r/2-(1-r)/(2*(ell:ℝ))+1/((1+(a:ℝ))^(ell:ℝ)-1)≤5/6
      constructor
      · linarith [one_div_pos.mpr hDen']
      · linarith [div_nonneg hR1 (show 0≤2*(ell:ℝ) by positivity)]
  exact peak_integer_three_from_delta ha0 he0 hδ.1 hδ.2 hc hc1

#print axioms integer_location_three
end PoweredBinomialRatios
