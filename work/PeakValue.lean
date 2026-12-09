import AdjacentRatio

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

lemma peakSigma2_pos {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    0 < peakSigma2 ell a :=
  div_pos (mul_pos (peakRho_pos ha) (sub_pos.mpr ((peakRho_lt_p ha).trans (binomP_lt_one ha)))) hell

lemma fpp_sigma_identity {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    ell*peakFpp (peakRho a) = -(peakSigma2 ell a)⁻¹ := by
  have hp := peakRho_pos ha
  have hp1 := sub_pos.mpr ((peakRho_lt_p ha).trans (binomP_lt_one ha))
  unfold peakFpp peakSigma2
  field_simp [hp.ne',hp1.ne',hell.ne']

noncomputable def peakLogLead (ell a n : ℝ) :=
  ell*n*Real.log (peakBase a)+peakG ell a (peakRho a)-Real.log (Real.sqrt n)

noncomputable def peakValueCorrection (ell a s : ℝ) :=
  peakH ell a (peakRho a)+
    ((peakDelta ell a)^2-(s-peakDelta ell a)^2)/(2*peakSigma2 ell a)

theorem bounded_shift_log_value {a ell l u R : ℝ} (ha : 0 < a) (hell : 0 < ell)
    (hl : 0 < l) (hρ : peakRho a ∈ Icc l u) (hu : u < binomP a) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      (r:ℝ)/n ∈ Icc l u → |(r:ℝ)-peakRho a*(n:ℝ)| ≤ R →
      |Real.log (ratio ell a n r) -
        (peakLogLead ell a n + peakValueCorrection ell a ((r:ℝ)-peakRho a*(n:ℝ))/(n:ℝ))|
        ≤ C/(n:ℝ)^2 := by
  let ρ := peakRho a
  let σ := peakSigma2 ell a
  let δ := peakDelta ell a
  have hσ : 0<σ := peakSigma2_pos ha hell
  have htpos (x : ℝ) (hx : x ∈ Icc l u) := hl.trans_le hx.1
  have htp (x : ℝ) (hx : x ∈ Icc l u) := hx.2.trans_lt hu
  have ht1 (x : ℝ) (hx : x ∈ Icc l u) := (htp x hx).trans (binomP_lt_one ha)
  obtain ⟨B,hB,hB'⟩ := log_master_expansion hell ha hl (hρ.1.trans hρ.2) hu
  have hf (x : ℝ) (hx : x ∈ Icc l u) := peakSmoothFpp (htpos x hx) (ht1 x hx) 2
  have hg (x : ℝ) (hx : x ∈ Icc l u) := peakSmoothGSlope hell ha (htpos x hx) (htp x hx) 2
  have hh (x : ℝ) (hx : x ∈ Icc l u) := peakSmoothH hell ha (htpos x hx) (htp x hx) 2
  obtain ⟨L,hL,hL'⟩ := derivative_bounds_compact hf
  obtain ⟨J,hJ,hJ'⟩ := derivative_bounds_compact hg
  obtain ⟨K,hK,hK'⟩ := derivative_bounds_compact hh
  refine ⟨B+ell*L*R^3+J*R^2+K*R,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hB'] with n hn hLog
  intro r ht hs
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let t := (r:ℝ)/n
  let s := (r:ℝ)-ρ*(n:ℝ)
  have htS : t-ρ=s/(n:ℝ) := by dsimp [t,s]; field_simp
  have hΔ : |t-ρ|≤R/(n:ℝ) := by
    rw [htS,abs_div,abs_of_pos hn']
    exact div_le_div_of_nonneg_right hs hn'.le
  have hF := second_taylor_unordered (x := ρ) (y := t) hρ ht hL
    (fun x hx => peak_F_hasDeriv ha (htpos x hx) (ht1 x hx))
    (fun x hx => peak_slope_hasDeriv a (htpos x hx) (ht1 x hx))
    (fun x hx => ((hf x hx).differentiableAt (by norm_num)).hasDerivAt) hL'
  rw [show peakSlope a ρ=0 from peak_slope_zero ha,zero_mul,sub_zero,
    show peakF a ρ=Real.log (peakBase a) from peak_F_value ha] at hF
  have hG := first_taylor_unordered (x := ρ) (y := t) hρ ht hJ
    (fun x hx => peak_G_hasDeriv hell ha (htpos x hx) (htp x hx))
    (fun x hx => ((hg x hx).differentiableAt (by norm_num)).hasDerivAt) hJ'
  have hH := mvt_bound_unordered (x := ρ) (y := t) hρ ht
    (fun x hx => ((hh x hx).differentiableAt (by norm_num)).hasDerivAt) hK'
  let FErr := peakF a t-Real.log (peakBase a)-peakFpp ρ/2*(t-ρ)^2
  let GErr := peakG ell a t-peakG ell a ρ-peakGSlope ell a ρ*(t-ρ)
  let HErr := peakH ell a t-peakH ell a ρ
  have hF' : |ell*(n:ℝ)*FErr|≤ell*L*R^3/(n:ℝ)^2 := by
    rw [abs_mul,abs_of_pos (mul_pos hell hn')]
    have h := (mul_le_mul_of_nonneg_left (show |FErr|≤L*|t-ρ|^3 from hF) (mul_pos hell hn').le)
    refine (h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hΔ 3) hL) (mul_pos hell hn').le)).trans_eq ?_
    field_simp [hn'.ne']
  have hG' : |GErr|≤J*R^2/(n:ℝ)^2 := by
    have H : (t-ρ)^2 ≤ (R/(n:ℝ))^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    exact (hG.trans (mul_le_mul_of_nonneg_left H hJ)).trans_eq (by ring)
  have hH' : |HErr/(n:ℝ)|≤K*R/(n:ℝ)^2 := by
    rw [abs_div,abs_of_pos hn']
    exact (div_le_div_of_nonneg_right (hH.trans (mul_le_mul_of_nonneg_left hΔ hK)) hn'.le).trans_eq (by ring)
  have hCoeff :
      ell*(n:ℝ)*(peakFpp ρ/2*(t-ρ)^2)+peakGSlope ell a ρ*(t-ρ)+peakH ell a ρ/(n:ℝ) =
        peakValueCorrection ell a s/(n:ℝ) := by
    rw [htS]
    have H₁ : ell*peakFpp ρ = -σ⁻¹ := fpp_sigma_identity ha hell
    have H₂ : σ*peakGSlope ell a ρ=δ := peak_delta_formula ha hell
    have H₂' : peakGSlope ell a ρ=δ/σ := (eq_div_iff hσ.ne').mpr (by rwa [mul_comm])
    rw [show ell*(n:ℝ)*(peakFpp ρ/2*(s/(n:ℝ))^2) =
      (ell*peakFpp ρ)*(n:ℝ)/2*(s/(n:ℝ))^2 by ring,H₁,H₂']
    change _ = (peakH ell a ρ+(δ^2-(s-δ)^2)/(2*σ))/(n:ℝ)
    field_simp [hσ.ne',hn'.ne']
    ring
  let LogErr := Real.log (ratio ell a n r) -
    (ell*(n:ℝ)*peakF a t+peakG ell a t-Real.log (Real.sqrt n)+peakH ell a t/(n:ℝ))
  have hLogErr : |LogErr| ≤ B/(n:ℝ)^2 := hLog r ht
  change |Real.log (ratio ell a n r)-(peakLogLead ell a n+peakValueCorrection ell a s/(n:ℝ))| ≤ _
  rw [← hCoeff,show Real.log (ratio ell a n r) -
    (peakLogLead ell a n+
      (ell*(n:ℝ)*(peakFpp ρ/2*(t-ρ)^2)+peakGSlope ell a ρ*(t-ρ)+peakH ell a ρ/(n:ℝ))) =
    LogErr+ell*(n:ℝ)*FErr+GErr+HErr/(n:ℝ) by
      dsimp [LogErr,peakLogLead,FErr,GErr,HErr,ρ]; ring]
  have hadd {x y u v : ℝ} (h : |x|≤u) (h' : |y|≤v) : |x+y|≤u+v :=
    (abs_add_le _ _).trans (add_le_add h h')
  exact (hadd (hadd (hadd hLogErr hF') hG') hH').trans_eq (by ring)

#print axioms bounded_shift_log_value
end PoweredBinomialRatios

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def scaledPeakLead (ell a n : ℝ) :=
  peakA ell a (peakRho a)/Real.sqrt n * peakBase a^(ell*n)

lemma scaledPeakLead_log {ell a n : ℝ} (ha : 0 < a) (hell : 0 < ell) (hn : 0 < n) :
    Real.exp (peakLogLead ell a n)=scaledPeakLead ell a n := by
  have hp := peakRho_pos ha
  have hpp := peakRho_lt_p ha
  have hA := peak_A_pos hell ha hp hpp
  have hB : 0 < peakBase a := by unfold peakBase; positivity
  unfold peakLogLead scaledPeakLead
  rw [Real.exp_sub,Real.exp_add,← peak_log_A hell ha hp hpp,Real.exp_log hA,
    Real.exp_log (Real.sqrt_pos_of_pos hn),Real.rpow_def_of_pos hB]
  ring_nf

theorem bounded_shift_value {a ell l u R : ℝ} (ha : 0 < a) (hell : 0 < ell)
    (hl : 0 < l) (hρ : peakRho a ∈ Icc l u) (hu : u < binomP a) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      (r:ℝ)/n ∈ Icc l u → |(r:ℝ)-peakRho a*(n:ℝ)| ≤ R →
      ∃ E : ℝ, |E| ≤ C/(n:ℝ)^2 ∧
        ratio ell a n r = scaledPeakLead ell a n *
          (1+peakValueCorrection ell a ((r:ℝ)-peakRho a*(n:ℝ))/(n:ℝ)+E) := by
  obtain ⟨C,hC,hL⟩ := bounded_shift_log_value ha hell hl hρ hu hR
  have hCont : Continuous (peakValueCorrection ell a) := by unfold peakValueCorrection; fun_prop
  obtain ⟨B,hB,hB'⟩ := compact_bound_nonneg (l := -R) (u := R) hCont.continuousOn
  obtain ⟨m,hm⟩ := exists_nat_ge (B+C)
  refine ⟨(B+C)^2+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max m 1),hL] with n hn hLog
  intro r ht hs
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (le_trans (le_max_right m 1) hn)
  have hn' : (0:ℝ)<n := by linarith
  have hRle : r ≤ n := by
    have h : (r:ℝ)/n ≤ 1 := ht.2.trans (hu.trans (binomP_lt_one ha)).le
    exact_mod_cast (div_le_one hn').mp h
  let s := (r:ℝ)-peakRho a*(n:ℝ)
  let D := peakValueCorrection ell a s/(n:ℝ)
  let d := Real.log (ratio ell a n r)-(peakLogLead ell a n+D)
  let x := D+d
  have hD' : |peakValueCorrection ell a s| ≤ B := hB' s (abs_le.mp hs)
  have hD : |D|≤B/(n:ℝ) := by
    dsimp [D]
    rw [abs_div,abs_of_pos hn']
    exact div_le_div_of_nonneg_right hD' hn'.le
  have hd : |d|≤C/(n:ℝ)^2 := hLog r ht hs
  have hx : |x|≤(B+C)/(n:ℝ) := by
    have h := div_le_div_of_nonneg_left hC hn' (show (n:ℝ)≤(n:ℝ)^2 by nlinarith)
    exact ((abs_add_le D d).trans (add_le_add hD (hd.trans h))).trans_eq (by ring)
  have hx1 : |x|≤1 := hx.trans ((div_le_one hn').mpr
    (hm.trans (by exact_mod_cast (le_trans (le_max_left m 1) hn))))
  let E := Real.exp x-1-D
  refine ⟨E,?_,?_⟩
  · have hE : E=(Real.exp x-1-x)+d := by dsimp [E,x]; ring
    rw [hE]
    have hSq : x^2≤((B+C)/(n:ℝ))^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx _
    exact ((abs_add_le _ _).trans (add_le_add ((Real.abs_exp_sub_one_sub_id_le hx1).trans hSq) hd)).trans_eq
      (by ring)
  · have hE : 1+D+E=Real.exp x := by dsimp [E]; ring
    change ratio ell a n r=scaledPeakLead ell a n*(1+D+E)
    rw [hE,← scaledPeakLead_log ha hell hn',← Real.exp_add,← Real.exp_log (ratio_pos hell ha hRle)]
    congr 1
    dsimp [x,d]
    ring

#print axioms bounded_shift_value
end PoweredBinomialRatios
