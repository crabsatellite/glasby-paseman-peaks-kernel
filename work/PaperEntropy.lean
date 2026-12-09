import PeakRate
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open Set Finset Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def weightedEntropy (a t : ℝ) : ℝ :=
  entropy t + t * Real.log a

noncomputable def paperRate (a t : ℝ) : ℝ :=
  sSup (weightedEntropy a '' Icc 0 t) - t * Real.log (1 + a)

theorem weightedEntropy_continuous (a : ℝ) : Continuous (weightedEntropy a) := by
  have h : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
  have he : weightedEntropy a = fun t =>
      -(t*Real.log t) - (1-t)*Real.log (1-t) + t*Real.log a := by
    funext t
    simp [weightedEntropy, entropy, neg_mul]
  rw [he]
  exact (Real.continuous_mul_log.neg.sub (Real.continuous_mul_log.comp h)).add
    (continuous_id.mul continuous_const)

theorem weightedEntropy_sub (a : ℝ) (ha : 0 < a) (t : ℝ) :
    weightedEntropy a t - t * Real.log (1 + a) = peakF a t := by
  rw [weightedEntropy, peakF, Real.log_div ha.ne' (by positivity)]
  ring

theorem weightedEntropy_hasDerivAt {a t : ℝ} (ha : 0 < a)
    (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (weightedEntropy a) (Real.log (a * (1 - t)) - Real.log t) t := by
  have ht2 : 0 < 1-t := sub_pos.mpr ht1
  have hleft := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
  have hright := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have h := ((hleft.neg.sub (hright.mul (hright.log ht2.ne'))).add
    ((hasDerivAt_id t).mul_const (Real.log a)))
  convert h using 1
  · funext x
    simp [weightedEntropy, entropy, neg_mul]
  · rw [Real.log_mul ha.ne' ht2.ne']
    simp only [Pi.sub_apply, id_eq, one_mul, zero_sub, neg_mul]
    field_simp [ht.ne', ht2.ne']
    ring

theorem weightedEntropy_sides {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (weightedEntropy a) (Icc 0 (binomP a)) ∧
    StrictAntiOn (weightedEntropy a) (Icc (binomP a) 1) := by
  have hp := binomP_pos ha
  have hp1 := binomP_lt_one ha
  have hb : 0 < 1+a := by positivity
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 (binomP a))
      (weightedEntropy_continuous a).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(weightedEntropy_hasDerivAt ha hx.1 (hx.2.trans hp1)).deriv]
    have h := (lt_div_iff₀ hb).mp hx.2
    exact sub_pos.mpr (Real.log_lt_log hx.1 (by nlinarith only [h]))
  · apply strictAntiOn_of_deriv_neg (convex_Icc (binomP a) 1)
      (weightedEntropy_continuous a).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(weightedEntropy_hasDerivAt ha (hp.trans hx.1) hx.2).deriv]
    have h := (div_lt_iff₀ hb).mp hx.1
    exact sub_neg.mpr (Real.log_lt_log (mul_pos ha (sub_pos.mpr hx.2))
      (by nlinarith only [h]))

theorem weightedEntropy_at_cutoff {a : ℝ} (ha : 0 < a) :
    weightedEntropy a (binomP a) = Real.log (1 + a) := by
  have hbase : 0 < 1+a := by positivity
  have hp : 1-binomP a = 1/(1+a) := by unfold binomP; field_simp; ring
  unfold weightedEntropy entropy
  rw [hp, Real.log_div one_ne_zero hbase.ne', Real.log_one]
  rw [show Real.log (binomP a) = Real.log a - Real.log (1+a) by
    unfold binomP; exact Real.log_div ha.ne' hbase.ne']
  rw [← hp]
  ring

theorem paperRate_le_cutoff {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (htp : t ≤ binomP a) : paperRate a t = peakF a t := by
  have h : IsGreatest (weightedEntropy a '' Icc 0 t) (weightedEntropy a t) := by
    refine ⟨⟨t, ⟨ht, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (weightedEntropy_sides ha).1.monotoneOn ⟨hx.1, hx.2.trans htp⟩ ⟨ht, htp⟩ hx.2
  rw [paperRate, h.csSup_eq, weightedEntropy_sub a ha]

theorem paperRate_ge_cutoff {a t : ℝ} (ha : 0 < a) (hpt : binomP a ≤ t)
    (ht : t ≤ 1) : paperRate a t = (1 - t) * Real.log (1 + a) := by
  have hp := (binomP_pos ha).le
  have hp1 := (binomP_lt_one ha).le
  have h : IsGreatest (weightedEntropy a '' Icc 0 t) (weightedEntropy a (binomP a)) := by
    refine ⟨⟨binomP a, ⟨hp, hpt⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x (binomP a) with hx' | hx'
    · exact (weightedEntropy_sides ha).1.monotoneOn ⟨hx.1, hx'⟩ ⟨hp, le_rfl⟩ hx'
    · exact (weightedEntropy_sides ha).2.antitoneOn ⟨le_rfl, hp1⟩ ⟨hx', hx.2.trans ht⟩ hx'
  rw [paperRate, h.csSup_eq, weightedEntropy_at_cutoff ha]
  ring

theorem paperRate_below_gap {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (htp : t ≤ binomP a) :
    paperRate a t ≤ Real.log (peakBase a) - 2*(t-peakRho a)^2 := by
  rw [paperRate_le_cutoff ha ht htp]
  rcases eq_or_lt_of_le ht with rfl | ht'
  · let p := peakRho a
    have hlim : Tendsto (peakF a) (𝓝[>] (0:ℝ)) (𝓝 (peakF a 0)) := by
      have hcont : Continuous (peakF a) := by
        rw [show peakF a = fun x => weightedEntropy a x-x*Real.log (1+a) from
          funext (fun x => (weightedEntropy_sub a ha x).symm)]
        exact (weightedEntropy_continuous a).sub (continuous_id.mul continuous_const)
      exact hcont.continuousAt.continuousWithinAt
    have hg : Tendsto (fun y => Real.log (peakBase a)-2*(y-p)^2) (𝓝[>] (0:ℝ))
        (𝓝 (Real.log (peakBase a)-2*((0:ℝ)-p)^2)) :=
      ((continuous_const.sub (continuous_const.mul
        ((continuous_id.sub continuous_const).pow 2))).continuousAt.continuousWithinAt)
    apply le_of_tendsto_of_tendsto hlim hg
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))]
      with y hy0 hy1
    exact peak_F_gap ha hy0 hy1
  · exact peak_F_gap ha ht' (htp.trans_lt (binomP_lt_one ha))

theorem paperRate_unique_maximum {a : ℝ} (ha : 0 < a) :
    paperRate a (peakRho a) = Real.log (peakBase a) ∧
      ∀ t ∈ Icc (0:ℝ) 1, t ≠ peakRho a → paperRate a t < paperRate a (peakRho a) := by
  have hp := binomP_pos ha
  have hp1 := (binomP_lt_one ha).le
  have hρ := peakRho_lt_p ha
  have hval : paperRate a (peakRho a) = Real.log (peakBase a) := by
    rw [paperRate_le_cutoff ha (peakRho_pos ha).le hρ.le, peak_F_value ha]
  refine ⟨hval, fun t ht hne => ?_⟩
  rw [hval]
  by_cases htp : t ≤ binomP a
  · exact (paperRate_below_gap ha ht.1 htp).trans_lt (by
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)])
  · have htp' := le_of_not_ge htp
    have hlog : 0 < Real.log (1+a) := Real.log_pos (by linarith)
    have hle : paperRate a t ≤ paperRate a (binomP a) := by
      rw [paperRate_ge_cutoff ha htp' ht.2, paperRate_ge_cutoff ha le_rfl hp1]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left htp' 1) hlog.le
    exact (hle.trans (paperRate_below_gap ha hp.le le_rfl)).trans_lt (by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hρ)])

theorem choose_entropy_bound {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (n.choose i : ℝ) ≤ Real.exp ((n:ℝ) * entropy ((i:ℝ)/n)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
  · simp [entropy]
  rcases eq_or_lt_of_le hi with rfl | hin
  · simp [div_self hn'.ne', entropy]
  let t := (i:ℝ)/n
  have ht : 0 < t := div_pos (by exact_mod_cast hi0) hn'
  have ht1 : t < 1 := (div_lt_one hn').mpr (by exact_mod_cast hin)
  have hkl : binomialKL (1/2) t = Real.log 2 - entropy t := by
    unfold binomialKL entropy
    rw [Real.log_div ht.ne' (by norm_num), Real.log_div (sub_pos.mpr ht1).ne' (by norm_num)]
    norm_num [Real.log_div]
    ring
  have hmass : binomialMass (1/2) n i = (n.choose i:ℝ)*Real.exp (-(n:ℝ)*Real.log 2) := by
    unfold binomialMass
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, mul_assoc, ← pow_add,
      show i+(n-i)=n by omega, ← Real.rpow_natCast]
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/2), Real.log_div one_ne_zero (by norm_num),
      Real.log_one]
    ring_nf
  have h := interior_entropy_bound (p := (1/2:ℝ)) (by norm_num) (by norm_num) hi0 hin
  change binomialMass (1/2) n i ≤ Real.exp (-(n:ℝ)*binomialKL (1/2) t) at h
  rw [hmass, hkl, show -(n:ℝ)*(Real.log 2 - entropy t) =
      (n:ℝ)*entropy t + (-(n:ℝ)*Real.log 2) by ring, Real.exp_add] at h
  exact le_of_mul_le_mul_right h (Real.exp_pos _)

theorem paper_ratio_global_bound {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell)
    {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    ratio ell a n r ≤
      ((n:ℝ)+1)*((r:ℝ)+1)^ell*Real.exp (ell*(n:ℝ)*paperRate a ((r:ℝ)/n)) := by
  let t := (r:ℝ)/n
  let M := sSup (weightedEntropy a '' Icc 0 t)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 ≤ t := by positivity
  have hBdd : BddAbove (weightedEntropy a '' Icc 0 t) :=
    (isCompact_Icc.image (weightedEntropy_continuous a)).bddAbove
  have hterm (i : ℕ) (hi : i ≤ r) : summand ell a n i ≤ Real.exp (ell*(n:ℝ)*M) := by
    let u := (i:ℝ)/n
    have hu : u ∈ Icc 0 t := ⟨by positivity, div_le_div_of_nonneg_right
      (by exact_mod_cast hi) hn'.le⟩
    have hMu : weightedEntropy a u ≤ M := le_csSup hBdd ⟨u, hu, rfl⟩
    have hchoose := Real.rpow_le_rpow (by positivity : 0 ≤ (n.choose i:ℝ))
      (choose_entropy_bound hn (hi.trans hr)) hell.le
    unfold summand
    refine (mul_le_mul_of_nonneg_right hchoose (Real.rpow_nonneg ha.le _)).trans ?_
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.rpow_def_of_pos ha,
      ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he : (n:ℝ)*u = i := by dsimp [u]; field_simp
    calc
      (n:ℝ)*entropy u*ell + Real.log a*(ell*(i:ℝ)) =
          ell*(n:ℝ)*weightedEntropy a u := by
        unfold weightedEntropy
        linear_combination -(ell*Real.log a)*he
      _ ≤ ell*(n:ℝ)*M := mul_le_mul_of_nonneg_left hMu (by positivity)
  have hSum : rowPrefix (summand ell a n) r ≤ ((n:ℝ)+1)*Real.exp (ell*(n:ℝ)*M) := by
    calc
      rowPrefix (summand ell a n) r ≤ ∑ _i ∈ range (r+1), Real.exp (ell*(n:ℝ)*M) :=
        Finset.sum_le_sum fun i hi => hterm i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = ((r:ℝ)+1)*Real.exp (ell*(n:ℝ)*M) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hr)
        (Real.exp_pos _).le
  have hN : 0 ≤ rowPrefix (summand ell a n) r := Finset.sum_nonneg fun i hi =>
    (summand_pos hell ha ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hr)).le
  change rowPrefix (summand ell a n) r / fullSum ell a r ≤ _
  calc
    _ ≤ (((n:ℝ)+1)*Real.exp (ell*(n:ℝ)*M))/((1+a)^(ell*(r:ℝ))/((r:ℝ)+1)^ell) :=
      (div_le_div_of_nonneg_left hN (by positivity)
        (denominator_polynomial_lower hell ha r)).trans
        (div_le_div_of_nonneg_right hSum (by positivity))
    _ = _ := by
      rw [Real.rpow_def_of_pos (show 0 < 1+a by positivity), div_div_eq_mul_div, mul_assoc,
        mul_comm (Real.exp _) (((r:ℝ)+1)^ell), ← mul_assoc, mul_div_assoc, ← Real.exp_sub]
      congr 1
      apply congrArg Real.exp
      have he : (n:ℝ)*t = r := by dsimp [t]; field_simp
      change _ = ell*(n:ℝ)*(M-t*Real.log (1+a))
      linear_combination (ell*Real.log (1+a))*he

theorem paper_ratio_global_off_peak {a ell ε : ℝ} (ha : 0 < a) (hell : 0 < ell)
    (hε : 0 < ε) {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (hsep : ε ≤ |(r:ℝ)/n-peakRho a|) :
    ratio ell a n r ≤
      ((n:ℝ)+1)*((r:ℝ)+1)^ell*peakBase a^(ell*(n:ℝ)) *
        Real.exp (-(min (ell*ε^2/2) (ell*ε*Real.log (1+a)/2))*(n:ℝ)) := by
  let t := (r:ℝ)/n
  let p := binomP a
  let ρ := peakRho a
  let L := Real.log (1+a)
  let c := min (ε^2/2) (ε*L/2)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hr)
  have hp : 0 < p := binomP_pos ha
  have hp1 : p ≤ 1 := (binomP_lt_one ha).le
  have hρ : ρ < p := peakRho_lt_p ha
  have hL : 0 < L := Real.log_pos (by linarith)
  change ε ≤ |t-ρ| at hsep
  have hg : paperRate a t ≤ Real.log (peakBase a) - c := by
    by_cases htp : t ≤ p
    · have hsq : ε^2 ≤ (t-ρ)^2 := by
        rw [← sq_abs (t-ρ)]
        exact pow_le_pow_left₀ hε.le hsep 2
      have hc : c ≤ ε^2/2 := min_le_left ..
      have hbelow : paperRate a t ≤ Real.log (peakBase a) - 2*(t-ρ)^2 :=
        paperRate_below_gap ha ht htp
      exact hbelow.trans (by linarith only [hsq, hc, sq_nonneg (t-ρ)])
    · have hpt : p ≤ t := le_of_not_ge htp
      have hsep' : ε ≤ t-ρ := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr (hρ.le.trans hpt))] using hsep
      have hlin : paperRate a t = paperRate a p - (t-p)*L := by
        rw [paperRate_ge_cutoff ha hpt ht1, paperRate_ge_cutoff ha le_rfl hp1]
        dsimp [L, p]
        ring
      have hgap := paperRate_below_gap ha hp.le (le_refl p)
      by_cases hfar : ε/2 ≤ p-ρ
      · have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ε/2) hfar 2
        have hnonneg := mul_nonneg (sub_nonneg.mpr hpt) hL.le
        have hc : c ≤ ε^2/2 := min_le_left ..
        linarith
      · have htg : ε/2 ≤ t-p := by linarith
        have hsmall := mul_le_mul_of_nonneg_right htg hL.le
        have hc : c ≤ ε*L/2 := min_le_right ..
        linarith [sq_nonneg (p-ρ)]
  have hB : 0 < peakBase a := by unfold peakBase; positivity
  refine (paper_ratio_global_bound ha hell hn hr).trans ?_
  rw [Real.rpow_def_of_pos hB, mul_assoc (((n:ℝ)+1)*((r:ℝ)+1)^ell), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hscale := mul_le_mul_of_nonneg_left hg (mul_pos hell hn').le
  have hc : ell*c = min (ell*ε^2/2) (ell*ε*L/2) := by
    rw [show c = min (ε^2/2) (ε*L/2) from rfl, mul_min_of_nonneg _ _ hell.le]
    ring_nf
  rw [← hc]
  linarith only [hscale]

#print axioms paperRate_le_cutoff
#print axioms paperRate_ge_cutoff
#print axioms paperRate_unique_maximum
#print axioms paper_ratio_global_bound
#print axioms paper_ratio_global_off_peak
end PoweredBinomialRatios
