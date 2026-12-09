import PeakDerivatives

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

theorem log_master_expansion {ell a l u : ℝ}
    (hell : 0 < ell) (ha : 0 < a) (hl : 0 < l) (hlu : l ≤ u) (hu : u < binomP a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      let t := (r:ℝ)/n
      t ∈ Icc l u →
      |Real.log (ratio ell a n r) -
        (ell*(n:ℝ)*peakF a t+peakG ell a t-Real.log (Real.sqrt n)+peakH ell a t/(n:ℝ))| ≤ C/(n:ℝ)^2 := by
  obtain ⟨C,hC,hM⟩ := master_ratio_expansion hell ha hl hlu hu
  have hU := hu.trans (binomP_lt_one ha)
  have ht0 (t : ℝ) (ht : t ∈ Icc l u) := hl.trans_le ht.1
  have ht1 (t : ℝ) (ht : t ∈ Icc l u) := ht.2.trans_lt hU
  have hnz (t : ℝ) (ht : t ∈ Icc l u) : t ≠ 0 := (ht0 t ht).ne'
  have hnz' (t : ℝ) (ht : t ∈ Icc l u) : 1-t ≠ 0 := (sub_pos.mpr (ht1 t ht)).ne'
  have hq : ContinuousOn (endpointQt ell a) (Icc l u) :=
    fun t ht => (endpointQt_hasDeriv (ell := ell) ha (ht0 t ht) (ht1 t ht)).continuousAt.continuousWithinAt
  have hT : ContinuousOn (terminalCorrection ell) (Icc l u) := by
    unfold terminalCorrection
    exact (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.div (by fun_prop) (fun t ht => mul_ne_zero (hnz t ht) (hnz' t ht))))).div_const 12
  have hE : ContinuousOn (endpointE₁ ell a) (Icc l u) := by
    unfold endpointE₁
    apply (continuousOn_const.mul ((hq.pow 2 |>.div continuous_id.continuousOn hnz).add
      (hq.div (by fun_prop) hnz'))).div ((continuousOn_const.sub hq).pow 2)
    intro t ht
    exact pow_ne_zero _ (sub_pos.mpr (endpointQt_lt_one hell ha (ht0 t ht) (ht.2.trans_lt hu))).ne'
  obtain ⟨L,hL,hH⟩ := compact_bound_nonneg (f := peakH ell a)
    ((hT.add hE).sub (continuousOn_const.div continuous_id.continuousOn hnz))
  obtain ⟨m,hm⟩ := exists_nat_ge (2*(L+C))
  refine ⟨2*(L+C)^2+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max m 1),hM] with n hn hExp
  intro r t ht
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right m 1) hn)
  have hn' : (0:ℝ)<n := by linarith
  obtain ⟨E,hE',he⟩ := hExp r ht
  let x := peakH ell a t/(n:ℝ)+E
  have hx : |x| ≤ (L+C)/(n:ℝ) := by
    dsimp [x]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hn']
    exact (add_le_add (div_le_div_of_nonneg_right (hH t ht) hn'.le)
      (hE'.trans (div_le_div_of_nonneg_left hC hn' (by nlinarith)))).trans_eq (by ring)
  have hsmall : |x| ≤ 1/2 := hx.trans ((div_le_iff₀ hn').mpr (by
    have h := hm.trans (show (m:ℝ) ≤ n by exact_mod_cast (le_trans (le_max_left m 1) hn))
    linarith))
  have hpos : 0 < 1+x := by linarith [(abs_le.mp hsmall).1]
  have hA := peak_A_pos hell ha (ht0 t ht) (ht.2.trans_lt hu)
  have hs := Real.sqrt_pos_of_pos hn'
  change |Real.log (ratio ell a n r) - _| ≤ _
  have heq : ratio ell a n r = peakA ell a t/Real.sqrt n*Real.exp (ell*(n:ℝ)*peakF a t)*(1+x) := by
    rw [he]
    dsimp [x]
    ring
  rw [heq,Real.log_mul (by positivity) hpos.ne',Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_div hA.ne' hs.ne',Real.log_exp,peak_log_A hell ha (ht0 t ht) (ht.2.trans_lt hu)]
  rw [show (peakG ell a t-Real.log (Real.sqrt n)+ell*(n:ℝ)*peakF a t+Real.log (1+x)) -
    (ell*(n:ℝ)*peakF a t+peakG ell a t-Real.log (Real.sqrt n)+peakH ell a t/(n:ℝ)) =
    (Real.log (1+x)-x)+E by dsimp [x]; ring]
  have hlog := log_sub_linear_bound (x := -x) (by rwa [abs_neg])
  rw [sub_neg_eq_add,← sub_eq_add_neg,neg_sq] at hlog
  have hsq : x^2 ≤ ((L+C)/(n:ℝ))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  exact ((abs_add_le _ _).trans (add_le_add (hlog.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))) hE')).trans_eq
    (by ring)

#print axioms log_master_expansion
end PoweredBinomialRatios
