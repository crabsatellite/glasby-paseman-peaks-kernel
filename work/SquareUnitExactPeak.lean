import SquareUnitSourceDomination
import SquareUnitSourceRowStep
import SquareUnitSourceRise

set_option autoImplicit false
open Finset
namespace PoweredBinomialRatios

/-- The highest nonleading coefficient is strictly larger than the
evaluation point in Theorem 1.2(b), by the exact formula of Lemma 2.6. -/
theorem sourcePeakA_top_gt_q (q : ℕ) (hq : 0 < q) :
    (q:ℝ) < sourcePeakA (q+1) ((2*(q+1):ℕ):ℤ) := by
  rw [show ((2*(q+1):ℕ):ℤ) = 2*((q+1:ℕ):ℤ) by omega, sourcePeakA_top]
  have hp : (2:ℝ)^3 ≤ (2:ℝ)^(2*(q+1)+1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast
  norm_num at hp
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

theorem sourcePeakX_last_negative (q : ℕ) (hq : 0 < q) :
    (sourcePeakX (q+1)).eval (q:ℝ) < 0 := by
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  let p : ℕ := 2*(q+1)
  rw [sourcePeakX_eval_charge]
  change (q:ℝ)^(p+1) - ∑ j ∈ range (p+1), sourcePeakA (q+1) (j:ℤ)*(q:ℝ)^j < 0
  rw [sum_range_succ, pow_succ]
  have htop : (q:ℝ) < sourcePeakA (q+1) (p:ℤ) := sourcePeakA_top_gt_q q hq
  have hlt := mul_lt_mul_of_pos_left htop (pow_pos hqR p)
  have hlower : 0 ≤ ∑ j ∈ range p, sourcePeakA (q+1) (j:ℤ)*(q:ℝ)^j := by
    apply sum_nonneg
    intro j hj
    have hj' := mem_range.mp hj
    exact mul_nonneg (sourcePeakA_nonneg (q+1) (by omega) (j:ℤ) (by dsimp [p] at hj'; omega))
      (pow_nonneg hqR.le j)
  linarith only [hlt, hlower, mul_comm ((q:ℝ)^p) (sourcePeakA (q+1) (p:ℤ))]

theorem square_unit_falls_at_source_peak (n : ℕ) (hn : 2 ≤ n) :
    let r := (n+2)/3
    ratio 2 1 n (r+1) < ratio 2 1 n r := by
  let r := (n+2)/3
  have hr : 0 < r := by dsimp [r]; omega
  have hrn : r < n := by dsimp [r]; omega
  let N : ℝ := ((r:ℝ)+1)/(3*(r:ℝ)+1)
  let H (m : ℕ) : Prop := N*(m.choose (r+1):ℝ)^2 <
    ∑ i ∈ range (r+1), (m.choose i:ℝ)^2
  have iff_H (m : ℕ) : ratio 2 1 m (r+1) < ratio 2 1 m r ↔ H m := by
    rw [square_unit_adjacent_falls_iff]
    have hf (j : ℕ) : summand 2 1 m j = (m.choose j:ℝ)^2 := by
      simp [square_summand 1 zero_le_one]
    unfold rowPrefix H N
    simp_rw [hf]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    rw [mul_comm ((3:ℝ)*(r:ℝ)+1)]
  have htop : H (3*r) :=
    (iff_H (3*r)).mp ((square_source_descent_at_last r hr).mp (sourcePeakX_last_negative r hr))
  have hstep (m : ℕ) (hm : r+1 ≤ m) : H (m+1) → H m :=
    square_source_row_step m r hm N
  apply (iff_H n).mpr
  have hrows : n=3*r ∨ n+1=3*r ∨ n+2=3*r := by dsimp [r]; omega
  rcases hrows with hn' | hn' | hn'
  · rwa [hn']
  · exact hstep n (by omega) (hn'.symm ▸ htop)
  · have htop' : H (n+1+1) := by rwa [show n+1+1=3*r by omega]
    exact hstep n (by omega) (hstep (n+1) (by omega) htop')

private theorem square_unit_earlier_rises (n r i : ℕ) (hrn : r ≤ n)
    (hi : i < r) (hr : ratio 2 1 n (r-1) < ratio 2 1 n r) :
    ratio 2 1 n i < ratio 2 1 n (i+1) := by
  by_cases h : i+1=r
  · rw [h,show i=r-1 by omega]
    exact hr
  · have hi' : i+1 < r := by omega
    have hn : i+1 < n := by omega
    have ht := square_unit_earlier_rises n r (i+1) hrn hi' hr
    have hsc := square_strict_logConcavity (a := (1:ℝ)) zero_lt_one (r := i+1) (by omega) hn
    have hp := ratio_pos (ell := (2:ℝ)) (a := (1:ℝ)) (by norm_num) zero_lt_one (by omega : i ≤ n)
    have hp' := ratio_pos (ell := (2:ℝ)) (a := (1:ℝ)) (by norm_num) zero_lt_one (by omega : i+1 ≤ n)
    rw [Nat.add_sub_cancel] at hsc
    by_contra! hh
    have hmul := mul_le_mul hh ht.le hp'.le hp.le
    rw [sq] at hsc
    exact (not_lt_of_ge hmul) hsc
termination_by r-i
decreasing_by omega

private theorem square_unit_later_falls (n r i : ℕ) (hr : 0 < r) (hi : r ≤ i)
    (hin : i < n) (hf : ratio 2 1 n (r+1) < ratio 2 1 n r) :
    ratio 2 1 n (i+1) < ratio 2 1 n i := by
  by_cases he : i=r
  · simpa [he] using hf
  · have h := square_unit_later_falls n r (i-1) hr (by omega) (by omega) hf
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at h
    exact next_decreases zero_lt_one (by omega) hin h.le
termination_by i
decreasing_by omega

private theorem exact_support_peak (n r i : ℕ) (hr : 0 < r) (hrn : r < n) (hi : i ≤ n)
    (hNe : i ≠ r)
    (hRise : ratio 2 1 n (r-1) < ratio 2 1 n r)
    (hFall : ratio 2 1 n (r+1) < ratio 2 1 n r) :
    ratio 2 1 n i < ratio 2 1 n r := by
  by_cases h : i < r
  · have hstep := square_unit_earlier_rises n r i hrn.le h hRise
    by_cases he : i+1=r
    · simpa [he] using hstep
    · exact hstep.trans (exact_support_peak n r (i+1) hr hrn (by omega) he hRise hFall)
  · have hstep := square_unit_later_falls n r (i-1) hr (by omega) (by omega) hFall
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at hstep
    by_cases he : i-1=r
    · simpa [he] using hstep
    · exact hstep.trans (exact_support_peak n r (i-1) hr hrn (by omega) he hRise hFall)
termination_by (i-r)+(r-i)
decreasing_by all_goals omega

/-- The exact square-power, unit-weight unique peak cited at line 81
of powered_binomial.tex; n≥2 is the source's nondegenerate range. -/
theorem square_unit_exact_peak (n : ℕ) (hn : 2 ≤ n) (i : ℕ) (hi : i ≤ n)
    (he : i ≠ (n+2)/3) :
    ratio 2 1 n i < ratio 2 1 n ((n+2)/3) := by
  let r := (n+2)/3
  have hr : 0 < r := by dsimp [r]; omega
  have hrn : r < n := by dsimp [r]; omega
  exact exact_support_peak n r i hr hrn hi he
    (square_unit_rises_at_source_peak n hn) (square_unit_falls_at_source_peak n hn)

end PoweredBinomialRatios
#print axioms PoweredBinomialRatios.sourcePeakA_top_gt_q
#print axioms PoweredBinomialRatios.sourcePeakX_last_negative
#print axioms PoweredBinomialRatios.square_unit_falls_at_source_peak
#print axioms PoweredBinomialRatios.square_unit_exact_peak
