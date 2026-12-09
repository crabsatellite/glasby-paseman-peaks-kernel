import DistributionVariance
import SquareLogConcave

namespace PoweredBinomialRatios

theorem mean_mu_one (a : ℝ) : peakMu 1 a=1/a := by
  unfold peakMu
  rw [Real.rpow_one]
  ring

theorem mass_constant_one {a : ℝ} (ha : 0<a) :
    paperPeakConstant 1 a*Real.sqrt (2*Real.pi*peakSigma2 1 a)=(1+a)/a := by
  let b := 1+a
  let c := 1+2*a
  have hb : 0<b := by dsimp [b]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hR : peakRho a=a/c := peakRho_formula ha
  have hS : 1-peakRho a=b/c := by rw [hR]; dsimp [b,c]; field_simp; ring
  have hσ : peakSigma2 1 a=a*b/c^2 := by unfold peakSigma2; rw [hS,hR]; ring
  rw [← peak_A_at_rho ha zero_lt_one,hσ]
  unfold peakA
  rw [hS,peak_q_at_rho ha,hR]
  change _ = b/a
  norm_num only [sub_self,zero_div,Real.rpow_zero,Real.rpow_one,Real.sqrt_one,← Real.sqrt_eq_rpow]
  rw [show 2*Real.pi*(a*b/c^2)=2*Real.pi*((a/c)*(b/c)) by ring,
    Real.sqrt_mul (by positivity : (0:ℝ)≤2*Real.pi),
    Real.sqrt_mul (show 0≤a/c by positivity)]
  have hπ := Real.sqrt_pos_of_pos (show 0<2*Real.pi by positivity)
  have hs := Real.sqrt_pos_of_pos (show 0<a/c by positivity)
  have ht := Real.sqrt_pos_of_pos (show 0<b/c by positivity)
  have hd : 0<1-b⁻¹ := sub_pos.mpr ((inv_lt_one₀ hb).mpr (by dsimp [b]; linarith))
  change 1/Real.sqrt (2*Real.pi)*(1/(Real.sqrt (a/c)*Real.sqrt (b/c)*(1-b⁻¹)))*
    (Real.sqrt (2*Real.pi)*(Real.sqrt (a/c)*Real.sqrt (b/c)))=b/a
  field_simp [hπ.ne',hs.ne',ht.ne',hd.ne',ha.ne',hb.ne']
  dsimp [b]
  rw [show 1+a-1=a by ring, div_self ha.ne']

theorem square_nonincrease_propagates {a : ℝ} (ha : 0<a) {n r j : ℕ}
    (_hr : r<n) (hj : r<j) (hjn : j<n)
    (h : ratio 2 a n (r+1) ≤ ratio 2 a n r) :
    ratio 2 a n (j+1) < ratio 2 a n j := by
  induction j, hj using Nat.le_induction with
  | base =>
    apply next_decreases ha (by omega) hjn
    simpa using h
  | succ j hle ih =>
    apply next_decreases ha (by omega) hjn
    simpa using (ih (by omega)).le

theorem square_unimodal_and_adjacent_peaks {a : ℝ} (ha : 0<a) (n : ℕ) :
    ∃ r, IsPeak 2 a n r ∧
      (∀ i < r, ratio 2 a n i≤ratio 2 a n (i+1)) ∧
      (∀ i, r ≤ i → i < n → ratio 2 a n (i+1)≤ratio 2 a n i) ∧
      (∀ j, IsPeak 2 a n j → j≤r+1 ∧ r≤j) := by
  classical
  let P : ℕ → Prop := IsPeak 2 a n
  have hx : ∃ r, P r := peak_exists 2 a n
  let r := Nat.find hx
  have hr : IsPeak 2 a n r := Nat.find_spec hx
  have hrn := hr.1
  have hpost (i : ℕ) (hi : r ≤ i) (hin : i < n) : ratio 2 a n (i+1)≤ratio 2 a n i := by
    rcases eq_or_lt_of_le hi with rfl | hi
    · exact hr.2 _ (by omega)
    · exact (square_nonincrease_propagates ha (by omega) hi hin (hr.2 _ (by omega))).le
  refine ⟨r,hr,?_,hpost,?_⟩
  · intro i hi
    by_contra! h
    rcases Nat.eq_or_lt_of_le (show i + 1 ≤ r by omega) with he|he
    · rw [← he] at hr
      rw [← he] at hrn
      exact (not_lt_of_ge (hr.2 i (by omega))) h
    · have H : ∀ j : ℕ, i < j → j ≤ n → ratio 2 a n j < ratio 2 a n i := by
        intro j hj hjn
        induction j, hj using Nat.le_induction with
        | base => exact h
        | succ j hle ih =>
          exact (square_nonincrease_propagates ha (by omega) (by omega) (by omega) h.le).trans
            (ih (by omega))
      exact (not_lt_of_ge (hr.2 i (by omega))) (H r hi hr.1)
  · intro j hj
    have hjr : r≤j := Nat.find_min' hx hj
    have hjn := hj.1
    refine ⟨?_,hjr⟩
    by_contra! h
    have H := square_nonincrease_propagates ha (show r<n by omega)
      (show r<j-1 by omega) (show j-1<n by omega) (hr.2 (r+1) (by omega))
    rw [show j-1+1=j by omega] at H
    exact (not_lt_of_ge (hj.2 (j-1) (by omega))) H

#print axioms mean_mu_one
#print axioms mass_constant_one
#print axioms square_unimodal_and_adjacent_peaks
end PoweredBinomialRatios
