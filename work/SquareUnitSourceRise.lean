import SquareUnitSourceRecurrence

open Finset

namespace PoweredBinomialRatios

noncomputable def sourceRiseBound (n r k : ℝ) : ℝ :=
  ((k+1)^2*k^2*(4*r-2))/((n-k)^2*(n-k+1)^2)+
    ((k+1)^2*(3*r-2))/(n-k)^2

private theorem sourceRiseBound_mono {n r x y : ℝ}
    (hr : 3 ≤ r) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < n) :
    sourceRiseBound n r x ≤ sourceRiseBound n r y := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hnum : (x+1)^2 ≤ (y+1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsq := pow_le_pow_left₀ hx hxy 2
  have hn : 0 < n-y := sub_pos.mpr hy
  have hden : (n-y)^2 ≤ (n-x)^2 := pow_le_pow_left₀ hn.le (by linarith) 2
  have hden' : (n-y+1)^2 ≤ (n-x+1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have ha : 0 ≤ 4*r-2 := by linarith
  have hb : 0 ≤ 3*r-2 := by linarith
  unfold sourceRiseBound
  refine add_le_add ?_ ?_
  · have hxy1 := mul_le_mul_of_nonneg_right (mul_le_mul hnum hsq
      (by positivity : 0 ≤ x^2) (by positivity : 0 ≤ (y+1)^2)) ha
    have hxy2 := mul_le_mul hden hden' (sq_nonneg (n-y+1)) (sq_nonneg (n-x))
    exact (div_le_div_of_nonneg_right hxy1 (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hxy2)
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hb)
      (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

private theorem sourceRiseBound_end (n r : ℕ) (hrel : r = (n+2)/3) (hn : 7 ≤ n) :
    sourceRiseBound n r ((r:ℝ)-1) ≤ r := by
  have hr : (3:ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
  have hr0 : 0 < (r:ℝ) := by linarith
  have hr1 : 0 < 2*(r:ℝ)-1 := by linarith
  have hr2 : 0 < 2*(r:ℝ) := by positivity
  have hr3 : 0 < 2*(r:ℝ)+1 := by positivity
  have hr4 : 0 < 2*(r:ℝ)+2 := by positivity
  have hc : n+2=3*r ∨ n+1=3*r ∨ n=3*r := by omega
  rcases hc with h₁ | h₂ | h₃
  · have h₁' : (n:ℝ)+2=3*(r:ℝ) := by exact_mod_cast h₁
    have hn' : (n:ℝ)=3*(r:ℝ)-2 := by linarith
    rw [hn', sourceRiseBound]
    have he : ((r:ℝ)-1+1)^2*((r:ℝ)-1)^2*(4*(r:ℝ)-2)/
          ((3*(r:ℝ)-2-((r:ℝ)-1))^2*(3*(r:ℝ)-2-((r:ℝ)-1)+1)^2)+
          ((r:ℝ)-1+1)^2*(3*(r:ℝ)-2)/(3*(r:ℝ)-2-((r:ℝ)-1))^2 =
        (r:ℝ)-((r:ℝ)-1)^2/(2*(2*(r:ℝ)-1)^2) := by
      rw [show (r:ℝ)-1+1=(r:ℝ) by ring,
        show 3*(r:ℝ)-2-((r:ℝ)-1)=2*(r:ℝ)-1 by ring,
        show 2*(r:ℝ)-1+1=2*(r:ℝ) by ring]
      field_simp [hr0.ne', hr1.ne', hr2.ne']
      ring_nf
      have hsq : 1-(r:ℝ)*4+(r:ℝ)^2*4 ≠ 0 := by nlinarith [sq_pos_of_pos hr1]
      field_simp [hsq]
      ring
    rw [he]
    exact sub_le_self _ (by positivity)
  · have h₂' : (n:ℝ)+1=3*(r:ℝ) := by exact_mod_cast h₂
    have hn' : (n:ℝ)=3*(r:ℝ)-1 := by linarith
    rw [hn', sourceRiseBound]
    have he : ((r:ℝ)-1+1)^2*((r:ℝ)-1)^2*(4*(r:ℝ)-2)/
          ((3*(r:ℝ)-1-((r:ℝ)-1))^2*(3*(r:ℝ)-1-((r:ℝ)-1)+1)^2)+
          ((r:ℝ)-1+1)^2*(3*(r:ℝ)-2)/(3*(r:ℝ)-1-((r:ℝ)-1))^2 =
        (r:ℝ)-(22*(r:ℝ)^2+r+4)/(4*(2*(r:ℝ)+1)^2) := by
      rw [show (r:ℝ)-1+1=(r:ℝ) by ring,
        show 3*(r:ℝ)-1-((r:ℝ)-1)=2*(r:ℝ) by ring]
      field_simp [hr0.ne', hr2.ne', hr3.ne']; ring
    rw [he]
    exact sub_le_self _ (by positivity)
  · have hn' : (n:ℝ)=3*(r:ℝ) := by exact_mod_cast h₃
    rw [hn', sourceRiseBound]
    have he : ((r:ℝ)-1+1)^2*((r:ℝ)-1)^2*(4*(r:ℝ)-2)/
          ((3*(r:ℝ)-((r:ℝ)-1))^2*(3*(r:ℝ)-((r:ℝ)-1)+1)^2)+
          ((r:ℝ)-1+1)^2*(3*(r:ℝ)-2)/(3*(r:ℝ)-((r:ℝ)-1))^2 =
        (r:ℝ)-(r:ℝ)*(42*(r:ℝ)^3+48*(r:ℝ)^2+34*r+4)/((2*(r:ℝ)+1)^2*(2*(r:ℝ)+2)^2) := by
      rw [show (r:ℝ)-1+1=(r:ℝ) by ring,
        show 3*(r:ℝ)-((r:ℝ)-1)=2*(r:ℝ)+1 by ring,
        show 2*(r:ℝ)+1+1=2*(r:ℝ)+2 by ring]
      field_simp [hr3.ne', hr4.ne']; ring
    rw [he]
    exact sub_le_self _ (by positivity)

theorem square_source_rise_prefix (n j : ℕ) (hn : 2 ≤ n)
    (hj : 1 ≤ j) (hjr : j ≤ (n+2)/3) :
    (3*((n+2)/3:ℕ)-2 : ℕ) * (∑ i ∈ range j, (n.choose i)^2) <
      ((n+2)/3) * (n.choose j)^2 := by
  let r := (n+2)/3
  by_cases hs : n ≤ 6
  · interval_cases n <;> interval_cases j <;>
      norm_num [Finset.sum_range_succ, Nat.choose]
  have hn7 : 7 ≤ n := by omega
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hnR : (7:ℝ) ≤ n := by exact_mod_cast hn7
  have hrn : r ≤ n := by dsimp [r]; omega
  have hRpos : 0 < (r:ℝ) := by linarith
  have haux : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      (3*(r:ℝ)-2)*(∑ i ∈ range j, (n.choose i:ℝ)^2) < (r:ℝ)*(n.choose j:ℝ)^2 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj hjr
      by_cases hj1 : j=1
      · subst j
        simp only [sum_range_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_pow, mul_one]
        nlinarith [mul_pos hRpos (show 0 < (n:ℝ)^2-3 by nlinarith)]
      by_cases hj2 : j=2
      · subst j
        rw [square_choose_succ_ratio n 1 (by omega)]
        norm_num [sum_range_succ, Nat.choose_one_right, Nat.choose_zero_right]
        have h3 : (3:ℝ) < (((n:ℝ)-1)/2)^2*(n:ℝ)^2/(1+(n:ℝ)^2) := by
          have he : (((n:ℝ)-1)/2)^2*(n:ℝ)^2/(1+(n:ℝ)^2) =
              ((n:ℝ)^2-2*(n:ℝ))/4+(n:ℝ)/(2*((n:ℝ)^2+1)) := by
            field_simp [show (0:ℝ)<1+(n:ℝ)^2 by positivity,
              show (0:ℝ)<(n:ℝ)^2+1 by positivity]
            ring
          rw [he]
          have hn0 : 0 ≤ (n:ℝ)/(2*((n:ℝ)^2+1)) := by positivity
          nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-7 by linarith)
            (show 0 ≤ (n:ℝ)+5 by positivity)]
        have hh := (lt_div_iff₀ (by positivity : 0 < 1+(n:ℝ)^2)).mp h3
        have hmul := mul_lt_mul_of_pos_left hh hRpos
        nlinarith [sq_nonneg (n:ℝ)]
      let k := j-1
      have hk : 2 ≤ k := by dsimp [k]; omega
      have hk1 : j = k+1 := by dsimp [k]; omega
      have hkr : k < r := by omega
      have hkn := hkr.trans_le hrn
      have hprev := ih (k-1) (by omega) (by omega) (by omega)
      have hstep : (3*(r:ℝ)-2)*(∑ i ∈ range (k+1), (n.choose i:ℝ)^2) <
          (4*(r:ℝ)-2)*(n.choose (k-1):ℝ)^2+(3*(r:ℝ)-2)*(n.choose k:ℝ)^2 := by
        rw [sum_range_succ]
        rw [show (∑ i ∈ range k, (n.choose i:ℝ)^2) =
          (∑ i ∈ range (k-1), (n.choose i:ℝ)^2)+(n.choose (k-1):ℝ)^2 by
            conv_lhs => rw [show k=k-1+1 by omega, sum_range_succ]]
        linarith only [hprev]
      have hkr' : (k:ℝ)+1 ≤ r := by exact_mod_cast (show k+1 ≤ r by omega)
      have hK : (k:ℝ) ≤ (r:ℝ)-1 := by linarith
      have hN : (r:ℝ)-1 < n := by linarith [(show (r:ℝ) ≤ n by exact_mod_cast hrn)]
      have hB := (sourceRiseBound_mono hrR (Nat.cast_nonneg' k) hK hN).trans
        (sourceRiseBound_end n r rfl hn7)
      have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hnk : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hkn)
      have hh := square_choose_succ_ratio n k hkn
      have hh' := square_choose_succ_ratio n (k-1) (by omega)
      have hx : (n.choose k:ℝ)^2 = (((k:ℝ)+1)/((n:ℝ)-k))^2*(n.choose (k+1):ℝ)^2 := by
        rw [hh]
        field_simp [hnk.ne', show (0:ℝ)<(k:ℝ)+1 by positivity]
      have hy : (n.choose (k-1):ℝ)^2 =
          (((k:ℝ)+1)^2*(k:ℝ)^2)/(((n:ℝ)-k)^2*((n:ℝ)-k+1)^2)*(n.choose (k+1):ℝ)^2 := by
        rw [show k-1+1=k by omega, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one, sub_add_cancel] at hh'
        have hp : (0:ℝ)<(n:ℝ)-k+1 := by linarith
        have hh'' : (n.choose (k-1):ℝ)^2 =
          ((k:ℝ)/((n:ℝ)-k+1))^2*(n.choose k:ℝ)^2 := by
          rw [show (n:ℝ)-((k:ℝ)-1)=(n:ℝ)-k+1 by ring] at hh'
          rw [hh']
          field_simp [hkR.ne', hp.ne']
        rw [hh'', hx]
        field_simp [hnk.ne', hp.ne']
      rw [hk1]
      refine hstep.trans_le ?_
      rw [hx, hy, show
        (4*(r:ℝ)-2)*(_*(n.choose (k+1):ℝ)^2)+(3*(r:ℝ)-2)*(_*(n.choose (k+1):ℝ)^2) =
          sourceRiseBound n r k*(n.choose (k+1):ℝ)^2 by
            unfold sourceRiseBound
            simp only [div_pow]
            ring]
      exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  have h := haux j hj hjr
  have hcast : (↑(3*r-2):ℝ) = 3*(r:ℝ)-2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  exact_mod_cast (by rw [hcast]; exact h :
    (↑(3*r-2):ℝ) * (∑ i ∈ range j, (n.choose i:ℝ)^2) < (r:ℝ)*(n.choose j:ℝ)^2)

#print axioms square_source_rise_prefix

theorem square_unit_rises_at_source_peak (n : ℕ) (hn : 2 ≤ n) :
    let r := (n+2)/3
    ratio 2 1 n (r-1) < ratio 2 1 n r := by
  let r := (n+2)/3
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hs := square_source_rise_prefix n r hn hr le_rfl
  have hR : ((r-1:ℕ):ℝ) = (r:ℝ)-1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  have h₃ : (↑(3*r-2):ℝ) = 3*(r:ℝ)-2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 3*r), Nat.cast_mul]
    norm_num
  have hsR : (↑(3*r-2):ℝ)*(∑ i ∈ range r, (n.choose i:ℝ)^2) <
      (r:ℝ)*(n.choose r:ℝ)^2 := by exact_mod_cast hs
  rw [h₃] at hsR
  have hAdj := square_unit_adjacent_rises_iff n (r-1)
  rw [Nat.sub_add_cancel hr, hR] at hAdj
  change ratio 2 1 n (r-1) < ratio 2 1 n r
  apply hAdj.mpr
  have hrow : rowPrefix (summand 2 1 n) (r-1) =
      ∑ i ∈ range r, (n.choose i:ℝ)^2 := by
    unfold rowPrefix
    rw [Nat.sub_add_cancel hr]
    apply sum_congr rfl
    intro i _
    simp [square_summand 1 zero_le_one]
  rw [hrow, square_summand 1 zero_le_one, one_pow, one_pow, mul_one, sub_add_cancel]
  have he : 3*((r:ℝ)-1)+1 = 3*(r:ℝ)-2 := by ring
  rwa [he]

#print axioms square_unit_rises_at_source_peak
end PoweredBinomialRatios
