import RatioInputs

namespace PoweredBinomialRatios

theorem first_order_ratio_three {x y z u v w M : ℝ}
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ 1/2) (hzM : |z| ≤ M)
    (hu : |x-u| ≤ M^2) (hv : |y-v| ≤ M^2) (hw : |z-w| ≤ M^2)
    (hM : M ≤ 1) :
    |(1+x)*(1+y)/(1+z)-(1+u+v-w)| ≤ 26*M^2 := by
  have hm : 0 ≤ M := (abs_nonneg x).trans hx
  have hZ : 0 < 1+z := by linarith [(abs_le.mp hz).1]
  have hZ' : 1/2 ≤ 1+z := by linarith [(abs_le.mp hz).1]
  have hab (s t : ℝ) (hs : |s|≤M) (ht : |t|≤M) : |s*t|≤M^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hs ht (abs_nonneg _) hm
  have hlin : |u+v-w| ≤ 6*M := by
    have hQ (a b : ℝ) (ha : |a|≤M) (hb : |a-b|≤M^2) : |b| ≤ 2*M := by
      have ht := (abs_sub a (a-b)).trans (add_le_add ha hb)
      rw [show a-(a-b)=b by ring] at ht
      nlinarith [mul_nonneg hm (sub_nonneg.mpr hM)]
    have ht := (abs_sub (u+v) w).trans (add_le_add ((abs_add_le u v).trans
      (add_le_add (hQ x u hx hu) (hQ y v hy hv))) (hQ z w hzM hw))
    exact ht.trans_eq (by ring)
  have hnum : |(x-u)+(y-v)-(z-w)+x*y-z*(u+v-w)| ≤ 10*M^2 := by
    have ht : |z*(u+v-w)|≤6*M^2 := by
      rw [abs_mul]
      exact (mul_le_mul hzM hlin (abs_nonneg _) hm).trans_eq (by ring)
    have he : |(x-u)+(y-v)-(z-w)+x*y|≤4*M^2 := by
      have h := (abs_add_le ((x-u)+(y-v)-(z-w)) (x*y)).trans
        (add_le_add ((abs_sub ((x-u)+(y-v)) (z-w)).trans
          (add_le_add ((abs_add_le (x-u) (y-v)).trans (add_le_add hu hv)) hw))
          (hab x y hx hy))
      exact h.trans_eq (by ring)
    exact ((abs_sub _ _).trans (add_le_add he ht)).trans_eq (by ring)
  rw [show (1+x)*(1+y)/(1+z)-(1+u+v-w) =
      ((x-u)+(y-v)-(z-w)+x*y-z*(u+v-w))/(1+z) by field_simp [hZ.ne']; ring,
    abs_div,abs_of_pos hZ]
  apply (div_le_iff₀ hZ).mpr
  refine hnum.trans ?_
  nlinarith [mul_nonneg (sq_nonneg M) (show 0≤1+z-1/2 by linarith)]

#print axioms first_order_ratio_three
end PoweredBinomialRatios

namespace PoweredBinomialRatios

theorem ratio_of_uniform_remainders {x y z a b c e₁ e₂ e₃ L C N : ℝ}
    (hN : 0 < N) (hN1 : 1 ≤ N) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (ha : |a| ≤ L) (hb : |b| ≤ L) (hc : |c| ≤ L)
    (he₁ : |e₁| ≤ C/N^2) (he₂ : |e₂| ≤ C/N^2) (he₃ : |e₃| ≤ C/N^2)
    (hx : x=a/N+e₁) (hy : y=b/N+e₂) (hz : z=c/N+e₃)
    (hbig : 2*(1+L+C) ≤ N) :
    |(1+x)*(1+y)/(1+z)-(1+(a+b-c)/N)| ≤ 26*(1+L+C)^2/N^2 := by
  let M := (1+L+C)/N
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hM : M ≤ 1/2 := (div_le_iff₀ hN).mpr (by linarith)
  have hsmall (d E q : ℝ) (hd : |d| ≤ L) (hE : |E| ≤ C/N^2) (hq : q=d/N+E) :
      |q| ≤ M := by
    rw [hq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hN]
    have hh : C/N^2 ≤ C/N := div_le_div_of_nonneg_left hC hN (by nlinarith)
    refine (add_le_add (div_le_div_of_nonneg_right hd hN.le) (hE.trans hh)).trans ?_
    dsimp [M]
    apply (le_div_iff₀ hN).mpr
    field_simp
    linarith
  have hsq : C/N^2 ≤ M^2 := by
    dsimp [M]
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (L+C)]) (sq_nonneg N)
  have hel (d E q : ℝ) (hE : |E| ≤ C/N^2) (hq : q=d/N+E) : |q-d/N| ≤ M^2 := by
    rw [hq,add_sub_cancel_left]
    exact hE.trans hsq
  have H := first_order_ratio_three (hsmall a e₁ x ha he₁ hx) (hsmall b e₂ y hb he₂ hy)
    ((hsmall c e₃ z hc he₃ hz).trans hM) (hsmall c e₃ z hc he₃ hz)
    (hel a e₁ x he₁ hx) (hel b e₂ y he₂ hy) (hel c e₃ z he₃ hz) (by linarith)
  rw [show 1+a/N+b/N-c/N=1+(a+b-c)/N by ring] at H
  exact H.trans_eq (by dsimp [M]; ring)

#print axioms ratio_of_uniform_remainders
end PoweredBinomialRatios
