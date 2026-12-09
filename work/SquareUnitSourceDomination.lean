import SquareUnitSourceEdgeCoefficients

set_option autoImplicit false
open Polynomial
namespace PoweredBinomialRatios

private theorem pow_four_dominates (n : ℕ) (hn : 4 ≤ n) : (n:ℝ)^4 ≤ (4:ℝ)^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 3
    · norm_num [h]
    · have hn' : 4 ≤ n := by omega
      have hR : (4:ℝ) ≤ n := by exact_mod_cast hn'
      have hS : (n:ℝ)+1 ≤ 5/4*(n:ℝ) := by linarith
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) hS 4
      have hc : (5/4:ℝ)^4 ≤ 4 := by norm_num
      rw [Nat.cast_succ, show (4:ℝ)^(n+1) = 4*(4:ℝ)^n by rw [pow_succ, mul_comm]]
      calc
        ((n:ℝ)+1)^4 ≤ (5/4*(n:ℝ))^4 := hpow
        _ ≤ 4*(n:ℝ)^4 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ 4*(4:ℝ)^n := mul_le_mul_of_nonneg_left (ih hn') (by norm_num)

private theorem dominance_top (n : ℕ) (hn : 2 ≤ n) :
    |sourcePeakB n (2*(n:ℤ)-2)| + 2*(n:ℝ)*|sourcePeakB n (2*(n:ℤ)-1)| +
      (n:ℝ)^2*|sourcePeakB n (2*(n:ℤ))| ≤ sourcePeakA n (2*(n:ℤ)) := by
  rw [sourcePeakB_top2, sourcePeakB_top1, sourcePeakB_lead, sourcePeakA_top]
  by_cases h : n < 5
  · interval_cases n <;> norm_num
  · let t : ℝ := (n:ℝ)
    let u : ℝ := t-5
    have ht : 5 ≤ t := by dsimp [t]; exact_mod_cast (show 5 ≤ n by omega)
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hb1 : |3*t-t^2| = t^2-3*t := by
      rw [abs_of_nonpos]
      · ring
      · have he : t^2-3*t = u^2+7*u+10 := by dsimp [u]; ring
        have hs : 0 ≤ u^2+7*u+10 := by positivity
        linarith only [he,hs]
    have hb2 : 0 ≤ t/6*(3*t^3-20*t^2+36*t-13) := by
      have he : t/6*(3*t^3-20*t^2+36*t-13) =
          u^4/2+20*u^3/3+31*u^2+347*u/6+35 := by dsimp [u]; ring
      rw [he]
      positivity
    have hp := pow_four_dominates n (by omega)
    have hpow : (2:ℝ)^(2*n+1) = 2*(4:ℝ)^n := by rw [pow_succ, pow_mul]; norm_num; ring
    change |t/6*(3*t^3-20*t^2+36*t-13)|+2*t*|3*t-t^2|+
      t^2*|(1:ℝ)| ≤ t^2+t+((2:ℝ)^(2*n+1)-5)/3
    rw [hb1, abs_of_nonneg hb2, abs_one, mul_one, hpow]
    have hpoly : 0 ≤ t^2+t+(2*t^4-5)/3-
        (t/6*(3*t^3-20*t^2+36*t-13)+2*t*(t^2-3*t)+t^2) := by
      have he : t^2+t+(2*t^4-5)/3-
          (t/6*(3*t^3-20*t^2+36*t-13)+2*t*(t^2-3*t)+t^2) =
        u^4/6+14*u^3/3+45*u^2+373*u/2+285 := by dsimp [u]; ring
      rw [he]
      positivity
    change t^4 ≤ (4:ℝ)^n at hp
    linarith only [hpoly, hp]

private theorem dominance_top_next (n : ℕ) (hn : 2 ≤ n) :
    |sourcePeakB n (2*(n:ℤ)-1-2)| + 2*(n:ℝ)*|sourcePeakB n (2*(n:ℤ)-1-1)| +
      (n:ℝ)^2*|sourcePeakB n (2*(n:ℤ)-1)| ≤ sourcePeakA n (2*(n:ℤ)-1) := by
  rw [show 2*(n:ℤ)-1-2 = 2*(n:ℤ)-3 by omega, sourcePeakB_top3,
    show 2*(n:ℤ)-1-1 = 2*(n:ℤ)-2 by omega, sourcePeakB_top2, sourcePeakB_top1, sourcePeakA_top_next]
  by_cases h : n < 5
  · interval_cases n <;> norm_num
  · let t : ℝ := (n:ℝ)
    let u : ℝ := t-5
    have ht : 5 ≤ t := by dsimp [t]; exact_mod_cast (show 5 ≤ n by omega)
    have hu : 0 ≤ u := by dsimp [u]; linarith
    let B₁ := t^2-3*t
    let B₂ := t/6*(3*t^3-20*t^2+36*t-13)
    let B₃ := t*(t-1)*(t-2)*(t-3)*(t^2-5*t+2)/6
    let G := (3*t^2-3*t+29)/9
    let H := (9*t^4+12*t^3+24*t^2+39*t+58)/18
    have hb1 : 0 ≤ B₁ := by
      have he : B₁ = u^2+7*u+10 := by dsimp [B₁,u]; ring
      rw [he]; positivity
    have hb2 : 0 ≤ B₂ := by
      have he : B₂ = u^4/2+20*u^3/3+31*u^2+347*u/6+35 := by dsimp [B₂,u]; ring
      rw [he]; positivity
    have hb3 : 0 ≤ B₃ := by
      have he : B₃ = (u+5)*(u+4)*(u+3)*(u+2)*(u^2+5*u+2)/6 := by dsimp [B₃,u]; ring
      rw [he]; positivity
    have hg : 0 ≤ G := by
      have he : G = u^2/3+3*u+89/9 := by dsimp [G,u]; ring
      rw [he]; positivity
    have hlift : |-(t)* (t-1)*(t-2)*(t-3)*(t^2-5*t+2)/6| = B₃ := by
      rw [show -(t)*(t-1)*(t-2)*(t-3)*(t^2-5*t+2)/6 = -B₃ by dsimp [B₃]; ring,
        abs_neg, abs_of_nonneg hb3]
    have hright : |3*t-t^2| = B₁ := by
      rw [show 3*t-t^2 = -B₁ by dsimp [B₁]; ring, abs_neg, abs_of_nonneg hb1]
    have hpoly : 0 ≤ G*t^4-H-(B₃+2*t*B₂+t^2*B₁) := by
      have he : G*t^4-H-(B₃+2*t*B₂+t^2*B₁) =
        u^6/6+11*u^5/2+686*u^4/9+10235*u^3/18+
          7208*u^2/3+97727*u/18+15292/3 := by
        dsimp [G,H,B₃,B₂,B₁,u]
        ring
      rw [he]
      positivity
    have hp : t^4 ≤ (4:ℝ)^n := pow_four_dominates n (by omega)
    have hbigger := mul_le_mul_of_nonneg_left hp hg
    rw [hlift, show (n:ℝ)/6*(3*(n:ℝ)^3-20*(n:ℝ)^2+36*(n:ℝ)-13) = B₂ by rfl,
      abs_of_nonneg hb2, hright]
    change B₃+2*t*B₂+t^2*B₁ ≤ (3*t^2-3*t+29)*(4:ℝ)^n/9-H
    have he : (3*t^2-3*t+29)*(4:ℝ)^n/9 = G*(4:ℝ)^n := by dsimp [G]; ring
    rw [he]
    linarith only [hpoly,hbigger]

private theorem interior_dominance (n : ℕ) (hn : 2 ≤ n) (j : ℤ)
    (hj : j ≤ 2*(n:ℤ))
    (ih : ∀ k : ℤ, k ≤ 2*(n:ℤ) →
      |sourcePeakB n (k-2)| + 2*(n:ℝ)*|sourcePeakB n (k-1)| +
        (n:ℝ)^2*|sourcePeakB n k| ≤ sourcePeakA n k) :
    |sourcePeakB (n+1) (j-2)| + 2*((n+1:ℕ):ℝ)*|sourcePeakB (n+1) (j-1)| +
      ((n+1:ℕ):ℝ)^2 * |sourcePeakB (n+1) j| ≤ sourcePeakA (n+1) j := by
  let t := (n:ℝ)
  let u := t-2
  have ht : 2 ≤ t := by dsimp [t]; exact_mod_cast hn
  have hu : 0 ≤ u := by dsimp [u]; linarith
  let P (k : ℤ) := |sourcePeakB n (k-2)| + (2*t-2)*|sourcePeakB n (k-1)| +
    (t-1)^2*|sourcePeakB n k|
  let Q (k : ℤ) := |sourcePeakB n (k-2)| + 2*t*|sourcePeakB n (k-1)| +
    t^2*|sourcePeakB n k|
  have hB (k : ℤ) : |sourcePeakB (n+1) k| ≤ P k := by
    let x := sourcePeakB n (k-2)
    let y := -((2*t-2)*sourcePeakB n (k-1))
    let z := (t-1)^2*sourcePeakB n k
    rw [sourcePeakB_succ, sub_eq_add_neg]
    change |(x+y)+z| ≤ P k
    calc
      |(x+y)+z| ≤ |x+y| + |z| := abs_add_le _ _
      _ ≤ |x| + |y| + |z| := add_le_add (abs_add_le _ _) le_rfl
      _ = P k := by simp only [x, y, z, abs_neg, abs_mul,
            abs_of_nonneg (by linarith : 0 ≤ 2*t-2), abs_of_nonneg (sq_nonneg (t-1)), P]
  have hDown (k : ℤ) : -P k ≤ sourcePeakB (n+1) k :=
    (neg_le_neg (hB k)).trans (neg_abs_le _)
  rw [sourcePeakA_succ, Nat.cast_succ]
  have hm₂ : 4*Q (j-2) ≤ 4*sourcePeakA n (j-2) :=
    mul_le_mul_of_nonneg_left (ih _ (by omega)) (by norm_num)
  have hm₁ : 4*t*Q (j-1) ≤ 4*t*sourcePeakA n (j-1) :=
    mul_le_mul_of_nonneg_left (ih _ (by omega)) (by positivity)
  have hm₀ : t^2*Q j ≤ t^2*sourcePeakA n j :=
    mul_le_mul_of_nonneg_left (ih _ hj) (by positivity)
  have hq₁ : 2*(t+1)*|sourcePeakB (n+1) (j-1)| ≤ 2*(t+1)*P (j-1) :=
    mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have hq₀ : (t+1)^2*|sourcePeakB (n+1) j| ≤ (t+1)^2*P j :=
    mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have hrest : 0 ≤ 4*Q (j-2)+4*t*Q (j-1)+t^2*Q j-
      (P (j-2)+(2*(t+1)+3)*P (j-1)+((t+1)^2+1)*P j) := by
    have he : 4*Q (j-2)+4*t*Q (j-1)+t^2*Q j-
        (P (j-2)+(2*(t+1)+3)*P (j-1)+((t+1)^2+1)*P j) =
      3*|sourcePeakB n (j-4)| +
      (13+8*u)*|sourcePeakB n (j-3)| +
      (23+22*u+7*u^2)*|sourcePeakB n (j-2)| +
      (19+20*u+9*u^2+2*u^3)*|sourcePeakB n (j-1)| +
      (6+6*u+u^2)*|sourcePeakB n j| := by
      dsimp [Q,P,u]
      simp only [show j-2-2 = j-4 by omega, show j-2-1 = j-3 by omega,
        show j-1-2 = j-3 by omega, show j-1-1 = j-2 by omega]
      ring
    rw [he]
    positivity
  change |sourcePeakB (n+1) (j-2)|+2*(t+1)*|sourcePeakB (n+1) (j-1)|+
    (t+1)^2*|sourcePeakB (n+1) j| ≤
      4*sourcePeakA n (j-2)+4*t*sourcePeakA n (j-1)+t^2*sourcePeakA n j+
        (sourcePeakB (n+1) j+3*sourcePeakB (n+1) (j-1))
  nlinarith only [hrest, hm₂, hm₁, hm₀, hq₁, hq₀,hB (j-2), hDown (j-1), hDown j]

private theorem sourcePeakX_two : sourcePeakX 2 =
    X^5-C 15*X^4-C 36*X^3-C 28*X^2-C 9*X-1 := by
  simp only [sourcePeakX, sourcePeakY, Nat.cast_zero, Nat.cast_one, sub_self, C_0, C_1, add_zero]
  norm_num [Polynomial.C_ofNat]
  ring

private theorem sourcePeakY_two : sourcePeakY 2 = X^4+C 2*X^3+X^2 := by
  simp only [sourcePeakY, Nat.cast_zero, Nat.cast_one, sub_self, sub_zero, C_0, C_1,
    add_zero, mul_one, Polynomial.C_ofNat]
  ring

/-- Exact Lemma 2.7 (2.23), including the paper's support and the zero extension. -/
theorem sourcePeakA_dominates (n : ℕ) (hn : 2 ≤ n) (j : ℤ) (hj : j ≤ 2*(n:ℤ)) :
    |sourcePeakB n (j-2)| + 2*(n:ℝ)*|sourcePeakB n (j-1)| + (n:ℝ)^2*|sourcePeakB n j| ≤
      sourcePeakA n j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases h : n=1
    · subst n
      have hn' : j ≤ 4 := by omega
      by_cases hz : j < 0
      · have h1 : j-1 < 0 := by omega
        have h2 : j-2 < 0 := by omega
        simp [sourcePeakA,sourcePeakB,squareSourceCoeff,hz,h1,h2]
      · interval_cases j <;>
          norm_num [sourcePeakA,sourcePeakB,squareSourceCoeff,sourcePeakX_two,sourcePeakY_two,
            coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_X,coeff_one,
            show (2:ℤ).toNat=2 by decide,show (3:ℤ).toNat=3 by decide,show (4:ℤ).toNat=4 by decide]
    · have hn' : 2 ≤ n := by omega
      by_cases hr : j ≤ 2*(n:ℤ)
      · exact interior_dominance n hn' j hr (ih hn')
      · by_cases htop : j = 2*((n+1:ℕ):ℤ)
        · rw [htop]; exact dominance_top _ hn
        · rw [show j = 2*((n+1:ℕ):ℤ)-1 by omega]; exact dominance_top_next _ hn

theorem sourcePeakA_nonneg (n : ℕ) (hn : 2 ≤ n) (j : ℤ) (hj : j ≤ 2*(n:ℤ)) :
    0 ≤ sourcePeakA n j :=
  (by positivity : 0 ≤ |sourcePeakB n (j-2)|+2*(n:ℝ)*|sourcePeakB n (j-1)|+
    (n:ℝ)^2*|sourcePeakB n j|).trans (sourcePeakA_dominates n hn j hj)

#print axioms sourcePeakA_dominates
#print axioms sourcePeakA_nonneg
end PoweredBinomialRatios

