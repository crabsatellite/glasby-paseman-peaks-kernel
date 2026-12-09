import MassExpansion

open Finset
namespace PoweredBinomialRatios

noncomputable def expPoly3 (x : ℝ) : ℝ := 1+x+x^2/2+x^3/6

theorem exp_poly3_bound (x : ℝ) :
    |Real.exp x-expPoly3 x| ≤ |x|^4*Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) 4
  have he : Complex.exp (x:ℂ)-∑ m ∈ range 4, (x:ℂ)^m/(m.factorial:ℂ) =
      ((Real.exp x-expPoly3 x : ℝ):ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_exp]
    unfold expPoly3
    push_cast
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [he,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact h

noncomputable def powerLocalBracket (A B C e : ℝ) : ℝ :=
  1+A*e+(B+A^2/2)*e^2+(C+A*B+A^3/6)*e^3

theorem exp_poly3_algebra (A B C e : ℝ) :
    expPoly3 (A*e+B*e^2+C*e^3)-powerLocalBracket A B C e =
      e^4 * (A^2*B/2+A*C+B^2/2 +
      e*(A^2*C/2+A*B^2/2+B*C) +
      e^2*(A*B*C+B^3/6+C^2/2) +
      e^3*(A*C^2/2+B^2*C/2) +
      e^4*(B*C^2/2) + e^5*(C^3/6)) := by
  unfold expPoly3 powerLocalBracket
  ring

theorem exp_poly3_odd (p ell y : ℝ) :
    let A := fun x => ell*binomialP (1-2*p) (p*(1-p)) x
    let B := fun x => ell*binomialQ (p*(1-p)) x
    let C := fun x => ell*binomialU p x
    C (-y)+A (-y)*B (-y)+A (-y)^3/6 =
      -(C y + A y*B y+A y^3/6) := by
  dsimp [binomialP,binomialQ,binomialU]
  ring

#print axioms exp_poly3_bound
#print axioms exp_poly3_algebra
#print axioms exp_poly3_odd
end PoweredBinomialRatios

namespace PoweredBinomialRatios

theorem exp_algebra_graded {a b c t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : |a| ≤ t) (hb : |b| ≤ t^2) (hc : |c| ≤ t^3) :
    |expPoly3 (a+b+c) - powerLocalBracket a b c 1| ≤ 8*t^4 := by
  have h := exp_poly3_algebra a b c 1
  norm_num at h
  rw [h]
  have hmul {x y : ℝ} {m n : ℕ} (hx : |x| ≤ t^m) (hy : |y| ≤ t^n) :
      |x*y| ≤ t^(m+n) := by
    rw [abs_mul,pow_add]
    exact mul_le_mul hx hy (abs_nonneg _) (pow_nonneg ht _)
  have hdown {n : ℕ} (hn : 4 ≤ n) : t^n ≤ t^4 := pow_le_pow_of_le_one ht ht1 hn
  have ha₂ : |a^2| ≤ t^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hb₂ : |b^2| ≤ t^4 := by
    rw [abs_pow,show t^4=(t^2)^2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hc₂ : |c^2| ≤ t^6 := by
    rw [abs_pow,show t^6=(t^3)^2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hb₃ : |b^3| ≤ t^6 := by
    rw [abs_pow,show t^6=(t^2)^3 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 3
  have hc₃ : |c^3| ≤ t^9 := by
    rw [abs_pow,show t^9=(t^3)^3 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 3
  have ha' : |a| ≤ t^1 := by simpa only [pow_one] using ha
  have h₁ := hmul ha₂ hb
  have h₂ := hmul ha' hc
  have h₃ := hmul ha₂ hc
  have h₄ := hmul ha' hb₂
  have h₅ := hmul hb hc
  have h₆ := hmul (hmul ha' hb) hc
  have h₇ := hmul ha' hc₂
  have h₈ := hmul hb₂ hc
  have h₉ := hmul hb hc₂
  have hadd {x y u v : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ v) :
      |x+y| ≤ u+v := (abs_add_le _ _).trans (add_le_add hx hy)
  -- Keep the combinatorial coefficients when applying the triangle inequality.
  have half {x u : ℝ} (hx : |x| ≤ u) : |x/2| ≤ u/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  have sixth {x u : ℝ} (hx : |x| ≤ u) : |x/6| ≤ u/6 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  have q := hadd (hadd (hadd (hadd (hadd (hadd (hadd (half h₁) h₂) (half hb₂))
    (hadd (hadd (half h₃) (half h₄)) h₅)) (hadd (hadd h₆ (sixth hb₃)) (half hc₂)))
      (hadd (half h₇) (half h₈))) (half h₉)) (sixth hc₃)
  norm_num at q
  refine q.trans ?_
  linarith [hdown (n := 5) (by decide),hdown (n := 6) (by decide),
    hdown (n := 7) (by decide),hdown (n := 8) (by decide),hdown (n := 9) (by decide),
    pow_nonneg ht 4]

#print axioms exp_algebra_graded
end PoweredBinomialRatios

namespace PoweredBinomialRatios

theorem exp_graded_error {a b c d t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : |a| ≤ t) (hb : |b| ≤ t^2) (hc : |c| ≤ t^3) (hd : |d| ≤ t^4) :
    |Real.exp (a+b+c+d) - powerLocalBracket a b c 1| ≤
      (81*Real.exp 3+Real.exp 4+8)*t^4 := by
  let x := a+b+c
  have ht₂ : t^2 ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have ht₃ : t^3 ≤ t := by
    have h := pow_le_pow_of_le_one ht ht1 (show 1 ≤ (3:ℕ) by decide)
    simpa only [pow_one] using h
  have ht₄ : t^4 ≤ 1 := by
    have h := pow_le_pow_left₀ ht ht1 4
    simpa only [one_pow] using h
  have hx : |x| ≤ 3*t := by
    dsimp [x]
    have h := (abs_add_le (a+b) c).trans (add_le_add_left (abs_add_le a b) _)
    linarith
  have hx3 : x ≤ 3 := (le_abs_self _).trans (hx.trans (by linarith))
  have hd1 : |d| ≤ 1 := hd.trans ht₄
  have he : |Real.exp (x+d)-Real.exp x| ≤ Real.exp 4*t^4 := by
    rw [Real.exp_add, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos x)]
    have he₀ := Real.abs_exp_sub_one_le hd1
    calc
      _ ≤ Real.exp x * (2*|d|) := mul_le_mul_of_nonneg_left he₀ (Real.exp_pos _).le
      _ ≤ Real.exp 3 * (2*t^4) := mul_le_mul (Real.exp_le_exp.mpr hx3)
        (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [show (4:ℝ)=3+1 by norm_num, Real.exp_add]
        have htwo : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        nlinarith [mul_le_mul_of_nonneg_left htwo
          (show 0 ≤ Real.exp 3*t^4 by positivity)]
  have hp : |Real.exp x-expPoly3 x| ≤ 81*Real.exp 3*t^4 := by
    have h := exp_poly3_bound x
    have hx' : |x| ≤ 3 := hx.trans (by linarith)
    refine h.trans ((mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx 4)
      (Real.exp_le_exp.mpr hx') (by positivity) (by positivity)).trans_eq ?_)
    ring
  have hA := exp_algebra_graded ht ht1 ha hb hc
  change |Real.exp (x+d) - powerLocalBracket a b c 1| ≤ _
  calc
    _ ≤ |Real.exp (x+d)-Real.exp x| + |Real.exp x-expPoly3 x| +
        |expPoly3 x-powerLocalBracket a b c 1| := by
      rw [show Real.exp (x+d) - powerLocalBracket a b c 1 =
        ((Real.exp (x+d)-Real.exp x)+(Real.exp x-expPoly3 x)) +
          (expPoly3 x-powerLocalBracket a b c 1) by ring]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := (add_le_add (add_le_add he hp) hA).trans_eq (by ring)

#print axioms exp_graded_error
end PoweredBinomialRatios
