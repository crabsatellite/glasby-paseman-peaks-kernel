import BinomialEntropy
import FullSumKappa

open Finset
namespace PoweredBinomialRatios

noncomputable def logTaylor (n : ℕ) (x : ℝ) : ℝ :=
  -(∑ i ∈ range n, (-x)^(i+1)/((i:ℝ)+1))

lemma logTaylor_bound {x : ℝ} (hx : |x| ≤ 1/2) (n : ℕ) :
    |Real.log (1+x)-logTaylor n x| ≤ 2*|x|^(n+1) := by
  have hm : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hm n
  simp only [sub_neg_eq_add, abs_neg] at h
  unfold logTaylor
  rw [sub_neg_eq_add, add_comm]
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1-|x|)).mpr ?_)
  have h' := mul_nonneg (pow_nonneg (abs_nonneg x) (n+1)) (show 0 ≤ 1-2*|x| by linarith)
  linarith only [h']

lemma logTaylor_five (x : ℝ) :
    logTaylor 5 x = x-x^2/2+x^3/3-x^4/4+x^5/5 := by
  norm_num [logTaylor,Finset.sum_range_succ]
  ring

lemma logTaylor_three (x : ℝ) :
    logTaylor 3 x = x-x^2/2+x^3/3 := by
  norm_num [logTaylor,Finset.sum_range_succ]
  ring

noncomputable def klPoly5 (p s : ℝ) : ℝ :=
  (p⁻¹+(1-p)⁻¹)*s^2/2 +
    ((1-p)⁻¹^2-p⁻¹^2)*s^3/6 +
    (p⁻¹^3+(1-p)⁻¹^3)*s^4/12 +
    ((1-p)⁻¹^4-p⁻¹^4)*s^5/20

lemma kl_poly5_exact (p s : ℝ) (hp : p ≠ 0) (hq : 1-p ≠ 0) :
    (p+s)*logTaylor 5 (s/p)+(1-p-s)*logTaylor 5 (-s/(1-p)) =
      klPoly5 p s + (p⁻¹^5+(1-p)⁻¹^5)*s^6/5 := by
  rw [logTaylor_five,logTaylor_five]
  unfold klPoly5
  field_simp [hp,hq]
  ring

end PoweredBinomialRatios

namespace PoweredBinomialRatios

lemma bounded_shift_ratios {p s : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h₁ : |s| ≤ p/2) (h₂ : |s| ≤ (1-p)/2) :
    |s/p| ≤ 1/2 ∧ |-s/(1-p)| ≤ 1/2 ∧ 0 < p+s ∧ p+s < 1 := by
  rw [abs_div, abs_div, abs_neg,abs_of_pos hp,abs_of_pos (sub_pos.mpr hp1)]
  obtain ⟨hl,hu⟩ := abs_le.mp h₁
  obtain ⟨hl',hu'⟩ := abs_le.mp h₂
  exact ⟨(div_le_iff₀ hp).mpr (by linarith), (div_le_iff₀ (sub_pos.mpr hp1)).mpr
    (by linarith), by linarith, by linarith⟩

theorem kl_taylor5 {p s : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h₁ : |s| ≤ p/2) (h₂ : |s| ≤ (1-p)/2) :
    |binomialKL p (p+s)-klPoly5 p s| ≤
      (2*(p⁻¹^6+(1-p)⁻¹^6)+(p⁻¹^5+(1-p)⁻¹^5)/5)*|s|^6 := by
  obtain ⟨ha,hb,ht,ht1⟩ := bounded_shift_ratios hp hp1 h₁ h₂
  have hq := sub_pos.mpr hp1
  have he₁ : (p+s)/p = 1+s/p := by field_simp
  have he₂ : (1-(p+s))/(1-p) = 1+ -s/(1-p) := by field_simp; ring
  have hlog₁ := logTaylor_bound ha 5
  have hlog₂ := logTaylor_bound hb 5
  have hpre :
      binomialKL p (p+s)-klPoly5 p s =
      (p+s)*(Real.log (1+s/p)-logTaylor 5 (s/p))+
      (1-(p+s))*(Real.log (1+ -s/(1-p))-logTaylor 5 (-s/(1-p)))+
      (p⁻¹^5+(1-p)⁻¹^5)*s^6/5 := by
    unfold binomialKL
    rw [he₁,he₂]
    have h := kl_poly5_exact p s hp.ne' hq.ne'
    linarith only [show (p+s)*logTaylor 5 (s/p)+
        (1-(p+s))*logTaylor 5 (-s/(1-p)) =
        klPoly5 p s + (p⁻¹^5+(1-p)⁻¹^5)*s^6/5 by
      simpa only [← sub_sub] using h]
  rw [hpre]
  set X := (p+s)*(Real.log (1+s/p)-logTaylor 5 (s/p))
  set Y := (1-(p+s))*(Real.log (1+ -s/(1-p))-logTaylor 5 (-s/(1-p)))
  set Z := (p⁻¹^5+(1-p)⁻¹^5)*s^6/5
  have hX : |X| ≤ 2*|s/p|^6 := by
    dsimp [X]
    rw [abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_right ht1.le (abs_nonneg _)).trans (by simpa using hlog₁)
  have hY : |Y| ≤ 2*|-s/(1-p)|^6 := by
    dsimp [Y]
    rw [abs_mul,abs_of_pos (sub_pos.mpr ht1)]
    exact (mul_le_mul_of_nonneg_right (show 1-(p+s) ≤ 1 by linarith) (abs_nonneg _)).trans
      (by simpa using hlog₂)
  have hZ : |Z| = (p⁻¹^5+(1-p)⁻¹^5)*|s|^6/5 := by
    have hq' : 0 < 1-p := hq
    dsimp [Z]
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ p⁻¹^5+(1-p)⁻¹^5),
      abs_pow,abs_of_pos (by norm_num : (0:ℝ)<5)]
  calc
    _ ≤ |X|+|Y|+|Z| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by
      rw [hZ]
      refine (add_le_add_left (add_le_add hX hY) _).trans_eq ?_
      rw [abs_div,abs_div, abs_neg,abs_of_pos hp,abs_of_pos hq]
      simp only [div_eq_mul_inv,mul_pow]
      ring

#print axioms kl_taylor5
end PoweredBinomialRatios

namespace PoweredBinomialRatios

noncomputable def prefactor3 (p s : ℝ) : ℝ :=
  (p⁻¹-(1-p)⁻¹)*s -
    (p⁻¹^2+(1-p)⁻¹^2)*s^2/2 +
    (p⁻¹^3-(1-p)⁻¹^3)*s^3/3

theorem log_prefactor_taylor3 {p s : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h₁ : |s| ≤ p/2) (h₂ : |s| ≤ (1-p)/2) :
    |Real.log (p+s)+Real.log (1-(p+s))-Real.log p-Real.log (1-p)-
      prefactor3 p s| ≤ 2*(p⁻¹^4+(1-p)⁻¹^4)*|s|^4 := by
  have hq := sub_pos.mpr hp1
  obtain ⟨ha,hb,ht,ht1⟩ := bounded_shift_ratios hp hp1 h₁ h₂
  have hlog₁ := logTaylor_bound ha 3
  have hlog₂ := logTaylor_bound hb 3
  have he₁ : p*(1+s/p)=p+s := by field_simp
  have he₂ : (1-p)*(1+ -s/(1-p))=1-(p+s) := by field_simp; ring
  have hpa : 0 < 1+s/p := by linarith [(abs_le.mp ha).1]
  have hpb : 0 < 1+ -s/(1-p) := by linarith [(abs_le.mp hb).1]
  have he : Real.log (p+s)+Real.log (1-(p+s))-Real.log p-Real.log (1-p)-
      prefactor3 p s =
      (Real.log (1+s/p)-logTaylor 3 (s/p))+
      (Real.log (1+ -s/(1-p))-logTaylor 3 (-s/(1-p))) := by
    have ha' := Real.log_mul hp.ne' hpa.ne'
    have hb' := Real.log_mul hq.ne' hpb.ne'
    rw [he₁] at ha'
    rw [he₂] at hb'
    rw [ha',hb',logTaylor_three,logTaylor_three]
    unfold prefactor3
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hlog₁ hlog₂).trans_eq ?_)
  rw [abs_div,abs_div,abs_neg,abs_of_pos hp,abs_of_pos hq]
  simp only [div_eq_mul_inv,mul_pow]
  ring

#print axioms log_prefactor_taylor3
end PoweredBinomialRatios

namespace PoweredBinomialRatios

noncomputable def factorialPrefactor (t : ℝ) : ℝ := 1-1/(t*(1-t))
noncomputable def factorialPrefactor1 (p s : ℝ) : ℝ :=
  factorialPrefactor p+(p⁻¹^2-(1-p)⁻¹^2)*s

theorem factorial_prefactor_taylor1 {p s : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h₁ : |s| ≤ p/2) (h₂ : |s| ≤ (1-p)/2) :
    |factorialPrefactor (p+s)-factorialPrefactor1 p s| ≤
      2*(p⁻¹^3+(1-p)⁻¹^3)*s^2 := by
  have hq := sub_pos.mpr hp1
  obtain ⟨_,_,ht,ht1⟩ := bounded_shift_ratios hp hp1 h₁ h₂
  have hz := sub_pos.mpr ht1
  have he : factorialPrefactor (p+s)-factorialPrefactor1 p s =
      -(s^2/(p^2*(p+s))+s^2/((1-p)^2*(1-(p+s)))) := by
    unfold factorialPrefactor1 factorialPrefactor
    field_simp [hp.ne',hq.ne',ht.ne',hz.ne']
    ring
  rw [he,abs_neg, abs_of_nonneg (by positivity)]
  have hpt : p/2 ≤ p+s := by linarith [(abs_le.mp h₁).1]
  have hqt : (1-p)/2 ≤ 1-(p+s) := by linarith [(abs_le.mp h₂).2]
  have hA : s^2/(p^2*(p+s)) ≤ s^2/(p^2*(p/2)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hpt (sq_nonneg _))
  have hB : s^2/((1-p)^2*(1-(p+s))) ≤ s^2/((1-p)^2*((1-p)/2)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hqt (sq_nonneg _))
  exact (add_le_add hA hB).trans_eq (by field_simp [hp.ne',hq.ne'])

#print axioms factorial_prefactor_taylor1
end PoweredBinomialRatios
