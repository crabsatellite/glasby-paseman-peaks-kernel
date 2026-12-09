import StirlingCorrection
import PoweredBinomialRatios

namespace PoweredBinomialRatios

noncomputable def binomialMass (p : ℝ) (N i : ℕ) : ℝ :=
  (N.choose i : ℝ)*p^i*(1-p)^(N-i)

noncomputable def logFactorialError (N : ℕ) : ℝ := -stirlingGap (N-1)

lemma log_factorial_exact {N : ℕ} (hN : 0 < N) :
    Real.log (N.factorial : ℝ) =
      (N:ℝ)*Real.log N-(N:ℝ) + (Real.log N+Real.log (2*Real.pi))/2 +
       1/(12*(N:ℝ))+logFactorialError N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hp := Real.pi_pos
  have h := Stirling.log_stirlingSeq_formula N
  rw [Real.log_div hN'.ne' (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hN'.ne'] at h
  unfold logFactorialError stirlingGap
  rw [Nat.sub_add_cancel hN, Real.log_sqrt hp.le,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne']
  linarith

lemma log_factorial_error_bound {N : ℕ} (hN : 0 < N) :
    |logFactorialError N| ≤ 1/(12*(N:ℝ)^3) := by
  have h := stirlingGap_cubic (N-1)
  unfold logFactorialError
  rw [abs_neg, abs_of_nonneg h.1]
  simpa only [Nat.sub_add_cancel hN] using h.2

lemma log_mass_factorial {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {N i : ℕ} (hi : i ≤ N) :
    Real.log (binomialMass p N i) =
      Real.log (N.factorial:ℝ)-Real.log (i.factorial:ℝ)-Real.log ((N-i).factorial:ℝ) +
      (i:ℝ)*Real.log p + ((N-i:ℕ):ℝ)*Real.log (1-p) := by
  have hc : 0 < (N.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  have h₁ : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i
  have h₂ : 0 < ((N-i).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (N-i)
  have h := congrArg (fun m : ℕ => Real.log (m:ℝ)) (Nat.choose_mul_factorial_mul_factorial hi)
  push_cast at h
  rw [Real.log_mul (mul_pos hc h₁).ne' h₂.ne', Real.log_mul hc.ne' h₁.ne'] at h
  unfold binomialMass
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (sub_pos.mpr hp₁).ne'),
    Real.log_mul hc.ne' (pow_ne_zero _ hp.ne'), Real.log_pow, Real.log_pow]
  linarith

noncomputable def binomialKL (p t : ℝ) : ℝ :=
  t*Real.log (t/p)+(1-t)*Real.log ((1-t)/(1-p))

noncomputable def massLogError (N i : ℕ) : ℝ :=
  logFactorialError N-logFactorialError i-logFactorialError (N-i)

theorem log_mass_exact {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {N i : ℕ}
    (hi : 0 < i) (hiN : i < N) :
    Real.log (binomialMass p N i) =
      -(N:ℝ)*binomialKL p ((i:ℝ)/N) -
      (Real.log (2*Real.pi)+Real.log N+Real.log ((i:ℝ)/N)+Real.log (1-(i:ℝ)/N))/2 +
      (1-1/(((i:ℝ)/N)*(1-(i:ℝ)/N)))/(12*(N:ℝ)) + massLogError N i := by
  have hN : 0 < N := hi.trans hiN
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hin : (i:ℝ) < N := by exact_mod_cast hiN
  have hd := sub_pos.mpr hin
  rw [log_mass_factorial hp hp₁ hiN.le, log_factorial_exact hN, log_factorial_exact hi,
    log_factorial_exact (Nat.sub_pos_of_lt hiN), Nat.cast_sub hiN.le]
  have ht : 1-(i:ℝ)/N = ((N:ℝ)-(i:ℝ))/N := by field_simp
  unfold binomialKL massLogError
  rw [ht, Real.log_div (div_pos hi' hN').ne' hp.ne',
    Real.log_div (div_pos hd hN').ne' (sub_pos.mpr hp₁).ne',
    Real.log_div hi'.ne' hN'.ne', Real.log_div hd.ne' hN'.ne']
  field_simp [hN'.ne', hi'.ne', hd.ne']
  ring

theorem massLogError_compact {c : ℝ} (hc : 0 < c) {N i : ℕ}
    (hi : 0 < i) (hiN : i < N)
    (hl : c*(N:ℝ) ≤ i) (hu : c*(N:ℝ) ≤ (N:ℝ)-(i:ℝ)) :
    |massLogError N i| ≤ (1+2/c^3)/(12*(N:ℝ)^3) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hi.trans hiN
  have hcn : 0 < c*(N:ℝ) := mul_pos hc hn
  have hm₁ : 1/(12*(i:ℝ)^3) ≤ 1/(12*(c*(N:ℝ))^3) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hm₂ : 1/(12*((N-i:ℕ):ℝ)^3) ≤ 1/(12*(c*(N:ℝ))^3) := by
    rw [Nat.cast_sub hiN.le]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  unfold massLogError
  calc
    _ ≤ |logFactorialError N|+|logFactorialError i|+|logFactorialError (N-i)| :=
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ 1/(12*(N:ℝ)^3)+1/(12*(c*(N:ℝ))^3)+1/(12*(c*(N:ℝ))^3) :=
      add_le_add (add_le_add (log_factorial_error_bound (hi.trans hiN))
        ((log_factorial_error_bound hi).trans hm₁))
        ((log_factorial_error_bound (Nat.sub_pos_of_lt hiN)).trans hm₂)
    _ = _ := by ring

#print axioms log_mass_exact
#print axioms massLogError_compact
end PoweredBinomialRatios
