import LocalTaylor

namespace PoweredBinomialRatios

noncomputable def logMassPoly (p N s : ℝ) : ℝ :=
  -N*klPoly5 p s -
  (Real.log (2*Real.pi)+Real.log N+Real.log p+Real.log (1-p)+prefactor3 p s)/2 +
  factorialPrefactor1 p s/(12*N)

noncomputable def klC (p : ℝ) : ℝ :=
  2*(p⁻¹^6+(1-p)⁻¹^6)+(p⁻¹^5+(1-p)⁻¹^5)/5

theorem mass_log_polynomial_bound {p c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hc : 0 < c) {N i : ℕ} (hi : 0 < i) (hiN : i < N)
    (hl : c*(N:ℝ) ≤ i) (hu : c*(N:ℝ) ≤ (N:ℝ)-(i:ℝ))
    {s : ℝ} (hs : (i:ℝ)/N = p+s) (h₁ : |s| ≤ p/2) (h₂ : |s| ≤ (1-p)/2) :
    |Real.log (binomialMass p N i)-logMassPoly p N s| ≤
      klC p*(N:ℝ)*|s|^6+(p⁻¹^4+(1-p)⁻¹^4)*|s|^4+
      (p⁻¹^3+(1-p)⁻¹^3)*s^2/(6*(N:ℝ))+
      (1+2/c^3)/(12*(N:ℝ)^3) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hi.trans hiN
  rw [log_mass_exact hp hp1 hi hiN,hs]
  let A := binomialKL p (p+s)-klPoly5 p s
  let B := Real.log (p+s)+Real.log (1-(p+s))-Real.log p-Real.log (1-p)-prefactor3 p s
  let D := factorialPrefactor (p+s)-factorialPrefactor1 p s
  have he : -(N:ℝ)*binomialKL p (p+s) -
      (Real.log (2*Real.pi)+Real.log N+Real.log (p+s)+Real.log (1-(p+s)))/2 +
      (1-1/((p+s)*(1-(p+s))))/(12*(N:ℝ)) + massLogError N i - logMassPoly p N s =
      -(N:ℝ)*A-B/2+D/(12*(N:ℝ))+massLogError N i := by
    dsimp [logMassPoly,A,B,D,factorialPrefactor]
    ring
  rw [he]
  have hA : |-(N:ℝ)*A| ≤ klC p*(N:ℝ)*|s|^6 := by
    rw [abs_mul,abs_neg,abs_of_pos hn]
    have h := mul_le_mul_of_nonneg_left (kl_taylor5 hp hp1 h₁ h₂) hn.le
    exact h.trans_eq (by unfold klC; ring)
  have hB : |B/2| ≤ (p⁻¹^4+(1-p)⁻¹^4)*|s|^4 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_div_of_nonneg_right (log_prefactor_taylor3 hp hp1 h₁ h₂) (by norm_num)).trans_eq (by ring)
  have hD : |D/(12*(N:ℝ))| ≤ (p⁻¹^3+(1-p)⁻¹^3)*s^2/(6*(N:ℝ)) := by
    rw [abs_div,abs_of_pos (by positivity : 0<12*(N:ℝ))]
    exact (div_le_div_of_nonneg_right (factorial_prefactor_taylor1 hp hp1 h₁ h₂)
      (by positivity)).trans_eq (by ring)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hA hB)) hD))
    (massLogError_compact hc hi hiN hl hu))

#print axioms mass_log_polynomial_bound
end PoweredBinomialRatios

namespace PoweredBinomialRatios

noncomputable def binomialU (p y : ℝ) : ℝ :=
  -( (1-p)⁻¹^4-p⁻¹^4)*y^5/20 -
  (p⁻¹^3-(1-p)⁻¹^3)*y^3/6 +
  (p⁻¹^2-(1-p)⁻¹^2)*y/12

/-- The exact polynomial is the manuscript Gaussian expansion in the
standardized coordinate y, with a signed mesh e = 1 / sqrt N. -/
theorem mass_log_poly_standardized {p y e N : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hN : 0 < N) (he : N*e^2=1) :
    logMassPoly p N (y*e) =
      -Real.log (2*Real.pi*N*(p*(1-p)))/2-y^2/(2*(p*(1-p)))+
      binomialP (1-2*p) (p*(1-p)) y*e +
      binomialQ (p*(1-p)) y*e^2 + binomialU p y*e^3 := by
  have hq := sub_pos.mpr hp1
  have hR : 1/N=e^2 := (div_eq_iff hN.ne').mpr (by linarith [mul_comm N (e^2)])
  have h0 : 2*Real.pi ≠ 0 := by positivity
  rw [Real.log_mul (mul_ne_zero h0 hN.ne') (mul_ne_zero hp.ne' hq.ne'),
    Real.log_mul h0 hN.ne', Real.log_mul hp.ne' hq.ne']
  unfold logMassPoly klPoly5 prefactor3 factorialPrefactor1 factorialPrefactor binomialP binomialQ binomialU
  have hrewrite : ∀ x : ℝ, x/(12*N) = x*(e^2)/12 := by
    intro x
    rw [← hR]
    ring
  rw [hrewrite]
  have e₂ : N*(y*e)^2 = y^2 := by
    calc
      _ = (N*e^2)*y^2 := by ring
      _ = _ := by rw [he,one_mul]
  have e₃ : N*(y*e)^3 = y^3*e := by
    calc
      _ = (N*e^2)*(y^3*e) := by ring
      _ = _ := by rw [he,one_mul]
  have e₄ : N*(y*e)^4 = y^4*e^2 := by
    calc
      _ = (N*e^2)*(y^4*e^2) := by ring
      _ = _ := by rw [he,one_mul]
  have e₅ : N*(y*e)^5 = y^5*e^3 := by
    calc
      _ = (N*e^2)*(y^5*e^3) := by ring
      _ = _ := by rw [he,one_mul]
  have hl : -N * ((p⁻¹+(1-p)⁻¹)*(y*e)^2/2 +
      ((1-p)⁻¹^2-p⁻¹^2)*(y*e)^3/6 +
      (p⁻¹^3+(1-p)⁻¹^3)*(y*e)^4/12 +
      ((1-p)⁻¹^4-p⁻¹^4)*(y*e)^5/20) =
      -((p⁻¹+(1-p)⁻¹)*(N*(y*e)^2)/2 +
      ((1-p)⁻¹^2-p⁻¹^2)*(N*(y*e)^3)/6 +
      (p⁻¹^3+(1-p)⁻¹^3)*(N*(y*e)^4)/12 +
      ((1-p)⁻¹^4-p⁻¹^4)*(N*(y*e)^5)/20) := by ring
  rw [hl,e₂,e₃,e₄,e₅]
  field_simp [hp.ne',hq.ne']
  ring

theorem binomialU_odd (p y : ℝ) : binomialU p (-y) = -binomialU p y := by
  unfold binomialU
  ring

#print axioms mass_log_poly_standardized
#print axioms binomialU_odd
end PoweredBinomialRatios

namespace PoweredBinomialRatios

noncomputable def massLogC (p c : ℝ) : ℝ :=
  klC p+(p⁻¹^4+(1-p)⁻¹^4)+(p⁻¹^3+(1-p)⁻¹^3)/6+(1+2/c^3)/12

noncomputable def massLogGaussianPoly (p N y e : ℝ) : ℝ :=
  -Real.log (2*Real.pi*N*(p*(1-p)))/2-y^2/(2*(p*(1-p)))+
  binomialP (1-2*p) (p*(1-p)) y*e +
  binomialQ (p*(1-p)) y*e^2 + binomialU p y*e^3

theorem mass_log_gaussian_bound {p c e y : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hc : 0 < c) {N i : ℕ} (hi : 0 < i) (hiN : i < N)
    (hl : c*(N:ℝ) ≤ i) (hu : c*(N:ℝ) ≤ (N:ℝ)-(i:ℝ))
    (hs : (i:ℝ)/N = p+y*e) (h₁ : |y*e| ≤ p/2) (h₂ : |y*e| ≤ (1-p)/2)
    (he : (N:ℝ)*e^2=1) :
    |Real.log (binomialMass p N i)-massLogGaussianPoly p N y e| ≤
      massLogC p c * (1+|y|^6)/(N:ℝ)^2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hi.trans hiN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq := sub_pos.mpr hp1
  have hiN' : e^2 = 1/(N:ℝ) := (eq_div_iff hn.ne').mpr (by linarith [mul_comm (N:ℝ) (e^2)])
  have he₆ : (N:ℝ)*|e|^6 = 1/(N:ℝ)^2 := by
    rw [show |e|^6 = (|e|^2)^3 by ring, sq_abs, hiN']
    field_simp
  have he₄ : |e|^4 = 1/(N:ℝ)^2 := by
    rw [show |e|^4=(|e|^2)^2 by ring, sq_abs, hiN']
    ring
  have hsmall {k : ℕ} (hk : k ≤ 6) : |y|^k ≤ 1+|y|^6 := by
    by_cases h : |y| ≤ 1
    · have h' := pow_le_pow_left₀ (abs_nonneg y) h k
      rw [one_pow] at h'
      exact h'.trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) hk).trans
        (le_add_of_nonneg_left (by norm_num))
  have h₀ : 0 ≤ klC p := by unfold klC; positivity
  have h₄ : 0 ≤ p⁻¹^4+(1-p)⁻¹^4 := by positivity
  have h₂' : 0 ≤ (p⁻¹^3+(1-p)⁻¹^3)/6 := by positivity
  have h₃ : 0 ≤ (1+2/c^3)/12 := by positivity
  have hpoly := mass_log_polynomial_bound hp hp1 hc hi hiN hl hu hs h₁ h₂
  rw [mass_log_poly_standardized hp hp1 hn he] at hpoly
  change |Real.log (binomialMass p N i)-massLogGaussianPoly p N y e| ≤ _ at hpoly
  refine hpoly.trans ?_
  have hRe :
      klC p*(N:ℝ)*|y*e|^6+(p⁻¹^4+(1-p)⁻¹^4)*|y*e|^4+
        (p⁻¹^3+(1-p)⁻¹^3)*(y*e)^2/(6*(N:ℝ))+(1+2/c^3)/(12*(N:ℝ)^3)
      = (klC p*|y|^6+(p⁻¹^4+(1-p)⁻¹^4)*|y|^4+
        ((p⁻¹^3+(1-p)⁻¹^3)/6)*|y|^2+((1+2/c^3)/12)/(N:ℝ))/(N:ℝ)^2 := by
    rw [abs_mul,mul_pow,mul_pow,mul_pow,← sq_abs y,hiN',he₄]
    rw [show klC p*(N:ℝ)*(|y|^6*|e|^6) = klC p*|y|^6*((N:ℝ)*|e|^6) by ring,he₆]
    ring
  rw [hRe]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold massLogC
  have hs := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hsmall (k := 6) (by decide)) h₀)
    (mul_le_mul_of_nonneg_left (hsmall (k := 4) (by decide)) h₄))
    (mul_le_mul_of_nonneg_left (hsmall (k := 2) (by decide)) h₂'))
    ((div_le_self h₃ hn1).trans (le_mul_of_one_le_right h₃ (le_add_of_nonneg_right (pow_nonneg (abs_nonneg y) 6))))
  exact hs.trans_eq (by ring)
#print axioms mass_log_gaussian_bound
end PoweredBinomialRatios
