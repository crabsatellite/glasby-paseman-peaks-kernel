import LogMaster

namespace PoweredBinomialRatios

theorem adjacent_from_remainders {n ell f₀ f₁ fp fpp g₀ g₁ gp h₀ h₁ R₀ R₁ L J K C : ℝ}
    (hn : 0 < n) (hell : 0 < ell)
    (hf : |f₁-f₀-fp/n-fpp/(2*n^2)| ≤ L/n^3)
    (hg : |g₁-g₀-gp/n| ≤ J/n^2)
    (hh : |h₁-h₀| ≤ K/n)
    (hR₀ : |R₀| ≤ C/n^2) (hR₁ : |R₁| ≤ C/n^2) :
    |(ell*n*f₁+g₁+h₁/n+R₁)-(ell*n*f₀+g₀+h₀/n+R₀) -
      (ell*fp+(ell*fpp/2+gp)/n)| ≤ (ell*L+J+K+2*C)/n^2 := by
  have h₁' : |ell*n*(f₁-f₀-fp/n-fpp/(2*n^2))|≤ell*L/n^2 := by
    rw [abs_mul,abs_of_pos (mul_pos hell hn)]
    exact (mul_le_mul_of_nonneg_left hf (mul_pos hell hn).le).trans_eq (by field_simp [hn.ne'])
  have h₂' : |(h₁-h₀)/n|≤K/n^2 := by
    rw [abs_div,abs_of_pos hn]
    exact (div_le_div_of_nonneg_right hh hn.le).trans_eq (by ring)
  have h₃' : |R₁-R₀|≤2*C/n^2 := (abs_sub _ _).trans ((add_le_add hR₁ hR₀).trans_eq (by ring))
  have eq : (ell*n*f₁+g₁+h₁/n+R₁)-(ell*n*f₀+g₀+h₀/n+R₀) -
      (ell*fp+(ell*fpp/2+gp)/n) =
      ell*n*(f₁-f₀-fp/n-fpp/(2*n^2))+(g₁-g₀-gp/n)+(h₁-h₀)/n+(R₁-R₀) := by
    field_simp [hn.ne']
    ring
  rw [eq]
  exact ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁' hg)) h₂')) h₃')).trans_eq (by ring)

theorem shift_from_adjacent_signs {n sigma s δ eF eB C : ℝ}
    (hn : 0 < n) (hsigma : 0 < sigma)
    (heF : |eF| ≤ C/n^2) (heB : |eB| ≤ C/n^2)
    (hF : -(s+1/2-δ)/(sigma*n)+eF ≤ 0)
    (hB : 0 ≤ -(s-1/2-δ)/(sigma*n)+eB) :
    |s-δ| ≤ 1/2 + sigma*C/n := by
  have hsn : 0 < sigma*n := mul_pos hsigma hn
  have hl := (le_div_iff₀ hsn).mp (show eF ≤ (s+1/2-δ)/(sigma*n) by rw [neg_div] at hF; linarith)

  have hu := (div_le_iff₀ hsn).mp (show (s-1/2-δ)/(sigma*n) ≤ eB by rw [neg_div] at hB; linarith)
  have hE₁ := mul_le_mul_of_nonneg_right (abs_le.mp heF).1 hsn.le
  have hE₂ := mul_le_mul_of_nonneg_right (abs_le.mp heB).2 hsn.le
  have hEq : C/n^2*(sigma*n)=sigma*C/n := by field_simp [hn.ne']
  rw [hEq] at hE₂
  rw [neg_mul,hEq] at hE₁
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms adjacent_from_remainders
#print axioms shift_from_adjacent_signs
end PoweredBinomialRatios
