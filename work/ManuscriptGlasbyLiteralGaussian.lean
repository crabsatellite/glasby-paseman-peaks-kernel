import ManuscriptGlasbyLiteralPeakConsequences

set_option autoImplicit false
open Set Filter
open scoped Topology
open PoweredBinomialRatios
namespace ManuscriptGlasby

theorem source_C_positive {a ell : ℝ} (ha : 0<a) (he : 0<ell) : 0<C a ell := by
  change 0<paperPeakConstant ell a
  rw [← peak_A_at_rho ha he]
  exact peak_A_pos he ha (peakRho_pos ha) (peakRho_lt_p ha)

theorem source_B_positive {a : ℝ} (ha : 0<a) : 0<B a := by unfold B; positivity

theorem unnormalized_profile_identity {a ell : ℝ} (ha : 0<a) (he : 0<ell)
    (n r : ℕ) (hn : 0<n) :
    Real.sqrt n*G a ell n r/(B a)^(ell*(n:ℝ))=C a ell*profile ell a n r := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hs := (Real.sqrt_pos.2 hn').ne'
  have hC := (source_C_positive ha he).ne'
  have hB := (Real.rpow_pos_of_pos (source_B_positive ha) (ell*(n:ℝ))).ne'
  rw [check_G,profile,scaledPeakLead,peak_A_at_rho ha he,peakBase_formula ha]
  change Real.sqrt n*ratio ell a n r/(B a)^(ell*(n:ℝ))=
    C a ell*(ratio ell a n r/(C a ell/Real.sqrt n*(B a)^(ell*(n:ℝ))))
  field_simp

/-- Literal Eq. (profile), with the exact normalization and in fact
uniformly over the entire finite row. -/
theorem check_literal_raw_gaussian_profile {a ell : ℝ} (ha : 0<a) (he : 0<ell) :
    ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ r≤n, let z := coord a n (r:ℤ)
      |Real.sqrt n*G a ell n r/(B a)^(ell*(n:ℝ)) -
        C a ell*Real.exp (-z^2/(2*variance a ell))|≤ε := by
  intro ε hε
  have hp := source_C_positive ha he
  filter_upwards [uniform_profile_limit ha he (ε/C a ell) (div_pos hε hp),
    eventually_gt_atTop (0:ℕ)] with n h hn
  intro r hr z
  have hr' : (0:ℤ)≤(r:ℤ) ∧ (r:ℤ)≤(n:ℤ) := ⟨by positivity,by exact_mod_cast hr⟩
  have h' := h (r:ℤ)
  simp only [intProfile,if_pos hr',Int.toNat_natCast] at h'
  have zEq : z=peakZ a n r := check_coord ha hn _
  rw [unnormalized_profile_identity ha he n r hn,zEq,check_variance_literal ha]
  change |C a ell*profile ell a n r-C a ell*peakGaussian ell a (peakZ a n r)|≤ε
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left h' hp.le).trans_eq (mul_div_cancel₀ ε hp.ne')

/-- Literal Eq. (gaussbound), retaining ((r−ρn)^2)/n, independently
of the normalized-law definitions. -/
theorem check_literal_gaussian_envelope {a ell l u : ℝ} (ha : 0<a) (he : 0<ell)
    (hl : 0<l) (hlu : l≤u) (hu : u<a/(1+a)) :
    ∃ K>0, ∃ c>0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ((r:ℝ)/n)∈Icc l u →
       G a ell n r≤K/Real.sqrt n*(B a)^(ell*(n:ℝ))*
        Real.exp (-c*(((r:ℝ)-rho a*n)^2/(n:ℝ))) := by
  obtain ⟨K,hK,h⟩ := gaussian_profile_envelope he ha hl hlu hu
  have hC := source_C_positive ha he
  refine ⟨(K+1)*C a ell,by positivity,2*ell,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n h hn
  intro r hr
  have hnp : (0:ℝ)<n := by exact_mod_cast hn
  have hLead : 0<scaledPeakLead ell a n := by rw [← scaledPeakLead_log ha he hnp]; positivity
  have hE := (h r hr).2
  unfold profile at hE
  apply (div_le_iff₀ hLead).mp at hE
  rw [check_G]
  refine hE.trans ?_
  have hZ : (peakZ a n r)^2=((r:ℝ)-rho a*n)^2/(n:ℝ) := by
    rw [← check_coord ha hn,coord,div_pow,Real.sq_sqrt hnp.le]
    simp only [Int.cast_natCast]
  rw [hZ,scaledPeakLead,peak_A_at_rho ha he,peakBase_formula ha]
  change _ ≤ (K+1)*C a ell/Real.sqrt n*B a^(ell*(n:ℝ))*
    Real.exp (-(2*ell)*(((r:ℝ)-rho a*n)^2/(n:ℝ)))
  have hB : 0<(B a)^(ell*(n:ℝ)) := Real.rpow_pos_of_pos (source_B_positive ha) _
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnp
  calc
    _ = K*C a ell/Real.sqrt n*B a^(ell*(n:ℝ))*
        Real.exp (-(2*ell)*(((r:ℝ)-rho a*n)^2/(n:ℝ))) := by
      rw [show paperPeakConstant ell a=C a ell from rfl, show (1+2*a)/(1+a)=B a from rfl]
      ring
    _ ≤ _ := by gcongr; linarith

/-- The cited floor index is a maximizer for every row. Uniqueness is
claimed only for n≥2; the one-step row has equal endpoints. -/
theorem check_square_unit_all_row_argmax (n : ℕ) : Maximizes 1 2 n ((n+2)/3) := by
  refine ⟨by omega,?_⟩
  intro r hr
  by_cases hn : 2≤n
  · by_cases he : r=(n+2)/3
    · rw [he]
    · exact (check_square_unit n hn r hr he).le
  · have hn' : n≤1 := by omega
    interval_cases n <;> interval_cases r <;> simp only [check_G] <;> try rfl
    rw [ratio_zero (by norm_num) (by norm_num),ratio_diagonal (by norm_num) (by norm_num)]

end ManuscriptGlasby
#print axioms ManuscriptGlasby.check_literal_raw_gaussian_profile
#print axioms ManuscriptGlasby.check_literal_gaussian_envelope
#print axioms ManuscriptGlasby.check_square_unit_all_row_argmax
