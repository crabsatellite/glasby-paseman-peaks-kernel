import RatioInputs

open Finset
namespace PoweredBinomialRatios

noncomputable def peakRho (a : ℝ) := binomP (a/(1+a))
noncomputable def peakBase (a : ℝ) := 1+a/(1+a)

lemma peakRho_formula {a : ℝ} (ha : 0 < a) : peakRho a = a/(1+2*a) := by
  unfold peakRho binomP
  have h : (0:ℝ)<1+a := by positivity
  have h' : 0 < 1+a/(1+a) := by positivity
  field_simp [h.ne',h'.ne']
  ring

lemma weighted_prefix_tilt {a ell : ℝ} (ha : 0 < a) {n i r : ℕ} (hi : i ≤ n) :
    summand ell a n i/(1+a)^(ell*(r:ℝ)) =
      peakBase a^(ell*(n:ℝ)) *
      ((1+a)^(ell*((i:ℝ)-(r:ℝ)))*(binomialMass (peakRho a) n i)^ell) := by
  let q := a/(1+a)
  have hq : 0 < q := by dsimp [q]; positivity
  have hb : 0 < 1+a := by positivity
  have hA : a = q*(1+a) := by dsimp [q]; field_simp
  have h : summand ell a n i = summand ell q n i*(1+a)^(ell*(i:ℝ)) := by
    unfold summand
    change (n.choose i:ℝ)^ell * a^(ell*(i:ℝ)) = _
    nth_rw 1 [hA]
    rw [Real.mul_rpow hq.le hb.le, mul_assoc]
    rfl
  rw [h,summand_tilt hq hi]
  change _ = (1+q)^(ell*(n:ℝ))*((1+a)^(ell*((i:ℝ)-(r:ℝ)))*(binomialMass (binomP q) n i)^ell)
  rw [show ell*((i:ℝ)-(r:ℝ))=ell*(i:ℝ)-ell*(r:ℝ) by ring,Real.rpow_sub hb]
  ring

lemma denominator_polynomial_lower {ell a : ℝ} (hell : 0 < ell) (ha : 0 < a) (r : ℕ) :
    (1+a)^(ell*(r:ℝ))/((r:ℝ)+1)^ell ≤ fullSum ell a r := by
  let p := binomP a
  have hp : 0 < p := binomP_pos ha
  have hp' : p < 1 := binomP_lt_one ha
  have H : ∃ i ∈ range (r+1), (1/((r:ℝ)+1)) ≤ binomialMass p r i := by
    by_contra! h
    have hn : (range (r+1)).Nonempty := ⟨0,by simp⟩
    have he := Finset.sum_lt_sum_of_nonempty hn h
    rw [mass_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,mul_one_div,
      div_self (by positivity)] at he
    exact (lt_irrefl _ he)
  obtain ⟨i,hi,h⟩ := H
  have h' := Real.rpow_le_rpow (by positivity) h hell.le
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow] at h'
  have hsum := Finset.single_le_sum (s := range (r+1)) (f := fun j => (binomialMass p r j)^ell)
    (fun j _ => Real.rpow_nonneg (mass_nonneg hp.le hp'.le _ _) _) hi
  rw [denominator_tilt ha]
  rw [div_eq_mul_inv,← one_div]
  exact mul_le_mul_of_nonneg_left (h'.trans hsum) (by positivity)

#print axioms weighted_prefix_tilt
#print axioms denominator_polynomial_lower
end PoweredBinomialRatios

open Finset
namespace PoweredBinomialRatios

/-- Uniform off-peak estimate, with explicit exponential suppression, proved by direct tilting. -/
theorem ratio_global_off_peak {a ell ε : ℝ} (ha : 0 < a) (hell : 0 < ell) (hε : 0 < ε)
    {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (hsep : ε ≤ |(r:ℝ)/n-peakRho a|) :
    ratio ell a n r ≤
      ((n:ℝ)+1)*((r:ℝ)+1)^ell*peakBase a^(ell*(n:ℝ)) *
        Real.exp (-(min (ell*ε^2/2) (ell*ε*Real.log (1+a)/2))*(n:ℝ)) := by
  let p := peakRho a
  let a₁ := 1+a
  let B := peakBase a^(ell*(n:ℝ))
  let K := min (ell*ε^2/2) (ell*ε*Real.log a₁/2)
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hp : 0 < p := binomP_pos (by positivity)
  have hp₁ : p < 1 := binomP_lt_one (by positivity)
  have hA : 1 < a₁ := by dsimp [a₁]; linarith
  have hApos : 0 < a₁ := zero_lt_one.trans hA
  have hlog : 0 < Real.log a₁ := Real.log_pos hA
  have hB : 0 < B := by dsimp [B,peakBase]; positivity
  have hterm (i : ℕ) (hi : i ≤ r) :
      summand ell a n i/a₁^(ell*(r:ℝ)) ≤ B*Real.exp (-K*(n:ℝ)) := by
    rw [show a₁=1+a by rfl, weighted_prefix_tilt ha (hi.trans hr)]
    apply mul_le_mul_of_nonneg_left _ hB.le
    have hic : (i:ℝ) ≤ r := by exact_mod_cast hi
    have htilt : a₁^(ell*((i:ℝ)-(r:ℝ))) ≤ 1 := by
      rw [← Real.rpow_zero a₁]
      exact Real.rpow_le_rpow_of_exponent_le hA.le (mul_nonpos_of_nonneg_of_nonpos hell.le (sub_nonpos.mpr hic))
    by_cases hfar : ε/2 ≤ |(i:ℝ)/n-p|
    · have hm := Real.rpow_le_rpow (mass_nonneg hp.le hp₁.le n i)
        (mass_gaussian_envelope hp hp₁ hn (hi.trans hr)) hell.le
      rw [← Real.exp_mul] at hm
      have hsep' : (ε/2)^2 ≤ ((i:ℝ)/n-p)^2 := by
        rw [← sq_abs ((i:ℝ)/n-p)]
        exact pow_le_pow_left₀ (by positivity) hfar _
      refine (mul_le_mul htilt hm (Real.rpow_nonneg (mass_nonneg hp.le hp₁.le _ _) _) (by norm_num)).trans ?_
      rw [one_mul]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hsep' (show 0 ≤ 2*ell*(n:ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_right (min_le_left (ell*ε^2/2) (ell*ε*Real.log a₁/2)) hN.le
      nlinarith only [h1,h2]
    · have hclose : |(i:ℝ)/n-p| < ε/2 := lt_of_not_ge hfar
      have hgap : ε/2 ≤ ((r:ℝ)-(i:ℝ))/n := by
        have h := abs_add_le (((r:ℝ)-(i:ℝ))/n) ((i:ℝ)/n-p)
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hic) hN.le)] at h
        rw [show ((r:ℝ)-(i:ℝ))/n+((i:ℝ)/n-p)=(r:ℝ)/n-p by ring] at h
        linarith
      have hgap' := (le_div_iff₀ hN).mp hgap
      have ht : a₁^(ell*((i:ℝ)-(r:ℝ))) ≤ Real.exp (-K*(n:ℝ)) := by
        rw [Real.rpow_def_of_pos hApos]
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hgap' (mul_pos hlog hell).le
        have h2 := mul_le_mul_of_nonneg_right (min_le_right (ell*ε^2/2) (ell*ε*Real.log a₁/2)) hN.le
        nlinarith only [h1,h2]
      have hMass := Real.rpow_le_rpow (mass_nonneg hp.le hp₁.le n i)
        (mass_le_one hp.le hp₁.le (hi.trans hr)) hell.le
      rw [Real.one_rpow] at hMass
      exact (mul_le_mul ht hMass (Real.rpow_nonneg (mass_nonneg hp.le hp₁.le _ _) _) (Real.exp_pos _).le).trans_eq (mul_one _)
  have hLower := denominator_polynomial_lower hell ha r
  have hDen : 0 < fullSum ell a r := denominator_pos hell ha
  have hPow : 0 < a₁^(ell*(r:ℝ)) := by positivity
  have hPoly : 0 < ((r:ℝ)+1)^ell := by positivity
  have hPN : 0 ≤ rowPrefix (summand ell a n) r := Finset.sum_nonneg fun i hi =>
    (summand_pos hell ha ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hr)).le
  have hSum : rowPrefix (summand ell a n) r/a₁^(ell*(r:ℝ)) ≤ ((n:ℝ)+1)*(B*Real.exp (-K*(n:ℝ))) := by
    unfold rowPrefix
    rw [Finset.sum_div]
    calc
      _ ≤ ∑ _i ∈ range (r+1), B*Real.exp (-K*(n:ℝ)) :=
        Finset.sum_le_sum fun i hi => hterm i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = ((r:ℝ)+1)*(B*Real.exp (-K*(n:ℝ))) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hr) (by positivity)
  change rowPrefix (summand ell a n) r / fullSum ell a r ≤ _
  calc
    _ ≤ rowPrefix (summand ell a n) r/(a₁^(ell*(r:ℝ))/((r:ℝ)+1)^ell) :=
      div_le_div_of_nonneg_left hPN (div_pos hPow hPoly) hLower
    _ = (rowPrefix (summand ell a n) r/a₁^(ell*(r:ℝ)))*((r:ℝ)+1)^ell := by field_simp [hPow.ne',hPoly.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_right hSum hPoly.le).trans_eq (by ring)

#print axioms ratio_global_off_peak
end PoweredBinomialRatios
