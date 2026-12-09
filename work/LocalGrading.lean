import PoweredLocalMass

namespace PoweredBinomialRatios

lemma abs_polyMonomial_bound (y : ℝ) {i k : ℕ} (hik : i ≤ k) :
    |y^i| ≤ (1+|y|)^k := by
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg y) (by linarith) i).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg y]) hik)

noncomputable def localPC (p : ℝ) :=
  |(1-2*p)/(6*(p*(1-p))^2)| + |(1-2*p)/(2*(p*(1-p)))|

noncomputable def localQC (p : ℝ) :=
  |-(1-3*(p*(1-p)))/(12*(p*(1-p))^3)| +
  |(1-2*(p*(1-p)))/(4*(p*(1-p))^2)| + |(1-1/(p*(1-p)))/12|

noncomputable def localUC (p : ℝ) :=
  |-((1-p)⁻¹^4-p⁻¹^4)/20| + |-(p⁻¹^3-(1-p)⁻¹^3)/6| + |(p⁻¹^2-(1-p)⁻¹^2)/12|

lemma abs_monomial_scaled (a y : ℝ) {i k : ℕ} (hik : i ≤ k) :
    |a*y^i| ≤ |a| * (1+|y|)^k := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_polyMonomial_bound y hik) (abs_nonneg _)

lemma local_P_bound (p y : ℝ) :
    |binomialP (1-2*p) (p*(1-p)) y| ≤ localPC p * (1+|y|)^3 := by
  unfold binomialP localPC
  rw [show (1-2*p)*(y^3/(6*(p*(1-p))^2)-y/(2*(p*(1-p)))) =
      ((1-2*p)/(6*(p*(1-p))^2))*y^3 - ((1-2*p)/(2*(p*(1-p))))*y^1 by ring]
  exact (abs_sub _ _).trans ((add_le_add (abs_monomial_scaled _ _ (by decide : 3 ≤ 3))
    (abs_monomial_scaled _ _ (by decide : 1 ≤ 3))).trans_eq (by ring))

lemma local_Q_bound (p y : ℝ) :
    |binomialQ (p*(1-p)) y| ≤ localQC p * (1+|y|)^4 := by
  unfold binomialQ localQC
  rw [show -(1-3*(p*(1-p)))*y^4/(12*(p*(1-p))^3) +
       (1-2*(p*(1-p)))*y^2/(4*(p*(1-p))^2)+(1-1/(p*(1-p)))/12 =
      (-(1-3*(p*(1-p)))/(12*(p*(1-p))^3))*y^4 +
      ((1-2*(p*(1-p)))/(4*(p*(1-p))^2))*y^2 +
      ((1-1/(p*(1-p)))/12)*y^0 by ring]
  have A := abs_monomial_scaled (-(1-3*(p*(1-p)))/(12*(p*(1-p))^3)) y (by decide : 4 ≤ 4)
  have B := abs_monomial_scaled ((1-2*(p*(1-p)))/(4*(p*(1-p))^2)) y (by decide : 2 ≤ 4)
  have C := abs_monomial_scaled ((1-1/(p*(1-p)))/12) y (by decide : 0 ≤ 4)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add A B)) C)
    |>.trans_eq (by ring)

lemma local_U_bound (p y : ℝ) :
    |binomialU p y| ≤ localUC p * (1+|y|)^5 := by
  unfold binomialU localUC
  rw [show -((1-p)⁻¹^4-p⁻¹^4)*y^5/20-(p⁻¹^3-(1-p)⁻¹^3)*y^3/6+
      (p⁻¹^2-(1-p)⁻¹^2)*y/12 =
      (-((1-p)⁻¹^4-p⁻¹^4)/20)*y^5 +
      (-(p⁻¹^3-(1-p)⁻¹^3)/6)*y^3 + ((p⁻¹^2-(1-p)⁻¹^2)/12)*y^1 by ring]
  have A := abs_monomial_scaled (-((1-p)⁻¹^4-p⁻¹^4)/20) y (by decide : 5 ≤ 5)
  have B := abs_monomial_scaled (-(p⁻¹^3-(1-p)⁻¹^3)/6) y (by decide : 3 ≤ 5)
  have C := abs_monomial_scaled ((p⁻¹^2-(1-p)⁻¹^2)/12) y (by decide : 1 ≤ 5)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add A B)) C)
    |>.trans_eq (by ring)

#print axioms local_P_bound
#print axioms local_Q_bound
#print axioms local_U_bound
end PoweredBinomialRatios

namespace PoweredBinomialRatios

noncomputable def gradingC (ell p c : ℝ) :=
  1+ell*localPC p+ell*localQC p+ell*localUC p+ell*massLogC p c

theorem powered_local_mass_weighted {p ell c e y : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hell : 0 < ell)
    (hc : 0 < c) {N i : ℕ} (hi : 0 < i) (hiN : i < N)
    (hl : c*(N:ℝ) ≤ i) (hu : c*(N:ℝ) ≤ (N:ℝ)-(i:ℝ))
    (hs : (i:ℝ)/N = p+y*e) (h₁ : |y*e| ≤ p/2) (h₂ : |y*e| ≤ (1-p)/2)
    (he : (N:ℝ)*e^2=1) (he₀ : 0 ≤ e)
    (ht1 : gradingC ell p c*(1+|y|)^3*e ≤ 1) :
    |(binomialMass p N i)^ell -
      massGaussianLead p ell N y * powerLocalBracket
        (ell*(binomialP (1-2*p) (p*(1-p)) y*e))
        (ell*(binomialQ (p*(1-p)) y*e^2))
        (ell*(binomialU p y*e^3)) 1| ≤
      massGaussianLead p ell N y * ((81*Real.exp 3+Real.exp 4+8)*(gradingC ell p c)^4 *
        (1+|y|)^12/(N:ℝ)^2) := by
  have hq := sub_pos.mpr hp1
  have hn : (0:ℝ)<N := by exact_mod_cast hi.trans hiN
  let C := gradingC ell p c
  let z := 1+|y|
  let t := C*z^3*e
  have hPC : 0 ≤ localPC p := by unfold localPC; positivity
  have hQC : 0 ≤ localQC p := by unfold localQC; positivity
  have hUC : 0 ≤ localUC p := by unfold localUC; positivity
  have hM : 0 ≤ massLogC p c := by unfold massLogC klC; positivity
  have hPCn := mul_nonneg hell.le hPC
  have hQCn := mul_nonneg hell.le hQC
  have hUCn := mul_nonneg hell.le hUC
  have hMn := mul_nonneg hell.le hM
  have hc₁ : 1 ≤ C := by
    dsimp [C,gradingC]
    linarith
  have hPC' : ell*localPC p ≤ C := by
    dsimp [C,gradingC]
    linarith
  have hQC' : ell*localQC p ≤ C^2 := by
    have h : ell*localQC p ≤ C := by
      dsimp [C,gradingC]
      linarith
    exact h.trans (by nlinarith)
  have hUC' : ell*localUC p ≤ C^3 := by
    have h : ell*localUC p ≤ C := by
      dsimp [C,gradingC]
      linarith
    exact h.trans (by simpa only [pow_one] using pow_le_pow_right₀ hc₁ (by decide : 1 ≤ 3))
  have hM' : ell*massLogC p c ≤ C^4 := by
    have h : ell*massLogC p c ≤ C := by
      dsimp [C,gradingC]
      linarith
    exact h.trans (by simpa only [pow_one] using pow_le_pow_right₀ hc₁ (by decide : 1 ≤ 4))
  have hz : 1 ≤ z := by dsimp [z]; linarith [abs_nonneg y]
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hE : e^2=1/(N:ℝ) := (eq_div_iff hn.ne').mpr (by linarith [mul_comm (N:ℝ) (e^2)])
  have hE₄ : e^4=1/(N:ℝ)^2 := by rw [show e^4=(e^2)^2 by ring,hE]; ring
  have ha : |ell*(binomialP (1-2*p) (p*(1-p)) y*e)| ≤ t := by
    rw [abs_mul,abs_mul,abs_of_pos hell,abs_of_nonneg he₀]
    calc
      _ ≤ ell*(localPC p*z^3*e) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (local_P_bound p y) he₀) hell.le
      _ = (ell*localPC p)*z^3*e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPC' (by positivity)) he₀
  have hb : |ell*(binomialQ (p*(1-p)) y*e^2)| ≤ t^2 := by
    rw [abs_mul,abs_mul,abs_of_pos hell,abs_of_nonneg (sq_nonneg e)]
    calc
      _ ≤ ell*(localQC p*z^4*e^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (local_Q_bound p y) (sq_nonneg _)) hell.le
      _ = (ell*localQC p)*z^4*e^2 := by ring
      _ ≤ C^2*z^6*e^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul hQC' (pow_le_pow_right₀ hz (by decide : 4 ≤ 6)) (by positivity) (by positivity))
        (sq_nonneg e)
      _ = _ := by dsimp [t]; ring
  have hu' : |ell*(binomialU p y*e^3)| ≤ t^3 := by
    rw [abs_mul,abs_mul,abs_of_pos hell,abs_of_nonneg (pow_nonneg he₀ 3)]
    calc
      _ ≤ ell*(localUC p*z^5*e^3) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (local_U_bound p y) (pow_nonneg he₀ _)) hell.le
      _ = (ell*localUC p)*z^5*e^3 := by ring
      _ ≤ C^3*z^9*e^3 := mul_le_mul_of_nonneg_right
        (mul_le_mul hUC' (pow_le_pow_right₀ hz (by decide : 5 ≤ 9)) (by positivity) (by positivity))
        (pow_nonneg he₀ 3)
      _ = _ := by dsimp [t]; ring
  have hd : ell*(massLogC p c*(1+|y|^6)/(N:ℝ)^2) ≤ t^4 := by
    have hy : 1+|y|^6 ≤ z^12 := by
      have h : 1+|y|^6 ≤ z^6 := by
        dsimp [z]
        nlinarith [pow_nonneg (abs_nonneg y) 2,pow_nonneg (abs_nonneg y) 3,
          pow_nonneg (abs_nonneg y) 4,pow_nonneg (abs_nonneg y) 5,abs_nonneg y]
      exact h.trans (pow_le_pow_right₀ hz (by decide : 6 ≤ 12))
    calc
      _ = ell*massLogC p c*(1+|y|^6)*e^4 := by rw [hE₄]; ring
      _ ≤ C^4*z^12*e^4 := by gcongr
      _ = _ := by dsimp [t]; ring
  refine (powered_local_mass_quantified hp hp1 hell hc hi hiN hl hu hs h₁ h₂ he
    ht ht1 ha hb hu' hd).trans_eq ?_
  dsimp [t,C,z]
  rw [show (gradingC ell p c*(1+|y|)^3*e)^4 =
    (gradingC ell p c)^4*(1+|y|)^12*e^4 by ring,hE₄]
  ring

#print axioms powered_local_mass_weighted
end PoweredBinomialRatios
