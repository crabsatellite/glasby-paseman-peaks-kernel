import RelativeError
import EndpointSum

namespace PoweredBinomialRatios

noncomputable def entropy (t : ℝ) := -t*Real.log t-(1-t)*Real.log (1-t)
noncomputable def terminalLead (ell a N t : ℝ) :=
  Real.exp (ell*(N*(entropy t+t*Real.log a)-
    (Real.log (2*Real.pi)+Real.log N+Real.log t+Real.log (1-t))/2))
noncomputable def terminalCorrection (ell t : ℝ) := ell*(1-1/(t*(1-t)))/12

theorem terminal_summand_log {ell a : ℝ} (ha : 0 < a) {n r : ℕ}
    (hr : 0 < r) (hrn : r < n) :
    let t := (r:ℝ)/n
    Real.log (summand ell a n r) =
      Real.log (terminalLead ell a n t) + terminalCorrection ell t/(n:ℝ)+ell*massLogError n r := by
  let t := (r:ℝ)/n
  have hN : (0:ℝ)<n := by exact_mod_cast hr.trans hrn
  have hR : (0:ℝ)<r := by exact_mod_cast hr
  have hRt : (r:ℝ)<n := by exact_mod_cast hrn
  have ht : 0 < t := div_pos hR hN
  have ht1 : t < 1 := (div_lt_one hN).mpr hRt
  have hchoose : 0 < (n.choose r:ℝ) := by exact_mod_cast Nat.choose_pos hrn.le
  have hNratio : (n:ℝ)*t=r := by dsimp [t]; field_simp
  have hlog := log_mass_exact ht ht1 hr hrn
  have hex : binomialKL t t=0 := by
    unfold binomialKL
    rw [div_self ht.ne',div_self (sub_pos.mpr ht1).ne',Real.log_one,mul_zero,mul_zero,add_zero]
  change Real.log (binomialMass t n r) =
    -(n:ℝ)*binomialKL t t -
      (Real.log (2*Real.pi)+Real.log n+Real.log t+Real.log (1-t))/2 +
      (1-1/(t*(1-t)))/(12*(n:ℝ)) + massLogError n r at hlog
  rw [hex] at hlog
  unfold binomialMass at hlog
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hchoose.ne' (by positivity),
    Real.log_pow,Real.log_pow,Nat.cast_sub hrn.le] at hlog
  change Real.log (((n.choose r:ℝ)^ell)*a^(ell*(r:ℝ))) = _
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow hchoose,Real.log_rpow ha]
  change ell * Real.log (n.choose r : ℝ) + ell * (r:ℝ) * Real.log a =
    Real.log (terminalLead ell a n t) + terminalCorrection ell t/(n:ℝ)+ell*massLogError n r
  unfold terminalLead terminalCorrection entropy
  rw [Real.log_exp]
  have heq : (n:ℝ)*(1-t) = (n:ℝ)-(r:ℝ) := by nlinarith only [hNratio]
  linear_combination (norm := (ring_nf; dsimp [t]; field_simp [hN.ne']; ring)) ell*hlog + (ell*Real.log t+ell*Real.log a)*(-hNratio) +
    ell*Real.log (1-t)*(-heq)

#print axioms terminal_summand_log
end PoweredBinomialRatios

namespace PoweredBinomialRatios

theorem terminal_relative_error_bound {ell a c L : ℝ}
    (hell : 0 < ell) (ha : 0 < a) (hc : 0 < c) (_hL : 0 ≤ L)
    {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (h₁ : c*(n:ℝ) ≤ r) (h₂ : c*(n:ℝ) ≤ (n:ℝ)-(r:ℝ))
    (hC : |terminalCorrection ell ((r:ℝ)/n)| ≤ L)
    (hbig : L + ell*((1+2/c^3)/12) ≤ n) :
    ∃ E : ℝ, |E| ≤ ((L+ell*((1+2/c^3)/12))^2+ell*((1+2/c^3)/12))/(n:ℝ)^2 ∧
      summand ell a n r = terminalLead ell a n ((r:ℝ)/n) *
        (1+terminalCorrection ell ((r:ℝ)/n)/(n:ℝ)+E) := by
  let t := (r:ℝ)/n
  let A := terminalCorrection ell t
  let D := ell*((1+2/c^3)/12)
  let e := ell*massLogError n r
  let s := A/(n:ℝ)+e
  have hn : (0:ℝ) < n := by exact_mod_cast hr.trans hrn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he : |e| ≤ D/(n:ℝ)^2 := by
    dsimp [e]
    rw [abs_mul,abs_of_pos hell]
    refine (mul_le_mul_of_nonneg_left (massLogError_compact hc hr hrn h₁ h₂) hell.le).trans ?_
    dsimp [D]
    have hd : (n:ℝ)^2 ≤ (n:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0≤(n:ℝ)-1 by linarith)]
    calc
      _ = (ell*((1+2/c^3)/12))/(n:ℝ)^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left hD (sq_pos_of_pos hn) hd
  have hs : |s| ≤ (L+D)/(n:ℝ) := by
    dsimp [s]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hn]
    have h := div_le_div_of_nonneg_left hD hn (show (n:ℝ)≤(n:ℝ)^2 by nlinarith)
    exact (add_le_add (div_le_div_of_nonneg_right hC hn.le) (he.trans h)).trans_eq (by ring)
  have hs1 : |s| ≤ 1 := hs.trans ((div_le_one hn).mpr hbig)
  let E := Real.exp s-1-A/(n:ℝ)
  refine ⟨E,?_,?_⟩
  · have hE : E = (Real.exp s-1-s)+e := by dsimp [E,s]; ring
    rw [hE]
    have hsq : s^2 ≤ ((L+D)/(n:ℝ))^2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ (abs_nonneg _) hs _
    exact ((abs_add_le _ _).trans (add_le_add ((Real.abs_exp_sub_one_sub_id_le hs1).trans hsq) he)).trans_eq
      (by dsimp [D]; ring)
  · have hp := summand_pos hell ha hrn.le
    have ht := terminal_summand_log (ell := ell) ha hr hrn
    have hlead : 0 < terminalLead ell a n t := Real.exp_pos _
    change summand ell a n r=terminalLead ell a n t*(1+A/(n:ℝ)+E)
    rw [show 1+A/(n:ℝ)+E=Real.exp s by dsimp [E]; ring,
      ← Real.exp_log hp,← Real.exp_log hlead,← Real.exp_add]
    congr 1
    exact ht.trans (by dsimp [s,e,A]; ring)

#print axioms terminal_relative_error_bound
end PoweredBinomialRatios
