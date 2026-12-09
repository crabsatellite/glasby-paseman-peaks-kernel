import ManuscriptGlasbyNearest

open Finset Filter
open scoped Topology
namespace PoweredBinomialRatios

def IsPeak (ell a : ℝ) (n r : ℕ) : Prop :=
  r ≤ n ∧ ∀ j ≤ n, ratio ell a n j ≤ ratio ell a n r

theorem peak_exists (ell a : ℝ) (n : ℕ) : ∃ r, IsPeak ell a n r := by
  obtain ⟨r,hr,h⟩ := Finset.exists_max_image (Finset.range (n+1)) (ratio ell a n)
    ⟨0,by simp⟩
  exact ⟨r,Nat.le_of_lt_succ (mem_range.mp hr),fun j hj => h j (mem_range.mpr (Nat.lt_succ_of_le hj))⟩

theorem peaks_eventually_localized {a ell ε : ℝ} (ha : 0 < a) (hell : 0 < ell) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, IsPeak ell a n r → |(r:ℝ)/n-peakRho a| < ε := by
  let K := min (ell*ε^2/2) (ell*ε*Real.log (1+a)/2)
  have hlog : 0 < Real.log (1+a) := Real.log_pos (by linarith)
  have hK : 0 < K := lt_min (by positivity) (by positivity)
  let A := peakA ell a (peakRho a)
  have hA : 0 < A := peak_A_pos hell ha (peakRho_pos ha) (peakRho_lt_p ha)
  let d := ell+2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d K hK).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((2:ℝ)^d)
  have ht' := ht.eventually_lt_const (show (2:ℝ)^d*0 < A/2 by simpa using half_pos hA)
  obtain ⟨C,_hC,hComp⟩ := ManuscriptGlasby.check_unshifted_competitor ha hell
  have hRel := (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ),ht',hComp,hRel] with n hn hsmall hNear hRel'
  intro r hr
  by_contra! hsep
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < n := by omega
  have hnx : 0 < (n:ℝ) := by linarith
  let P := peakBase a^(ell*(n:ℝ))
  have hP : 0 < P := by dsimp [P]; unfold peakBase; positivity
  have hsqrt := Real.sqrt_pos_of_pos hnx
  have hsqrt_le : Real.sqrt (n:ℝ) ≤ (n:ℝ)+1 := by
    nlinarith [Real.sq_sqrt hnx.le, Real.sqrt_nonneg (n:ℝ), sq_nonneg (Real.sqrt (n:ℝ)-1)]
  obtain ⟨i,hi,hmin⟩ := ManuscriptGlasby.check_unshifted_nearest_exists ha n
  have hHalf : |(i:ℝ)-ManuscriptGlasby.rho a*(n:ℝ)| ≤ 1/2 :=
    (hmin (peakRound (ManuscriptGlasby.rho a*(n:ℝ)))).trans
      (peakRound_half (ManuscriptGlasby.rho a*(n:ℝ)))
  obtain ⟨E,hE,hEq⟩ := hNear i hHalf
  have hlead : ManuscriptGlasby.leading a ell n = (A/Real.sqrt (n:ℝ))*P := by
    rw [ManuscriptGlasby.leading, show A = paperPeakConstant ell a from peak_A_at_rho ha hell,
      show P = (ManuscriptGlasby.B a)^(ell*(n:ℝ)) from
        congrArg (fun y : ℝ => y^(ell*(n:ℝ))) (peakBase_formula ha)]
    rfl
  have hEq' : ratio ell a n i = (A/Real.sqrt (n:ℝ))*P*(1+E) := by
    change ManuscriptGlasby.G a ell n i = _
    rwa [hlead] at hEq
  have hLo : (A/Real.sqrt (n:ℝ))*P*(1/2) ≤ ratio ell a n r := by
    have hErr := (abs_le.mp hE).1
    calc
      _ ≤ (A/Real.sqrt (n:ℝ))*P*(1+E) :=
        mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1+E by linarith)
          (mul_pos (div_pos hA hsqrt) hP).le
      _ = ratio ell a n i := hEq'.symm
      _ ≤ _ := hr.2 i hi
  have hUp := paper_ratio_global_off_peak ha hell hε hn' hr.1 hsep
  have hrpow : ((r:ℝ)+1)^ell ≤ ((n:ℝ)+1)^ell := by
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hr.1) hell.le
  have hG : ratio ell a n r ≤ P*((n:ℝ)+1)^(ell+1)*Real.exp (-K*(n:ℝ)) := by
    refine hUp.trans ?_
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow (show 0 ≤ (n:ℝ)+1 by positivity)) hP.le)
      (Real.exp_pos (-K*(n:ℝ))).le
    refine h.trans_eq ?_
    rw [Real.rpow_add (show 0 < (n:ℝ)+1 by positivity),Real.rpow_one]
    ring
  have hge : A/2 ≤ ((n:ℝ)+1)^d*Real.exp (-K*(n:ℝ)) := by
    have hC' := mul_le_mul_of_nonneg_right (hLo.trans hG) hsqrt.le
    have hSq' := mul_le_mul_of_nonneg_left hsqrt_le
      (show 0 ≤ P*((n:ℝ)+1)^(ell+1)*Real.exp (-K*(n:ℝ)) by positivity)
    apply le_of_mul_le_mul_left _ hP
    calc
      P*(A/2) = ((A/Real.sqrt (n:ℝ))*P*(1/2))*Real.sqrt (n:ℝ) := by
        field_simp [hsqrt.ne']
      _ ≤ (P*((n:ℝ)+1)^(ell+1)*Real.exp (-K*(n:ℝ)))*((n:ℝ)+1) := hC'.trans hSq'
      _ = P*(((n:ℝ)+1)^d*Real.exp (-K*(n:ℝ))) := by
        have he : ((n:ℝ)+1)^d = ((n:ℝ)+1)^(ell+1)*((n:ℝ)+1) := by
          change ((n:ℝ)+1)^(ell+2) = _
          calc
            _ = ((n:ℝ)+1)^((ell+1)+1) := by congr 1; ring
            _ = ((n:ℝ)+1)^(ell+1)*((n:ℝ)+1)^(1:ℝ) :=
              Real.rpow_add (by positivity) _ _
            _ = _ := by rw [Real.rpow_one]
        rw [he]
        ring
  have hnle : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith
  have hpow := Real.rpow_le_rpow (show 0 ≤ (n:ℝ)+1 by positivity) hnle hd
  rw [Real.mul_rpow (by norm_num) (by linarith)] at hpow
  have hfinal := hge.trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
  change (2:ℝ)^d*((n:ℝ)^d * Real.exp (-K*(n:ℝ))) < A/2 at hsmall
  rw [← mul_assoc] at hsmall
  exact (not_lt_of_ge hfinal) hsmall

#print axioms peaks_eventually_localized
end PoweredBinomialRatios
