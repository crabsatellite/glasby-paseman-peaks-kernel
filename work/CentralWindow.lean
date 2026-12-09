import LocalGrading
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def mesh (N : ℝ) : ℝ := N^(-(1/2:ℝ))
noncomputable def radius (N : ℝ) : ℝ := N^(1/30:ℝ)

lemma mesh_pos {N : ℝ} (hN : 0 < N) : 0 < mesh N := by unfold mesh; positivity

lemma mesh_sq_relation {N : ℝ} (hN : 0 < N) : N*(mesh N)^2=1 := by
  unfold mesh
  rw [← Real.rpow_natCast,← Real.rpow_mul hN.le,
    show -(1/2:ℝ)*(2:ℕ)=(-1:ℝ) by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hN.ne']

lemma radius_ge_one {N : ℝ} (hN : 1 ≤ N) : 1 ≤ radius N := by
  unfold radius
  exact Real.one_le_rpow hN (by norm_num)

theorem central_shift_bound {N y : ℝ} (hN : 0 < N) (hy : |y| ≤ radius N) :
    |y*mesh N| ≤ N^(-(7/15:ℝ)) := by
  rw [abs_mul,abs_of_pos (mesh_pos hN)]
  refine (mul_le_mul_of_nonneg_right hy (mesh_pos hN).le).trans_eq ?_
  unfold radius mesh
  rw [← Real.rpow_add hN]
  norm_num

theorem central_grading_bound {N C y : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hy : |y| ≤ radius N) :
    C*(1+|y|)^3*mesh N ≤ 8*C*N^(-(2/5:ℝ)) := by
  have hn : 0 < N := by linarith
  have hr := radius_ge_one hN
  have h := pow_le_pow_left₀ (show 0 ≤ 1+|y| by positivity)
    (show 1+|y| ≤ 2*radius N by linarith) 3
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC) (mesh_pos hn).le).trans_eq ?_
  unfold radius mesh
  rw [mul_pow, ← Real.rpow_natCast (N^(1/30:ℝ)), ← Real.rpow_mul hn.le]
  rw [show C*(2^3*N^((1/30:ℝ)*(3:ℕ)))*N^(-(1/2:ℝ)) =
    8*C*(N^((1/30:ℝ)*(3:ℕ))*N^(-(1/2:ℝ))) by ring,
    ← Real.rpow_add hn]
  norm_num

noncomputable def centralC (p : ℝ) : ℝ := min p (1-p)/2

theorem eventually_central_conditions {p ell : ℝ} (hp : 0 < p) (hp1 : p < 1) (hell : 0 < ell) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ y : ℝ,
      (i:ℝ)/(N:ℝ)=p+y*mesh N → |y| ≤ radius N →
      0 < i ∧ i < N ∧
      centralC p*(N:ℝ) ≤ i ∧ centralC p*(N:ℝ) ≤ (N:ℝ)-(i:ℝ) ∧
      |y*mesh N| ≤ p/2 ∧ |y*mesh N| ≤ (1-p)/2 ∧
      gradingC ell p (centralC p)*(1+|y|)^3*mesh N ≤ 1 := by
  have hq := sub_pos.mpr hp1
  have hc : 0 < centralC p := div_pos (lt_min hp hq) (by norm_num)
  have hC : 0 ≤ gradingC ell p (centralC p) := by
    unfold gradingC localPC localQC localUC massLogC klC
    positivity
  have hshift := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const hc
  have hgrade := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (8*gradingC ell p (centralC p)))
  have hg := hgrade.eventually_lt_const (show (8*gradingC ell p (centralC p))*0 < 1 by simp)
  filter_upwards [eventually_ge_atTop (1:ℕ),hshift,hg] with N hN hS hG
  intro i y hiy hR
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnp : 0 < (N:ℝ) := by linarith
  have hs := (central_shift_bound hnp hR).trans hS.le
  have hcp : centralC p ≤ p/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hcq : centralC p ≤ (1-p)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨hlo,hup⟩ := abs_le.mp hs
  have hLo : centralC p ≤ (i:ℝ)/N := by linarith
  have hHi : (i:ℝ)/N ≤ 1-centralC p := by linarith
  have hi' : 0 < (i:ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ hnp).mp (hc.trans_le hLo)
  have hiN' : (i:ℝ)<N := (div_lt_one hnp).mp (hHi.trans_lt (by linarith))
  have hLow := (le_div_iff₀ hnp).mp hLo
  have hHigh := (div_le_iff₀ hnp).mp hHi
  exact ⟨by exact_mod_cast hi',by exact_mod_cast hiN',hLow,by nlinarith,hs.trans hcp,
    hs.trans hcq,(central_grading_bound hN' hC hR).trans (by simpa using hG.le)⟩

#print axioms eventually_central_conditions
end PoweredBinomialRatios
