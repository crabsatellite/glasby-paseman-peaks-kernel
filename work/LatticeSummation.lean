import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped SchwartzMap FourierTransform
open MeasureTheory
namespace PoweredBinomialRatios

lemma summable_int_abs_inv_pow {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℤ => |(n:ℝ)|⁻¹^k) := by
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have h := Real.summable_abs_int_rpow hk'
  refine h.congr fun n => ?_
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, inv_pow]

/-- A translated Poisson bound from a uniform bound on every nonzero
Fourier mode. No positivity or parity assumption on the Schwartz function. -/
theorem lattice_error_of_mode_bound (f : 𝓢(ℝ, ℂ)) (x : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {k : ℕ} (hk : 1 < k)
    (hmode : ∀ n : ℤ, n ≠ 0 → ‖𝓕 f (n:ℝ)‖ ≤ M*|(n:ℝ)|⁻¹^k) :
    ‖(∑' n : ℤ, f (x+n))-𝓕 f 0‖ ≤ M * ∑' n : ℤ, |(n:ℝ)|⁻¹^k := by
  let term := fun n : ℤ => 𝓕 f (n:ℝ)*fourier n (x : UnitAddCircle)
  let rem := fun n : ℤ => if n=0 then 0 else term n
  have ht0 : term 0 = 𝓕 f 0 := by simp [term]
  have hnorm (n : ℤ) : ‖rem n‖ ≤ M*|(n:ℝ)|⁻¹^k := by
    by_cases h : n=0
    · simp only [rem,h,if_true,norm_zero]
      positivity
    · simp only [rem,h,if_false,term,norm_mul,fourier_apply,Circle.norm_coe,mul_one]
      exact hmode n h
  have hs := (summable_int_abs_inv_pow hk).mul_left M
  have hr : Summable rem := Summable.of_norm_bounded hs hnorm
  have hr_norm : Summable (fun n => ‖rem n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hs
  have hs0 : Summable (fun n : ℤ => if n=0 then term 0 else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp at hn
    simp [hn]
  have hrec : (∑' n, term n) = (∑' n, rem n) + term 0 := by
    have h : term = fun n => rem n + (if n=0 then term 0 else 0) := by
      funext n
      by_cases hn : n=0
      · subst n; simp [rem]
      · simp [rem,hn]
    have hslot : (∑' n : ℤ, if n=0 then term 0 else 0) = term 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; exact if_neg hn
    rw [h,hr.tsum_add hs0,hslot]
    simp [rem]
  rw [SchwartzMap.tsum_eq_tsum_fourier, hrec, ht0,add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm hr_norm).trans
    ((Summable.tsum_le_tsum hnorm hr_norm hs).trans_eq (by rw [tsum_mul_left]))

#print axioms lattice_error_of_mode_bound
end PoweredBinomialRatios

open scoped SchwartzMap FourierTransform
open MeasureTheory
namespace PoweredBinomialRatios

theorem fourier_dilation (f : ℝ → ℂ) {h : ℝ} (hh : 0 < h) (w : ℝ) :
    𝓕 (fun x => f (h*x)) w = (h⁻¹:ℝ) • (𝓕 f (w/h)) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
    ← abs_of_pos (inv_pos.mpr hh), ← Measure.integral_comp_mul_left]
  apply integral_congr_ae
  filter_upwards with x
  have he : -2*Real.pi*x*w = -2*Real.pi*(h*x)*(w/h) := by
    field_simp [hh.ne']
  rw [he]

lemma fourier_schwartz_nonzero_bound (f : 𝓢(ℝ,ℂ)) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ‖𝓕 f x‖ ≤ SchwartzMap.seminorm ℂ k 0 (𝓕 f)*|x|⁻¹^k := by
  have h := SchwartzMap.le_seminorm' ℂ k 0 (𝓕 f) x
  rw [iteratedDeriv_zero] at h
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (abs_pos.mpr hx) k)).mpr (by simpa only [mul_comm] using h)

#print axioms fourier_dilation
#print axioms fourier_schwartz_nonzero_bound
end PoweredBinomialRatios

open scoped SchwartzMap FourierTransform
open MeasureTheory
namespace PoweredBinomialRatios

/-- Uniform translated lattice error for every power k>1. The caller only
provides the literal scaled Schwartz map, not any bound on Fourier modes. -/
theorem lattice_scaled_schwartz (f g : 𝓢(ℝ,ℂ)) {h : ℝ} (hh : 0 < h)
    (hg : ∀ x : ℝ, g x = f (h*x)) (x : ℝ) {k : ℕ} (hk : 1 < k) :
    ‖(h:ℂ)*(∑' n : ℤ, f (h*(x+n)))-𝓕 f 0‖ ≤
      ((SchwartzMap.seminorm ℂ k 0 (𝓕 f))*∑' n : ℤ, |(n:ℝ)|⁻¹^k)*h^k := by
  let D := SchwartzMap.seminorm ℂ k 0 (𝓕 f)
  have hD : 0 ≤ D := apply_nonneg _ _
  have hf : ∀ w : ℝ, 𝓕 g w = (h⁻¹:ℝ) • (𝓕 f (w/h)) := by
    intro w
    have he : (g : ℝ → ℂ) = fun x => f (h*x) := funext hg
    change 𝓕 (g : ℝ → ℂ) w = _
    rw [he]
    exact fourier_dilation f hh w
  let M := h⁻¹*D*h^k
  have hm : ∀ n : ℤ, n ≠ 0 → ‖𝓕 g (n:ℝ)‖ ≤ M*|(n:ℝ)|⁻¹^k := by
    intro n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    have ha := fourier_schwartz_nonzero_bound f k (div_ne_zero hn' hh.ne')
    rw [hf,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
    refine (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hh.le)).trans_eq ?_
    rw [abs_div, abs_of_pos hh, inv_div, div_eq_mul_inv,mul_pow]
    dsimp [M,D]
    ring
  have hb := lattice_error_of_mode_bound g x (show 0 ≤ M by dsimp [M]; positivity) hk hm
  simp_rw [hg] at hb
  rw [hf,zero_div] at hb
  have hnorm : ‖(h:ℂ)*(∑' n : ℤ, f (h*(x+n)))-𝓕 f 0‖ =
      h*‖(∑' n : ℤ, f (h*(x+n)))-(h⁻¹:ℝ) • (𝓕 f 0)‖ := by
    rw [show (h:ℂ)*(∑' n : ℤ, f (h*(x+n)))-𝓕 f 0 =
        (h:ℂ)*((∑' n : ℤ, f (h*(x+n)))-(h⁻¹:ℝ) • (𝓕 f 0)) by
      rw [mul_sub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hh.ne',
        Complex.ofReal_one,one_mul], norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left hb hh.le).trans_eq ?_
  dsimp [M,D]
  field_simp [hh.ne']

#print axioms lattice_scaled_schwartz
end PoweredBinomialRatios

open scoped SchwartzMap FourierTransform
open MeasureTheory
namespace PoweredBinomialRatios

theorem lattice_schwartz_integral_error (f : 𝓢(ℝ,ℂ)) {h : ℝ} (hh : 0 < h)
    (x : ℝ) {k : ℕ} (hk : 1 < k) :
    ‖(h:ℂ)*(∑' n : ℤ, f (h*(x+n)))-(∫ y : ℝ, f y)‖ ≤
      ((SchwartzMap.seminorm ℂ k 0 (𝓕 f))*∑' n : ℤ, |(n:ℝ)|⁻¹^k)*h^k := by
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 h hh.ne')
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have hg (x : ℝ) : g x = f (h*x) := by
    simp [g,A,mul_comm]
  have hzero : 𝓕 f 0 = ∫ y : ℝ, f y := by
    change 𝓕 (f : ℝ → ℂ) 0 = _
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp
  rw [← hzero]
  exact lattice_scaled_schwartz f g hh hg x hk

#print axioms lattice_schwartz_integral_error
end PoweredBinomialRatios
