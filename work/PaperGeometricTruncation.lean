import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
namespace PoweredBinomialRatios

/-- Manuscript lines 190–202: at the specified logarithmic truncation,
the geometric tail and all moments up to the given order have a
simultaneous O(n^-3) bound, uniform for q ≤ q₀ < 1. -/
theorem paper_geometric_log_tail (q₀ : ℝ) (hq₀ : 0 < q₀) (hq₁ : q₀ < 1) (K : ℕ) :
    ∃ L C : ℝ, 0 < L ∧ 0 ≤ C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ q : ℝ, 0 ≤ q → q ≤ q₀ →
      ∀ k : ℕ, k ≤ K →
        (∑' j : ℕ, if L*Real.log (n:ℝ) < (j:ℝ) then (j:ℝ)^k*q^j else 0) ≤ C/(n:ℝ)^3 := by
  let ρ := (1+q₀)/2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρ₁ : ρ < 1 := by dsimp [ρ]; linarith
  have hqρ : q₀ < ρ := by dsimp [ρ]; linarith
  let r := q₀/ρ
  have hr₀ : 0 ≤ r := div_nonneg hq₀.le hρ.le
  have hr₁ : r < 1 := (div_lt_one hρ).mpr hqρ
  let L := 3/(-Real.log ρ)
  have hlog : Real.log ρ < 0 := Real.log_neg hρ hρ₁
  have hL : 0 < L := div_pos (by norm_num) (by linarith)
  let f := fun j : ℕ => (j:ℝ)^K*r^j
  have hf : Summable f :=
    summable_pow_mul_geometric_of_norm_lt_one K (by simpa [Real.norm_eq_abs,abs_of_nonneg hr₀] using hr₁)
  refine ⟨L, ∑' j, f j, hL, tsum_nonneg (fun j => by dsimp [f]; positivity),?_⟩
  intro n hn q hq hq' k hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0:ℝ) < n := by linarith
  have hLogN : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have hρN : ρ ^ (L*Real.log (n:ℝ)) = 1/(n:ℝ)^3 := by
    rw [← Real.rpow_natCast (n:ℝ) 3, one_div, ← Real.rpow_neg hN.le,
      Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hN]
    push_cast
    congr 1
    dsimp [L]
    field_simp [hlog.ne]
  let z := fun j : ℕ => if L*Real.log (n:ℝ) < (j:ℝ) then (j:ℝ)^k*q^j else 0
  let F := fun j : ℕ => f j/(n:ℝ)^3
  have hF : Summable F := hf.div_const _
  have hz (j : ℕ) : 0 ≤ z j ∧ z j ≤ F j := by
    dsimp [z]
    split_ifs with h
    · have hj : (1:ℝ) ≤ j := by
        by_contra! hh
        have : j = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hh)
        subst j
        simp at h
        exact not_lt_of_ge (mul_nonneg hL.le hLogN) h
      have hgeom : ρ^j ≤ 1/(n:ℝ)^3 := by
        rw [← Real.rpow_natCast, ← hρN]
        exact Real.rpow_le_rpow_of_exponent_ge hρ hρ₁.le h.le
      refine ⟨by positivity,?_⟩
      calc
        _ ≤ (j:ℝ)^K*q₀^j := mul_le_mul (pow_le_pow_right₀ hj hk)
          (pow_le_pow_left₀ hq hq' _) (by positivity) (by positivity)
        _ = f j*ρ^j := by
          rw [show q₀=r*ρ by dsimp [r]; field_simp, mul_pow]
          rw [show (j:ℝ)^K*(r^j*ρ^j) = f j*ρ^j by dsimp [f]; ring]
        _ ≤ F j := by
          dsimp [F]; rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hgeom (by dsimp [f]; positivity)
    · exact ⟨le_rfl,by dsimp [F,f]; positivity⟩
  have hSummable : Summable z := Summable.of_nonneg_of_le (fun j => (hz j).1) (fun j => (hz j).2) hF
  change ∑' j, z j ≤ _
  exact (hSummable.tsum_le_tsum (fun j => (hz j).2) hF).trans_eq tsum_div_const

end PoweredBinomialRatios
#print axioms PoweredBinomialRatios.paper_geometric_log_tail
