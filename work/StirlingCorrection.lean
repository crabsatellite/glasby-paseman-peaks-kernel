import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PoweredBinomialRatios

lemma stirling_diff_lower (m : ℕ) :
    1 / (3*(2*(m+1:ℕ)+1 : ℝ)^2) ≤
      Real.log (Stirling.stirlingSeq (m+1)) - Real.log (Stirling.stirlingSeq (m+2)) := by
  have h := Stirling.log_stirlingSeq_diff_hasSum m
  have h₀ := h.summable.sum_le_tsum (s := {0}) (fun k _ => by positivity)
  rw [h.tsum_eq] at h₀
  simp only [Finset.sum_singleton, Nat.zero_add, Nat.cast_one, pow_one] at h₀
  convert h₀ using 1
  push_cast
  have hc : (0:ℝ) < 2*((m:ℝ)+1)+1 := by positivity
  field_simp [hc.ne']; ring

theorem stirling_step_correction (m : ℕ) :
    0 ≤ 1/(12*((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ)) -
      (Real.log (Stirling.stirlingSeq (m+1)) - Real.log (Stirling.stirlingSeq (m+2))) ∧
    1/(12*((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ)) -
      (Real.log (Stirling.stirlingSeq (m+1)) - Real.log (Stirling.stirlingSeq (m+2))) ≤
      1/(48*((m+1:ℕ):ℝ)^4) := by
  have hu := Stirling.log_stirlingSeq_diff_le (m+1)
  have hl := stirling_diff_lower m
  constructor
  · exact sub_nonneg.mpr (by push_cast at hu ⊢; simpa only [show m+1+1=m+2 by omega, show (m:ℝ)+1+1=(m:ℝ)+2 by ring] using hu)
  refine (sub_le_sub_left hl _).trans ?_
  push_cast
  rw [show (m:ℝ)+2 = (m:ℝ)+1+1 by ring]
  let x := (m:ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  change 1/(12*x*(x+1))-1/(3*(2*x+1)^2) ≤ 1/(48*x^4)
  have he : 1/(12*x*(x+1))-1/(3*(2*x+1)^2) =
      1/(12*x*(x+1)*(2*x+1)^2) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : 4*x^2 ≤ (2*x+1)^2 := by nlinarith
  have h2 : x^2 ≤ x*(x+1) := by nlinarith
  calc
    48*x^4 = 12*x^2*(4*x^2) := by ring
    _ ≤ (12*(x*(x+1)))*(2*x+1)^2 :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    _ = _ := by ring

#print axioms stirling_step_correction
end PoweredBinomialRatios

open Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def stirlingGap (m : ℕ) : ℝ :=
  1/(12*((m+1:ℕ):ℝ)) -
    (Real.log (Stirling.stirlingSeq (m+1)) - Real.log (Real.sqrt Real.pi))

lemma stirlingGap_step (m : ℕ) :
    0 ≤ stirlingGap m-stirlingGap (m+1) ∧
      stirlingGap m-stirlingGap (m+1) ≤ 1/(48*((m+1:ℕ):ℝ)^4) := by
  have he : stirlingGap m-stirlingGap (m+1) =
      1/(12*((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ)) -
        (Real.log (Stirling.stirlingSeq (m+1)) - Real.log (Stirling.stirlingSeq (m+2))) := by
    unfold stirlingGap
    push_cast
    rw [show m+1+1=m+2 by omega, show (m:ℝ)+1+1=(m:ℝ)+2 by ring]
    have h₁ : (0:ℝ) < (m:ℝ)+1 := by positivity
    have h₂ : (0:ℝ) < (m:ℝ)+2 := by positivity
    field_simp [h₁.ne',h₂.ne']
    ring
  rw [he]
  exact stirling_step_correction m

lemma stirling_majorant_step (m : ℕ) :
    1/(48*((m+1:ℕ):ℝ)^4) ≤
      1/(12*((m+1:ℕ):ℝ)^3)-1/(12*((m+2:ℕ):ℝ)^3) := by
  push_cast
  rw [show (m:ℝ)+2=(m:ℝ)+1+1 by ring]
  set x : ℝ := (m:ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : 0 < x+1 := by linarith
  have h1 : 1 ≤ x := by dsimp [x]; linarith [show 0 ≤ (m:ℝ) by positivity]
  have h2 : 0 ≤ (x-1)*(x^2+1) := mul_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ (x-1)*x := mul_nonneg (by linarith) hx.le
  have hp : (x+1)^3 ≤ 4*x*(3*x^2+3*x+1) := by nlinarith
  have he : 1/(12*x^3)-1/(12*(x+1)^3) =
      (3*x^2+3*x+1)/(12*x^3*(x+1)^3) := by
    field_simp [hx.ne',hx'.ne']
    ring
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    1*(12*x^3*(x+1)^3) = (12*x^3)*((x+1)^3) := by ring
    _ ≤ (12*x^3)*(4*x*(3*x^2+3*x+1)) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

#print axioms stirlingGap_step
#print axioms stirling_majorant_step
end PoweredBinomialRatios

open Filter
open scoped Topology
namespace PoweredBinomialRatios

/-- A global cubic remainder for logarithmic Stirling, sufficient for the
manuscript's relative order-N⁻² denominator expansion. -/
theorem stirlingGap_cubic (m : ℕ) :
    0 ≤ stirlingGap m ∧ stirlingGap m ≤ 1/(12*((m+1:ℕ):ℝ)^3) := by
  let b := fun j : ℕ => 1/(12*((j+1:ℕ):ℝ)^3)
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hs : Tendsto (fun j : ℕ => Real.log (Stirling.stirlingSeq (j+1)))
      atTop (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (Real.sqrt_pos_of_pos Real.pi_pos).ne').tendsto.comp
      (hst.comp ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id))
  have hi := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h₀ : Tendsto stirlingGap atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ)/12)).mul hi).sub (hs.sub (tendsto_const_nhds (x := Real.log (Real.sqrt Real.pi))))
    convert h using 1
    · ext j; unfold stirlingGap; ring
    · norm_num
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1:ℝ)/12)).mul (hi.pow 3)
    simpa [b,div_eq_mul_inv, inv_pow, mul_assoc, mul_comm, mul_left_comm] using h
  have hanti : Antitone stirlingGap :=
    antitone_nat_of_succ_le fun j => sub_nonneg.mp (stirlingGap_step j).1
  have hanti' : Antitone (fun j => b j-stirlingGap j) := by
    apply antitone_nat_of_succ_le
    intro j
    have hm := stirling_majorant_step j
    have h := (stirlingGap_step j).2
    change b (j+1)-stirlingGap (j+1) ≤ b j-stirlingGap j
    change _ ≤ b j-b (j+1) at hm
    linarith
  constructor
  · exact le_of_tendsto h₀ (eventually_atTop.mpr ⟨m,fun _ hj => hanti hj⟩)
  · have hlim : Tendsto (fun j => b j-stirlingGap j) atTop (𝓝 0) := by
      simpa using hb.sub h₀
    exact sub_nonneg.mp (le_of_tendsto hlim (eventually_atTop.mpr ⟨m,fun _ hj => hanti' hj⟩))

#print axioms stirlingGap_cubic
end PoweredBinomialRatios
