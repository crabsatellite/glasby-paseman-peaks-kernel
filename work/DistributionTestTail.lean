import DistributionTailPower

open Set Filter Finset
open scoped Topology
namespace PoweredBinomialRatios

theorem peakZ_abs_le_nat {a : ℝ} (ha : 0<a) {n i : ℕ} (hn : 1≤n) (hi : i≤n) :
    |peakZ a n i|≤n := by
  have hp := peakRho_pos ha
  have hp1 := (peakRho_lt_p ha).trans (binomP_lt_one ha)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)≤n := by positivity
  have hi' : (i:ℝ)≤n := by exact_mod_cast hi
  have hρ := mul_le_mul_of_nonneg_left hp1.le hn0
  have hρ₀ := mul_nonneg hn0 hp.le
  have hZ : |(i:ℝ)-(n:ℝ)*peakRho a|≤(n:ℝ) := by
    apply abs_le.mpr
    have hi0 : (0:ℝ) ≤ (i:ℝ) := by positivity
    constructor <;> linarith
  have he := mesh_pos (show (0:ℝ)<n by linarith)
  have he1 : mesh n≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  unfold peakZ centeredPoint
  push_cast
  rw [abs_mul,abs_of_pos he]
  calc
    mesh n * |(i:ℝ)-(n:ℝ)*peakRho a| ≤ mesh n * (n:ℝ) := mul_le_mul_of_nonneg_left hZ he.le
    _ ≤ (n:ℝ) := mul_le_of_le_one_left hn0 he1

theorem profile_weighted_tail {a ell M : ℝ} (ha : 0<a) (hell : 0<ell) (hM : 0≤M)
    (k d : ℕ) {f : ℝ→ℝ} (hf : ∀ x, |f x|≤M*(1+|x|^k)) :
    ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ (Finset.range (n+1)).filter (fun i : ℕ => radius n< |peakZ a n i|),
        f (peakZ a n i)*profile ell a n i| ≤ 4*M/(n:ℝ)^d := by
  let p := peakRho a
  let l := p/2
  let u := (p+binomP a)/2
  have hp : 0<p := peakRho_pos ha
  have hpp : p<binomP a := peakRho_lt_p ha
  have hl : 0<l := by dsimp [l]; positivity
  have hlp : l<p := by dsimp [l]; linarith
  have hpu : p<u := by dsimp [u]; linarith
  have hu : u<binomP a := by dsimp [u]; linarith
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventual_profile_tails_pow ha hell hl hlp hpu hu (k+d+1)] with n hn hT
  let U := (Finset.range (n+1)).filter (fun i : ℕ => radius n< |peakZ a n i|)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hc : (U.card:ℝ)≤2*(n:ℝ) := by
    have H := Finset.card_le_card (Finset.filter_subset (s := Finset.range (n+1))
      (fun i : ℕ => radius n< |peakZ a n i|))
    rw [Finset.card_range] at H
    have H' : (U.card:ℝ)≤(n:ℝ)+1 := by exact_mod_cast H
    linarith
  have hterm (i : ℕ) (hi : i ∈ U) : |f (peakZ a n i)*profile ell a n i| ≤
      (2*M*(n:ℝ)^k)/(n:ℝ)^(k+d+1) := by
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hz := (Finset.mem_filter.mp hi).2
    have hP : 0<profile ell a n i := div_pos (ratio_pos hell ha hi')
      (by rw [← scaledPeakLead_log ha hell hn0]; positivity)
    have hP' := hT i hi' hz
    have hPow := pow_le_pow_left₀ (abs_nonneg _) (peakZ_abs_le_nat ha hn hi') k
    have hOne := one_le_pow₀ hn1 (n := k)
    have hF := (hf (peakZ a n i)).trans (mul_le_mul_of_nonneg_left
      (show 1+|peakZ a n i|^k≤2*(n:ℝ)^k by linarith) hM)
    rw [abs_mul,abs_of_pos hP,div_eq_mul_one_div,show 2*M*(n:ℝ)^k=M*(2*(n:ℝ)^k) by ring]
    exact mul_le_mul hF hP' hP.le (by positivity)
  change |∑ i ∈ U, f (peakZ a n i)*profile ell a n i|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [pow_add,pow_add,pow_one]
  field_simp [hn0.ne']
  ring

#print axioms profile_weighted_tail
end PoweredBinomialRatios
