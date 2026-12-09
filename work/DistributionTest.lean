import LatticeContinuous
import DistributionTestTail
import DistributionLaw

open Set Filter Finset MeasureTheory
open scoped Topology
namespace PoweredBinomialRatios

theorem eventually_peak_window_compact {a l u : ℝ} (hl : l<peakRho a) (hu : peakRho a<u) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, |peakZ a n i|≤radius n → (i:ℝ)/n ∈ Icc l u := by
  let ε := min (peakRho a-l) (u-peakRho a)
  have hε : 0<ε := lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const hε
  filter_upwards [eventually_ge_atTop (1:ℕ),hlim] with n hn hLim
  intro i hi
  have hN : 0<n := by omega
  have H := centeredPoint_relation (p := peakRho a) hN (i:ℤ)
  push_cast at H
  change (i:ℝ)/n=peakRho a+peakZ a n i*mesh n at H
  obtain ⟨hL,hU⟩ := abs_lt.mp ((central_shift_bound (by exact_mod_cast hN) hi).trans_lt hLim)
  exact ⟨by linarith [show ε≤peakRho a-l from min_le_left _ _],
    by linarith [show ε≤u-peakRho a from min_le_right _ _]⟩

noncomputable def normalizedTest (ell a : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  mesh n*(∑ i ∈ Finset.range (n+1),f (peakZ a n i)*profile ell a n i)

theorem normalized_test_limit {a ell M : ℝ} (ha : 0<a) (hell : 0<ell)
    (hM : 0≤M) (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hF : ∀ z, |f z|≤M*(1+|z|^k)) :
    Tendsto (normalizedTest ell a f) atTop (𝓝 (∫ z, f z*peakGaussian ell a z)) := by
  let p := peakRho a
  let b := 1/(2*peakSigma2 ell a)
  let l := p/2
  let u := (p+binomP a)/2
  have hp : 0<p := peakRho_pos ha
  have hpp : p<binomP a := peakRho_lt_p ha
  have hp1 := hpp.trans (binomP_lt_one ha)
  have hσ := peakSigma2_pos ha hell
  have hb : 0<b := by dsimp [b]; positivity
  have hl : 0<l := by dsimp [l]; positivity
  have hlp : l<p := by dsimp [l]; linarith
  have hpu : p<u := by dsimp [u]; linarith
  have hu : u<binomP a := by dsimp [u]; linarith
  have hG (z : ℝ) : peakGaussian ell a z = Real.exp (-b*z^2) := by
    unfold peakGaussian
    congr 1
    dsimp [b]
    ring
  let S (n : ℕ) := mesh n*(∑ i ∈ centralIndices p n,
    f (peakZ a n i)*peakGaussian ell a (peakZ a n i))
  have hS : Tendsto S atTop (𝓝 (∫ z,f z*peakGaussian ell a z)) := by
    apply central_lattice_continuous_limit hb hM hp hp1 k
    · simp_rw [hG]
      exact hf.mul (by fun_prop)
    · intro z
      rw [abs_mul,hG,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hF z) (Real.exp_pos _).le
  obtain ⟨C,hC,hC'⟩ := central_profile_weighted ha hell hl ⟨hlp.le,hpu.le⟩ hu
  obtain ⟨K,hK,hK'⟩ := central_Gaussian_abs_sum_bound hb p hp hp1 (k+3)
  have hEvt : ∀ᶠ n in atTop, |normalizedTest ell a f n-S n| ≤ (4*M*C*K+4*M)*mesh n := by
    filter_upwards [eventually_ge_atTop (1:ℕ),hC',hK',
      profile_weighted_tail ha hell hM k 0 hF,eventually_peak_window_compact hlp hpu] with n hn hC_n hK_n hT_n hIn
    let e := mesh n
    let W := centralIndices p n
    let U := (Finset.range (n+1)).filter (fun i : ℕ => radius n < |peakZ a n i|)
    have he := mesh_pos (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))
    have hSplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range (n+1))
      (p := fun r : ℕ => |peakZ a n r|≤radius n) (fun i => f (peakZ a n i)*profile ell a n i)
    simp only [not_le] at hSplit
    change (∑ i ∈ W, _)+(∑ i ∈ U, _) = _ at hSplit
    have heq : normalizedTest ell a f n-S n =
        e*(∑ i ∈ W, f (peakZ a n i)*(profile ell a n i-peakGaussian ell a (peakZ a n i)))+
        e*(∑ i ∈ U, f (peakZ a n i)*profile ell a n i) := by
      unfold normalizedTest S
      rw [← hSplit]
      simp_rw [mul_sub,Finset.sum_sub_distrib]
      dsimp [e]
      ring
    have hTerm (i : ℕ) (hi : i ∈ W) :
        |f (peakZ a n i)*(profile ell a n i-peakGaussian ell a (peakZ a n i))|≤
          4*M*C*e*((1+|peakZ a n i|^(k+3))*Real.exp (-b*(peakZ a n i)^2)) := by
      let z := peakZ a n i
      have hz : |z|≤radius n := (Finset.mem_filter.mp hi).2
      have hC₁ := hC_n i (hIn i hz) hz
      have hPoly : (1+|z|^k)*(1+|z|^3)≤4*(1+|z|^(k+3)) := by
        have h₀ : ∀ j ≤ k+3, |z|^j ≤ 1+|z|^(k+3) := by
          intro j hj
          by_cases hw : |z|≤1
          · exact ((pow_le_pow_left₀ (abs_nonneg z) hw j).trans_eq (one_pow j)).trans
              (le_add_of_nonneg_right (pow_nonneg (abs_nonneg z) _))
          · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hw)) hj).trans
              (le_add_of_nonneg_left zero_le_one)
        rw [add_mul,mul_add,one_mul,pow_add] 
        have h₁ := h₀ k (by omega)
        have h₂ := h₀ 3 (by omega)
        rw [pow_add] at h₁ h₂
        linarith [mul_nonneg (pow_nonneg (abs_nonneg z) k) (pow_nonneg (abs_nonneg z) 3)]
      rw [abs_mul]
      refine (mul_le_mul (hF z) hC₁ (abs_nonneg _) (by positivity)).trans ?_
      rw [hG]
      have H := mul_le_mul_of_nonneg_left hPoly (show 0≤ M*C*e*Real.exp (-b*z^2) by positivity)
      change M*(1+|z|^k)*(C*(1+|z|^3)*e*Real.exp (-b*z^2)) ≤ 4*M*C*e*((1+|z|^(k+3))*Real.exp (-b*z^2))
      linear_combination (norm := (ring_nf; norm_num)) H
    have hCtr : |e*(∑ i ∈ W, f (peakZ a n i)*(profile ell a n i-peakGaussian ell a (peakZ a n i)))|
        ≤ 4*M*C*K*e := by
      rw [abs_mul,abs_of_pos he]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) he.le).trans ?_
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hTerm) he.le).trans ?_
      rw [← Finset.mul_sum]
      have hKn : e*(∑ i ∈ W, (1+|peakZ a n i|^(k+3))*Real.exp (-b*(peakZ a n i)^2))≤K := hK_n
      change e*(4*M*C*e*(∑ i ∈ W, (1+|peakZ a n i|^(k+3))*Real.exp (-b*(peakZ a n i)^2)))≤_
      linear_combination (norm := (ring_nf; norm_num)) (4*M*C*e)*hKn
    have hOut : |e*(∑ i ∈ U, f (peakZ a n i)*profile ell a n i)|≤4*M*e := by
      rw [abs_mul,abs_of_pos he,mul_comm (4*M) e]
      exact mul_le_mul_of_nonneg_left (by simpa only [pow_zero,div_one] using hT_n) he.le
    rw [heq]
    exact ((abs_add_le _ _).trans (add_le_add hCtr hOut)).trans_eq (by dsimp [e]; ring)
  have hmesh : Tendsto (fun n : ℕ => mesh n) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hS.congr_dist
  refine squeeze_zero' (g := fun n : ℕ => (4*M*C*K+4*M)*mesh n)
    (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [hEvt] with n hn
    rw [Real.dist_eq,abs_sub_comm]
    exact hn
  · simpa only [mul_zero] using hmesh.const_mul (4*M*C*K+4*M)

#print axioms normalized_test_limit
end PoweredBinomialRatios
