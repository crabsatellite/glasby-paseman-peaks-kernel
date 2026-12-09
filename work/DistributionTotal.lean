import DistributionSumTools

open Set Filter Finset MeasureTheory
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def normalizedTotal (ell a : ℝ) (n : ℕ) :=
  mesh n*(∑ r ∈ Finset.range (n+1),profile ell a n r)

lemma eventual_profile_tails {a ell l u : ℝ} (ha : 0<a) (hell : 0<ell)
    (hl : 0<l) (hlρ : l<peakRho a) (hρu : peakRho a<u) (hu : u<binomP a) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ n, radius n < |peakZ a n r| →
      profile ell a n r ≤ 1/(n:ℝ)^2 := by
  let ε := min (peakRho a-l) (u-peakRho a)
  have hε : 0<ε := lt_min (sub_pos.mpr hlρ) (sub_pos.mpr hρu)
  have hLog : 0<Real.log (1+a) := Real.log_pos (by linarith)
  let b := min (ell*ε^2/2) (ell*ε*Real.log (1+a)/2)
  have hb : 0<b := lt_min (by positivity) (by positivity)
  let M := (2:ℝ)^(ell+1)/peakA ell a (peakRho a)
  have hA := peak_A_pos hell ha (peakRho_pos ha) (peakRho_lt_p ha)
  obtain ⟨C,hC,hE⟩ := gaussian_profile_envelope hell ha hl (hlρ.trans hρu).le hu
  filter_upwards [eventually_ge_atTop (1:ℕ),hE, gaussian_window_sup_tail (b := 2*ell) (by positivity) C hC,
    exponential_any_polynomial hb (ell+7/2) M] with n hn he htail hExp
  intro r hr hz
  by_cases ht : (r:ℝ)/n ∈ Icc l u
  · have h := (he r ht).2.trans (htail (peakZ a n r) hz)
    simpa only [neg_mul] using h
  · have hsep : ε ≤ |(r:ℝ)/n-peakRho a| := by
      by_contra! h
      obtain ⟨hL,hU⟩ := abs_lt.mp h
      apply ht
      exact ⟨by linarith [show ε≤peakRho a-l from min_le_left _ _],
        by linarith [show ε≤u-peakRho a from min_le_right _ _]⟩
    have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have h := (global_profile_exponential ha hell hε (show 0<n by omega) hr hsep).2
    refine h.trans ((le_div_iff₀ (sq_pos_of_pos hN)).mpr ?_)
    change M*(n:ℝ)^(ell+3/2)*Real.exp (-b*(n:ℝ))*(n:ℝ)^2≤1
    rw [show ell+7/2=(ell+3/2)+(2:ℕ) by norm_num; ring,Real.rpow_add hN,Real.rpow_natCast] at hExp
    exact le_of_eq_of_le (by ring) hExp

theorem normalized_total_limit {a ell : ℝ} (ha : 0<a) (hell : 0<ell) :
    Tendsto (normalizedTotal ell a) atTop (𝓝 (Real.sqrt (2*Real.pi*peakSigma2 ell a))) := by
  let p := peakRho a
  let σ := peakSigma2 ell a
  let b := 1/(2*σ)
  let l := p/2
  let u := (p+binomP a)/2
  have hp : 0<p := peakRho_pos ha
  have hpp : p<binomP a := peakRho_lt_p ha
  have hp1 := hpp.trans (binomP_lt_one ha)
  have hσ : 0<σ := peakSigma2_pos ha hell
  have hb : 0<b := by dsimp [b]; positivity
  have hl : 0<l := by dsimp [l]; positivity
  have hlp : l<p := by dsimp [l]; linarith
  have hpu : p<u := by dsimp [u]; linarith
  have hu : u<binomP a := by dsimp [u]; linarith
  obtain ⟨C,hC,hC'⟩ := central_profile_weighted ha hell hl ⟨hlp.le,hpu.le⟩ hu
  obtain ⟨K,hK,hK'⟩ := central_Gaussian_abs_sum_bound hb p hp hp1 3
  obtain ⟨D,hD,hD'⟩ := gaussian_window_integral_error hb 1 p hp hp1
  let W := fun n => centralIndices p n
  let T := fun n : ℕ => mesh n*(∑ i ∈ W n, peakGaussian ell a (peakZ a n i))
  have hGauss (z : ℝ) : peakGaussian ell a z=polynomialGaussian b 1 z := by
    unfold peakGaussian polynomialGaussian
    simp only [Polynomial.eval_one,one_mul]
    dsimp [b,σ]
    congr 1
    ring
  have hInt : (∫ z : ℝ,polynomialGaussian b 1 z)=Real.sqrt (2*Real.pi*σ) := by
    unfold polynomialGaussian
    simp only [Polynomial.eval_one,one_mul]
    rw [integral_gaussian]
    congr 1
    dsimp [b]
    simp only [div_div_eq_mul_div,div_one]
    ring
  have hD'' : ∀ᶠ n : ℕ in atTop, |T n-Real.sqrt (2*Real.pi*σ)|≤D/(n:ℝ)^2 := by
    filter_upwards [hD'] with n hn
    unfold T W centralIndices
    simp_rw [hGauss]
    rwa [hInt] at hn
  have hsmall : ∀ᶠ n : ℕ in atTop,
      |normalizedTotal ell a n-Real.sqrt (2*Real.pi*σ)| ≤
        (3+C*K)*mesh n+(D:ℝ)/(n:ℝ)^2 := by
    have hInterior (ε : ℝ) (hε : 0<ε) :
        ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, |peakZ a n r|≤radius n → |(r:ℝ)/n-p|<ε := by
      have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/15)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const hε
      filter_upwards [eventually_ge_atTop (1:ℕ),hlim] with n hn hLim
      intro r hr
      have hN : 0<n := by omega
      have H := centeredPoint_relation (p := p) hN (r:ℤ)
      push_cast at H
      change (r:ℝ)/n=p+peakZ a n r*mesh n at H
      rw [H,add_sub_cancel_left]
      exact (central_shift_bound (by exact_mod_cast hN) hr).trans_lt hLim
    let ε := min (p-l) (u-p)
    have hε : 0<ε := lt_min (sub_pos.mpr hlp) (sub_pos.mpr hpu)
    filter_upwards [eventually_ge_atTop (1:ℕ), hC',hK',hD'',
      eventual_profile_tails ha hell hl hlp hpu hu,hInterior ε hε] with n hn hC_n hK_n hD_n hTail hIn
    have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    let e := mesh n
    have he : 0<e := mesh_pos hn'
    let U := (Finset.range (n+1)).filter (fun r : ℕ => radius n< |peakZ a n r|)
    have hSplit : ∑ r ∈ Finset.range (n+1), profile ell a n r =
        (∑ r ∈ W n, profile ell a n r)+(∑ r ∈ U,profile ell a n r) := by
      simpa only [W,centralIndices,U,peakZ,not_le] using
        (Finset.sum_filter_add_sum_filter_not (s := Finset.range (n+1))
          (p := fun r : ℕ => |centeredPoint p n r|≤radius n) (profile ell a n)).symm
    have hOut0 : 0≤e*(∑ r ∈ U, profile ell a n r) := by
      apply mul_nonneg he.le (Finset.sum_nonneg fun i hi => ?_)
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      exact div_nonneg (ratio_pos hell ha hi').le (by rw [← scaledPeakLead_log ha hell hn']; positivity)
    have hOut : e*(∑ r ∈ U, profile ell a n r)≤2*e := by
      have hc : (U.card:ℝ)≤(n:ℝ)+1 := by
        have h := Finset.card_le_card (Finset.filter_subset (s := Finset.range (n+1))
          (fun r : ℕ => radius n< |peakZ a n r|))
        rw [Finset.card_range] at h
        exact_mod_cast h
      have h := Finset.sum_le_sum (s := U) (g := fun _ => 1/(n:ℝ)^2) fun i hi =>
        hTail i (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
          (Finset.mem_filter.mp hi).2
      simp only [Finset.sum_const,nsmul_eq_mul] at h
      rw [mul_comm (2:ℝ) e]
      apply mul_le_mul_of_nonneg_left _ he.le
      refine h.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
      rw [mul_one_div]
      apply (div_le_iff₀ (sq_pos_of_pos hn')).mpr
      nlinarith
    have hCtr : |e*(∑ r ∈ W n, profile ell a n r)-T n|≤C*K*e := by
      dsimp [T]
      rw [← mul_sub,abs_mul,abs_of_pos he,← Finset.sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) he.le).trans ?_
      have hterm (i : ℕ) (hi : i ∈ W n) :
        |profile ell a n i-peakGaussian ell a (peakZ a n i)| ≤
          C*e*((1+|peakZ a n i|^3)*peakGaussian ell a (peakZ a n i)) := by
        have hz : |peakZ a n i|≤radius n := (Finset.mem_filter.mp hi).2
        obtain ⟨htl,htu⟩ := abs_lt.mp (hIn i hz)
        have ht : (i:ℝ)/n ∈ Icc l u := ⟨by linarith [show ε≤p-l from min_le_left _ _],
          by linarith [show ε≤u-p from min_le_right _ _]⟩
        exact (hC_n i ht hz).trans_eq (by ring)
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) he.le).trans ?_
      rw [← Finset.mul_sum]
      have h' : e*(∑ i ∈ W n, (1+|peakZ a n i|^3)*peakGaussian ell a (peakZ a n i))≤K := by
        simp_rw [show ∀ z : ℝ, peakGaussian ell a z=Real.exp (-b*z^2) by intro z; unfold peakGaussian; dsimp [b,σ]; congr 1; ring]
        exact hK_n
      linear_combination (norm := (ring_nf; norm_num)) C*e*h'
    have hZ : normalizedTotal ell a n-Real.sqrt (2*Real.pi*σ) =
        (e*(∑ r ∈ W n,profile ell a n r)-T n)+(T n-Real.sqrt (2*Real.pi*σ))+
          e*(∑ r ∈ U,profile ell a n r) := by unfold normalizedTotal; rw [hSplit]; dsimp [e]; ring
    rw [hZ]
    have H := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hCtr hD_n))
      (show |e*(∑ r ∈ U,profile ell a n r)|≤2*e by rwa [abs_of_nonneg hOut0]))
    calc
      _ ≤ C*K*e+D/(n:ℝ)^2+2*e := H
      _ ≤ _ := by dsimp [e]; linarith
  have hmesh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hInv := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).pow 2
  have hErr := ((hmesh.const_mul (3+C*K)).add (hInv.const_mul D))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun n : ℕ => (3+C*K)*mesh n+D/(n:ℝ)^2) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · simpa [Real.dist_eq] using hsmall
  · simpa [mesh,div_eq_mul_inv,mul_assoc] using hErr

#print axioms normalized_total_limit
end PoweredBinomialRatios
