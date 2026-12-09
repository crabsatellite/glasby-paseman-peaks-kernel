import PeakHalfGrid

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

lemma peakRound_eq_infDist (x : ℝ) :
    peakGridDistance x=Metric.infDist x (Set.range (fun k : ℤ => (k:ℝ))) := by
  apply le_antisymm
  · apply (Metric.le_infDist (Set.range_nonempty _)).mpr
    rintro _ ⟨k,rfl⟩
    rw [Real.dist_eq,abs_sub_comm]
    exact peakRound_min x k
  · have h := Metric.infDist_le_dist_of_mem (x := x) (Set.mem_range_self (f := fun k : ℤ => (k:ℝ)) (peakRound x))
    rw [Real.dist_eq,abs_sub_comm] at h
    exact h

theorem peak_grid_competitor {a ell l u : ℝ} (ha : 0 < a)
    (hl : 0 < l) (hlρ : l < peakRho a) (hρu : peakRho a < u) (hu : u < binomP a) :
    ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, j ≤ n ∧ (j:ℝ)/n ∈ Icc l u ∧
      |(j:ℝ)-peakRho a*(n:ℝ)-peakDelta ell a|=peakGridDistance (peakRho a*(n:ℝ)+peakDelta ell a) ∧
      |(j:ℝ)-peakRho a*(n:ℝ)| ≤ |peakDelta ell a|+1/2 := by
  let ρ := peakRho a
  let δ := peakDelta ell a
  let D := |δ|+1/2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have e : 0 < min (ρ-l) (u-ρ) := lt_min (sub_pos.mpr hlρ) (sub_pos.mpr hρu)
  have hLim := (tendsto_const_div_atTop_nhds_zero_nat D).eventually_lt_const e
  filter_upwards [eventually_ge_atTop (1:ℕ),hLim] with n hn he
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let x := ρ*(n:ℝ)+δ
  let k := peakRound x
  have hk : |(k:ℝ)-ρ*(n:ℝ)| ≤ D := by
    have h := abs_add_le ((k:ℝ)-x) δ
    have he : (k:ℝ)-x+δ=(k:ℝ)-ρ*(n:ℝ) := by dsimp [x]; ring
    rw [he] at h
    exact h.trans ((add_le_add_left (peakRound_half x) _).trans_eq (by dsimp [D]; ring))
  have hi : |(k:ℝ)/n-ρ|≤D/(n:ℝ) := by
    rw [show (k:ℝ)/n-ρ=((k:ℝ)-ρ*(n:ℝ))/n by field_simp,abs_div,abs_of_pos hn']
    exact div_le_div_of_nonneg_right hk hn'.le
  have hkpos : 0 ≤ k := by
    have h₀ : l ≤ (k:ℝ)/n := by
      have H := (abs_le.mp hi).1
      have H' := he.trans_le (min_le_left (ρ-l) (u-ρ))
      linarith
    have h' := (le_div_iff₀ hn').mp (hl.le.trans h₀)
    exact_mod_cast (show (0:ℝ)≤k by simpa only [zero_mul] using h')
  let j := k.toNat
  have hcast : (j:ℤ)=k := Int.toNat_of_nonneg hkpos
  have hcast' : (j:ℝ)=(k:ℝ) := by exact_mod_cast hcast
  have ht : (j:ℝ)/n ∈ Icc l u := by
    rw [hcast']
    have H := abs_le.mp hi
    constructor
    · have H' := he.trans_le (min_le_left (ρ-l) (u-ρ)); linarith [H.1]
    · have H' := he.trans_le (min_le_right (ρ-l) (u-ρ)); linarith [H.2]
  have hj : j≤n := by
    have h := (div_le_one hn').mp (ht.2.trans (hu.trans (binomP_lt_one ha)).le)
    exact_mod_cast h
  refine ⟨j,hj,ht,?_,?_⟩
  · rw [hcast',show (k:ℝ)-ρ*(n:ℝ)-δ=(k:ℝ)-x by dsimp [x];ring]
    rfl
  · rw [hcast']
    exact hk

#print axioms peakRound_eq_infDist
#print axioms peak_grid_competitor
end PoweredBinomialRatios

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def peakLatticeCorrection (ell a n : ℝ) :=
  peakH ell a (peakRho a) +
    ((peakDelta ell a)^2-(peakGridDistance (peakRho a*n+peakDelta ell a))^2)/(2*peakSigma2 ell a)

theorem global_peak_lattice_expansion {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, IsPeak ell a n r →
      ∃ E : ℝ, |E| ≤ C/(n:ℝ)^2 ∧ ratio ell a n r = scaledPeakLead ell a n *
        (1+peakLatticeCorrection ell a n/(n:ℝ)+E) := by
  let ρ := peakRho a
  let l := ρ/2
  let u := (ρ+binomP a)/2
  have hp := peakRho_pos ha
  have hrp := peakRho_lt_p ha
  have hl : 0<l := by dsimp [l,ρ]; linarith
  have hlρ : l<ρ := by dsimp [l,ρ]; linarith
  have hρu : ρ<u := by dsimp [u,ρ]; linarith
  have hu : u<binomP a := by dsimp [u,ρ]; linarith
  obtain ⟨R,hR,hR'⟩ := all_peak_shifts_bounded ha hell
  let T := R+|peakDelta ell a|+1/2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨C,hC,hCorr⟩ := bounded_shift_value ha hell hl ⟨hlρ.le,hρu.le⟩ hu hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hR',hCorr,peak_and_neighbors_local ha hell hl hlρ hρu hu,
    peak_grid_competitor (ell := ell) ha hl hlρ hρu hu] with n hR_n hN hloc hgrid
  intro r hpeak
  obtain ⟨j,hj,htj,hdist,hjs⟩ := hgrid
  have htr := (hloc.2 r hpeak).2.2.1
  have hn : (0:ℝ)<n := by exact_mod_cast hloc.1
  have hs := hR_n r hpeak
  have hRT : R≤T := by dsimp [T]; linarith [abs_nonneg (peakDelta ell a)]
  have hJT : |peakDelta ell a|+1/2≤T := by dsimp [T]; linarith
  obtain ⟨Er,hEr,heqr⟩ := hN r htr (hs.trans hRT)
  obtain ⟨Ej,hEj,heqj⟩ := hN j htj (hjs.trans hJT)
  let s := (r:ℝ)-ρ*(n:ℝ)
  let z := (j:ℝ)-ρ*(n:ℝ)
  let A := scaledPeakLead ell a n
  let L := peakLatticeCorrection ell a n
  have hA : 0<A := by
    change 0<scaledPeakLead ell a n
    rw [← scaledPeakLead_log ha hell hn]
    exact Real.exp_pos _
  have hjCorr : peakValueCorrection ell a z=L := by
    dsimp [peakValueCorrection,L,peakLatticeCorrection]
    have hSq := congrArg (fun y : ℝ => y^2) hdist
    dsimp only at hSq
    rw [sq_abs] at hSq
    change (z-peakDelta ell a)^2 = _ at hSq
    rw [hSq]
  have hLower : L/(n:ℝ)+Ej ≤ peakValueCorrection ell a s/(n:ℝ)+Er := by
    have hh := hpeak.2 j hj
    rw [heqj,heqr] at hh
    change A*(1+peakValueCorrection ell a z/(n:ℝ)+Ej) ≤
      A*(1+peakValueCorrection ell a s/(n:ℝ)+Er) at hh
    rw [hjCorr] at hh
    linarith only [le_of_mul_le_mul_left hh hA]
  have hUpper : peakValueCorrection ell a s ≤ L := by
    have h := peakRound_min (ρ*(n:ℝ)+peakDelta ell a) (r:ℤ)
    push_cast at h
    have h' : peakGridDistance (ρ*(n:ℝ)+peakDelta ell a) ≤ |s-peakDelta ell a| := by
      rw [show s-peakDelta ell a=(r:ℝ)-(ρ*(n:ℝ)+peakDelta ell a) by dsimp [s]; ring]
      exact h
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h' 2
    rw [sq_abs] at hsq
    dsimp [peakValueCorrection,L,peakLatticeCorrection]
    have hpos : 0 ≤ 2*peakSigma2 ell a := by linarith [peakSigma2_pos ha hell]
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hpos
    exact sub_le_sub_left hsq _
  let E := peakValueCorrection ell a s/(n:ℝ)+Er-L/(n:ℝ)
  refine ⟨E,?_,?_⟩
  · apply abs_le.mpr
    dsimp [E]
    exact ⟨by linarith only [hLower,(abs_le.mp hEj).1],
      by linarith only [div_le_div_of_nonneg_right hUpper hn.le,(abs_le.mp hEr).2]⟩
  · change ratio ell a n r = A*(1+L/(n:ℝ)+E)
    rw [heqr]
    dsimp [E,A,s,ρ]
    ring

#print axioms global_peak_lattice_expansion
end PoweredBinomialRatios

open Filter
open scoped Topology
namespace PoweredBinomialRatios

theorem global_peak_leading_expansion {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, IsPeak ell a n r →
      ∃ E : ℝ, |E| ≤ C/(n:ℝ) ∧ ratio ell a n r=scaledPeakLead ell a n*(1+E) := by
  have hσ := peakSigma2_pos ha hell
  obtain ⟨K,hK,h⟩ := global_peak_lattice_expansion ha hell
  let C := |peakH ell a (peakRho a)|+((peakDelta ell a)^2+1/4)/(2*peakSigma2 ell a)+K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),h] with n hn hN
  intro r hr
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by linarith
  obtain ⟨E,hE,hEq⟩ := hN r hr
  refine ⟨peakLatticeCorrection ell a n/(n:ℝ)+E,?_,hEq.trans (by ring)⟩
  have hdist := peakRound_half (peakRho a*(n:ℝ)+peakDelta ell a)
  have hdist0 : 0 ≤ peakGridDistance (peakRho a*(n:ℝ)+peakDelta ell a) := abs_nonneg _
  have hdist2 := pow_le_pow_left₀ hdist0 hdist 2
  have hL : |peakLatticeCorrection ell a n| ≤ C-K := by
    unfold peakLatticeCorrection
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (show 0<2*peakSigma2 ell a by positivity)]
    have hA := (abs_sub ((peakDelta ell a)^2)
      ((peakGridDistance (peakRho a*(n:ℝ)+peakDelta ell a))^2))
    rw [abs_of_nonneg (sq_nonneg (peakDelta ell a)),
      abs_of_nonneg (sq_nonneg (peakGridDistance (peakRho a*(n:ℝ)+peakDelta ell a)))] at hA
    have hnum : |(peakDelta ell a)^2-(peakGridDistance (peakRho a*(n:ℝ)+peakDelta ell a))^2| ≤
        (peakDelta ell a)^2+1/4 := hA.trans (by linarith only [hdist2])
    refine (add_le_add_right
      (div_le_div_of_nonneg_right hnum
        (show 0≤2*peakSigma2 ell a by positivity)) _).trans_eq ?_
    dsimp [C]
    ring
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hn']
  have hK' : K/(n:ℝ)^2 ≤ K/(n:ℝ) :=
    div_le_div_of_nonneg_left hK hn' (by nlinarith)
  exact (add_le_add (div_le_div_of_nonneg_right hL hn'.le) (hE.trans hK')).trans_eq (by ring)

#print axioms global_peak_leading_expansion
end PoweredBinomialRatios
