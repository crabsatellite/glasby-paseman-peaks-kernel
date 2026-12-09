import DistributionVariance
import SquareLogConcave
import PeakLattice
import IntegerLocation

open Finset Filter
open scoped Topology Interval BigOperators
namespace PoweredBinomialRatios

/-- The literal unpowered summands of the paper's endpoint calculation. -/
noncomputable def paperRawTerm (a : ℝ) (n i : ℕ) : ℝ := (n.choose i : ℝ)*a^i

theorem paper_powered_summand (a ell : ℝ) (ha : 0 < a) (n i : ℕ) :
    summand ell a n i = (paperRawTerm a n i)^ell := by
  unfold summand paperRawTerm
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast a i, ← Real.rpow_mul ha.le, mul_comm (i:ℝ) ell]
  rfl

theorem paper_literal_ratio (a ell : ℝ) (ha : 0 < a) (n r : ℕ) :
    ratio ell a n r =
      (∑ i ∈ Finset.range (r+1), (paperRawTerm a n i)^ell) /
      (∑ i ∈ Finset.range (r+1), (paperRawTerm a r i)^ell) := by
  simp only [ratio,paper_powered_summand a ell ha]

/-- Equation (backwards) before raising to the real power. -/
theorem paper_backward_raw {a : ℝ} (ha : 0 < a) {n r j : ℕ} (hj : j ≤ r) (hr : r ≤ n) :
    paperRawTerm a n (r-j) / paperRawTerm a n r =
      a^(-(j:ℤ))*∏ h ∈ Finset.range j, (((r:ℝ)-h)/((n:ℝ)-r+h+1)) := by
  have he := summand_backward_product (ell := (1:ℝ)) (by norm_num) ha hj hr
  simp only [paper_powered_summand a 1 ha,Real.rpow_one] at he
  rw [he]
  unfold backwardProduct
  have hfactor (h : ℕ) (hh : h ∈ Finset.range j) :
      backwardFactor 1 a n (r-h-1) =
        a⁻¹*(((r:ℝ)-h)/((n:ℝ)-r+h+1)) := by
    have hhr := (Finset.mem_range.mp hh).trans_le hj
    have hcast₁ : ((r-h-1+1:ℕ):ℝ) = (r:ℝ)-h := by
      rw [show r-h-1+1=r-h by omega, Nat.cast_sub (by omega)]
    have hcast₂ : ((n-(r-h-1):ℕ):ℝ) = (n:ℝ)-r+h+1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ r-h),
        Nat.cast_sub (by omega : h ≤ r),Nat.cast_one]
      ring
    have hnum : 0 < (r:ℝ)-h := sub_pos.mpr (by exact_mod_cast hhr)
    have hden : 0 < (n:ℝ)-r+h+1 := by
      have hn : (r:ℝ) ≤ n := by exact_mod_cast hr
      linarith
    unfold backwardFactor
    change (((((n-(r-h-1):ℕ):ℝ)/((r-h-1+1:ℕ):ℝ))*a)^ (1:ℝ))⁻¹ = _
    rw [Real.rpow_one,hcast₁,hcast₂,mul_inv_rev,inv_div]
  calc
    _ = ∏ h ∈ Finset.range j, a⁻¹*(((r:ℝ)-h)/((n:ℝ)-r+h+1)) :=
      Finset.prod_congr rfl hfactor
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,zpow_neg,zpow_natCast,inv_pow]

/-- The maximum of the literal finite row, equivalent to the value of
every maximizing index. -/
noncomputable def paperMaximum (ell a : ℝ) (n : ℕ) : ℝ :=
  sSup (ratio ell a n '' Set.Icc 0 n)

theorem paperMaximum_at_peak {a ell : ℝ} {n r : ℕ} (hr : IsPeak ell a n r) :
    paperMaximum ell a n = ratio ell a n r := by
  have h : IsGreatest (ratio ell a n '' Set.Icc 0 n) (ratio ell a n r) := by
    refine ⟨⟨r,⟨Nat.zero_le _,hr.1⟩,rfl⟩,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact hr.2 i hi.2
  exact h.csSup_eq

theorem paperMaximum_attained (ell a : ℝ) (n : ℕ) :
    ∃ r ≤ n, ratio ell a n r = paperMaximum ell a n := by
  obtain ⟨r,hr⟩ := peak_exists ell a n
  exact ⟨r,hr.1,(paperMaximum_at_peak hr).symm⟩

theorem paperMaximum_eq_peak_iff (ell a : ℝ) (n r : ℕ) (hr : r ≤ n) :
    ratio ell a n r = paperMaximum ell a n ↔ IsPeak ell a n r := by
  refine ⟨?_,fun h => (paperMaximum_at_peak h).symm⟩
  obtain ⟨s,hs⟩ := peak_exists ell a n
  intro h
  refine ⟨hr,fun j hj => (hs.2 j hj).trans_eq ?_⟩
  rw [h,paperMaximum_at_peak hs]

/-- Equation (maximum), stated directly for M_n rather than at a selected peak. -/
theorem paperMaximum_leading {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    ∃ K ≥ 0, ∀ᶠ n : ℕ in atTop, ∃ e : ℝ, |e| ≤ K/(n:ℝ) ∧
      paperMaximum ell a n =
        (paperPeakConstant ell a/Real.sqrt n)*peakBase a^(ell*(n:ℝ))*(1+e) := by
  obtain ⟨K,hK,he⟩ := global_peak_leading_expansion ha hell
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨r,hr⟩ := peak_exists ell a n
  rw [paperMaximum_at_peak hr,← peak_A_at_rho ha hell]
  exact hn r hr

/-- Equation (lattice), including exact distance to the integer lattice. -/
theorem paperMaximum_lattice {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    ∃ K ≥ 0, ∀ᶠ n : ℕ in atTop, ∃ e : ℝ, |e| ≤ K/(n:ℝ)^2 ∧
      paperMaximum ell a n =
        (paperPeakConstant ell a/Real.sqrt n)*peakBase a^(ell*(n:ℝ))*
          (1+(peakH ell a (peakRho a)+
            ((peakDelta ell a)^2 -
              (Metric.infDist (peakRho a*(n:ℝ)+peakDelta ell a) (Set.range (Int.cast : ℤ → ℝ)))^2)/
              (2*peakSigma2 ell a))/(n:ℝ)+e) := by
  obtain ⟨K,hK,he⟩ := global_peak_lattice_expansion ha hell
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨r,hr⟩ := peak_exists ell a n
  rw [paperMaximum_at_peak hr,← peak_A_at_rho ha hell,← peakRound_eq_infDist]
  exact hn r hr

/-- The opening row's largest entry is unique on the stated integer carrier. -/
theorem paper_example_maximum (r : ℕ) (hr : r ≤ 5) :
    ratio 2 1 5 r ≤ 21 ∧ (ratio 2 1 5 r = 21 ↔ r = 2) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := example_values
  interval_cases r <;> norm_num [h₀,h₁,h₂,h₃,h₄,h₅]

theorem paper_pmf_eq (a ell : ℝ) (n : ℕ) (r : ℤ) :
    peakPMF ell a n r =
      if 0 ≤ r ∧ r ≤ n then ratio ell a n r.toNat / totalWeight ell a n else 0 := by
  unfold peakPMF intWeight
  split_ifs <;> simp

theorem paper_pmf_nonneg {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) (n : ℕ) (r : ℤ) :
    0 ≤ peakPMF ell a n r := by
  rw [paper_pmf_eq]
  split_ifs with h
  · apply div_nonneg _ (totalWeight_pos ha hell n).le
    exact (ratio_pos hell ha (by omega : r.toNat ≤ n)).le
  · exact le_rfl

theorem paper_pmf_exact_support {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) (n : ℕ) (r : ℤ) :
    0 < peakPMF ell a n r ↔ 0 ≤ r ∧ r ≤ n := by
  rw [paper_pmf_eq]
  split_ifs with h
  · simp [h,div_pos (ratio_pos hell ha (by omega : r.toNat ≤ n)) (totalWeight_pos ha hell n)]
  · simp [h]

private theorem pmf_integer_finite_sum (a ell : ℝ) (n : ℕ) :
    (∑ r ∈ Finset.Icc (0:ℤ) (n:ℤ), intWeight ell a n r) = totalWeight ell a n := by
  unfold totalWeight
  apply Finset.sum_bij (fun r _ => r.toNat)
  · intro r hr
    rw [Finset.mem_Icc] at hr
    exact Finset.mem_range.mpr (by omega)
  · intro r hr s hs he
    rw [Finset.mem_Icc] at hr hs
    omega
  · intro r hr
    refine ⟨(r:ℤ),Finset.mem_Icc.mpr ⟨by positivity,?_⟩,by simp⟩
    have h := Finset.mem_range.mp hr
    omega
  · intro r hr
    exact if_pos (Finset.mem_Icc.mp hr)

theorem paper_pmf_sum_one {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) (n : ℕ) :
    (∑' r : ℤ, peakPMF ell a n r) = 1 := by
  classical
  rw [tsum_eq_sum (s := Finset.Icc (0:ℤ) (n:ℤ))]
  · unfold peakPMF
    rw [← Finset.sum_div,pmf_integer_finite_sum,div_self (totalWeight_pos ha hell n).ne']
  · intro r hr
    rw [paper_pmf_eq,if_neg]
    exact fun h => hr (Finset.mem_Icc.mpr h)

/-- Equation (localclt) with its literal real supremum over all integer indices. -/
theorem paper_pmf_sup_local_clt {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    Tendsto (fun n : ℕ => ⨆ r : ℤ,
      |Real.sqrt n * peakPMF ell a n r - peakDensity ell a (peakZ a n r)|) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [uniform_local_CLT ha hell (ε/2) (half_pos he)] with n hn
  let f : ℤ → ℝ := fun r =>
    |Real.sqrt n * peakPMF ell a n r - peakDensity ell a (peakZ a n r)|
  have hB : BddAbove (Set.range f) := ⟨ε/2,by
    rintro y ⟨r,rfl⟩
    exact hn r⟩
  have hL : 0 ≤ ⨆ r, f r := (abs_nonneg _).trans (le_ciSup hB (0:ℤ))
  have hU : (⨆ r, f r) ≤ ε/2 := ciSup_le hn
  change dist (⨆ r, f r) (0:ℝ) < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hL]
  linarith

/-- Both literal integral expressions in Eq. (momentintegral), with
the positive factor 1/(2 pi) rather than an unnormalized identity. -/
theorem paper_square_moment_representation {a : ℝ} (ha : 0 < a) (r : ℕ) :
    fullSum 2 a r = (1/(2*Real.pi))*
      (∫ t in (0:ℝ)..(2*Real.pi), (1+a^2+2*a*Real.cos t)^r) ∧
    (fullSum 2 a r:ℂ) = (1/(((2*Real.pi:ℝ):ℂ)))*
      (∫ t in (0:ℝ)..(2*Real.pi),
        (1+(a:ℂ)*Complex.exp (Complex.I*(t:ℂ)))^r *
        (1+(a:ℂ)*Complex.exp (-Complex.I*(t:ℂ)))^r) := by
  have hπ : (2*Real.pi:ℝ) ≠ 0 := by positivity
  have hπc : (((2*Real.pi:ℝ):ℂ)) ≠ 0 := by exact_mod_cast hπ
  have hr := square_moment_integral ha.le r
  constructor
  · change _ = _*(∫ t in (0:ℝ)..(2*Real.pi), circleBase a t^r)
    rw [hr]
    field_simp
  · have he : (∫ t in (0:ℝ)..(2*Real.pi),
        (1+(a:ℂ)*Complex.exp (Complex.I*(t:ℂ)))^r *
        (1+(a:ℂ)*Complex.exp (-Complex.I*(t:ℂ)))^r) =
        ((∫ t in (0:ℝ)..(2*Real.pi), circleBase a t^r:ℝ):ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [Complex.ofReal_pow]
      rw [circleBase_complex, mul_pow, mul_comm Complex.I (t:ℂ),
        show -Complex.I*(t:ℂ) = -((t:ℂ)*Complex.I) by ring]
    rw [he,hr]
    push_cast
    field_simp

end PoweredBinomialRatios
#print axioms PoweredBinomialRatios.paper_literal_ratio
#print axioms PoweredBinomialRatios.paper_example_maximum
#print axioms PoweredBinomialRatios.paper_pmf_exact_support
#print axioms PoweredBinomialRatios.paper_pmf_sum_one
#print axioms PoweredBinomialRatios.paper_pmf_sup_local_clt
#print axioms PoweredBinomialRatios.paper_square_moment_representation

#print axioms PoweredBinomialRatios.paper_backward_raw

#print axioms PoweredBinomialRatios.paperMaximum_leading
#print axioms PoweredBinomialRatios.paperMaximum_lattice
