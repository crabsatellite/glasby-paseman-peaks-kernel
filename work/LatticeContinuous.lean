import LatticeStep
import DistributionSumTools

open Set Filter Finset MeasureTheory
open scoped Topology
namespace PoweredBinomialRatios

theorem central_lattice_continuous_limit {p b M : ℝ} (hb : 0<b) (hM : 0≤M)
    (hp : 0<p) (hp1 : p<1) (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hPoly : ∀ x, |f x|≤M*(1+|x|^k)*Real.exp (-b*x^2)) :
    Tendsto (fun n : ℕ => mesh n*(∑ i ∈ centralIndices p n, f (centeredPoint p n i)))
      atTop (𝓝 (∫ x, f x)) := by
  let G (n : ℕ) (x : ℝ) := if |x|≤radius n then f x else 0
  let F (n : ℕ) (x : ℝ) := G n (meshSample (mesh n) (-(n:ℝ)*p) x)
  let P : Polynomial ℝ := 1+Polynomial.X^(2*k)
  let B (x : ℝ) := (M*(1+2^k)*Real.exp b)*polynomialGaussian (b/2) P x
  have hB : Integrable B := by
    exact (polynomialGaussianSchwartz (b := b/2) (by positivity) P).integrable.const_mul _
  have hm (n : ℕ) : Measurable (F n) := by
    change Measurable (G n ∘ meshSample (mesh n) (-(n:ℝ)*p))
    apply Measurable.comp _ (measurable_meshSample _ _)
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      hf.measurable measurable_const
  have hBound (n : ℕ) (hn : 1≤n) (x : ℝ) : ‖F n x‖ ≤ B x := by
    have h₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have he := mesh_pos h₀
    have h₁ : mesh n≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
    let y := meshSample (mesh n) (-(n:ℝ)*p) x
    have hd : |y-x|≤1 := (meshSample_distance he _ _).trans h₁
    have hG : |G n y|≤M*(1+|y|^k)*Real.exp (-b*y^2) := by
      unfold G
      split_ifs with h
      · exact hPoly y
      · rw [abs_zero]; positivity
    rw [Real.norm_eq_abs]
    exact hG.trans (shift_gaussian_dominator hb hM k hd)
  have hI (n : ℕ) (hn : 1≤n) : Integrable (F n) :=
    hB.mono' (hm n).aestronglyMeasurable (ae_of_all _ (hBound n hn))
  have hlim (x : ℝ) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    have hT := meshSample_tendsto p x
    have hR := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/30)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1+|x|)
    refine ((hf.continuousAt (x := x)).tendsto.comp hT).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ),hR] with n hn hR'
    have he := mesh_pos (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))
    have he₁ : mesh n≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
    let y := meshSample (mesh n) (-(n:ℝ)*p) x
    have hd : |y-x|≤1 := (meshSample_distance he _ _).trans he₁
    have H := abs_add_le (y-x) x
    rw [sub_add_cancel] at H
    have hY : |y|≤radius n := by change 1+|x|≤radius n at hR'; linarith
    exact (if_pos hY).symm
  have HT := tendsto_integral_filter_of_dominated_convergence B
    (.of_forall fun n => (hm n).aestronglyMeasurable)
    (by filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn; exact ae_of_all _ (hBound n hn))
    hB (ae_of_all _ hlim)
  refine HT.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_integer_window_inside hp hp1] with n hn hi
  have he := mesh_pos (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))
  have hpoint (j : ℤ) : mesh n*(-(n:ℝ)*p+j)=centeredPoint p n j := by unfold centeredPoint; ring
  rw [show F n = (fun x => G n (meshSample (mesh n) (-(n:ℝ)*p) x)) from rfl,
    meshSample_integral_tsum he _ _ (hI n hn)]
  simp_rw [hpoint]
  rw [tsum_mul_left]
  unfold centralIndices
  rw [window_sum_eq_lattice_tsum hi]

#print axioms central_lattice_continuous_limit
end PoweredBinomialRatios
