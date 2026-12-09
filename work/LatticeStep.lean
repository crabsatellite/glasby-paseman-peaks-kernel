import WindowAssembly
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set MeasureTheory
namespace PoweredBinomialRatios

noncomputable def meshSample (h s x : ℝ) : ℝ := h*(s+((⌈x/h-s⌉-1:ℤ):ℝ))

theorem meshSample_cell {h : ℝ} (hh : 0<h) (s : ℝ) (j : ℤ) {x : ℝ}
    (hx : x ∈ Ioc (h*(s+j)) (h*(s+j+1))) :
    meshSample h s x = h*(s+j) := by
  have hlo : (j:ℝ) < x/h-s := by
    have H := (lt_div_iff₀ hh).mpr (show (s+j)*h<x by rw [mul_comm]; exact hx.1)
    linarith
  have hhi : x/h-s ≤ (j:ℝ)+1 := by
    have H := (div_le_iff₀ hh).mpr (show x≤(s+j+1)*h by rw [mul_comm]; exact hx.2)
    linarith
  have hc : ⌈x/h-s⌉ = j+1 := by
    apply le_antisymm
    · exact Int.ceil_le.mpr (by push_cast; exact hhi)
    · have H : j < ⌈x/h-s⌉ := Int.lt_ceil.mpr hlo
      omega
  simp [meshSample,hc]

theorem meshSample_bounds {h : ℝ} (hh : 0<h) (s x : ℝ) :
    meshSample h s x < x ∧ x ≤ meshSample h s x+h := by
  have h₁ := Int.ceil_lt_add_one (x/h-s)
  have h₂ := Int.le_ceil (x/h-s)
  have ha := (div_mul_cancel₀ x hh.ne')
  unfold meshSample
  push_cast
  constructor
  · have H := mul_lt_mul_of_pos_left h₁ hh
    linear_combination (norm := (ring_nf; norm_num)) H + ha
  · have H := mul_le_mul_of_nonneg_left h₂ hh.le
    linear_combination (norm := (ring_nf; norm_num)) H - ha

theorem measurable_meshSample (h s : ℝ) : Measurable (meshSample h s) := by
  unfold meshSample
  have H : Measurable (fun x : ℝ => ⌈x/h-s⌉ - (1:ℤ)) :=
    (measurable_id.div_const h |>.sub_const s |>.ceil).sub_const 1
  exact ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp H |>.const_add s).const_mul h

theorem meshSample_distance {h : ℝ} (hh : 0<h) (s x : ℝ) :
    |meshSample h s x-x|≤h := by
  obtain ⟨h₁,h₂⟩ := meshSample_bounds hh s x
  rw [abs_of_nonpos (sub_nonpos.mpr h₁.le)]
  linarith

theorem meshSample_integral_tsum {h : ℝ} (hh : 0<h) (s : ℝ) (f : ℝ → ℝ)
    (hf : Integrable (fun x => f (meshSample h s x))) :
    (∫ x, f (meshSample h s x)) = ∑' j : ℤ, h*f (h*(s+j)) := by
  let C (j : ℤ) := Ioc (h*(s+j)) (h*(s+j+1))
  have hCover : (⋃ j, C j) = univ := by
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    let j := (⌈x/h-s⌉-1:ℤ)
    have hb := meshSample_bounds hh s x
    refine ⟨j,hb.1,?_⟩
    change x≤h*(s+(j:ℝ)+1)
    have H : meshSample h s x=h*(s+j) := rfl
    rw [H] at hb
    linarith only [hb.2,show h*(s+(j:ℝ)+1)=h*(s+j)+h by ring]
  have hDisjoint : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have he := (meshSample_cell hh s i hi).symm.trans (meshSample_cell hh s j hj)
    apply hij
    have H : (i:ℝ)=j := by
      have H := mul_left_cancel₀ hh.ne' he
      linarith
    exact_mod_cast H
  rw [← setIntegral_univ,← hCover,
    integral_iUnion (fun _ => measurableSet_Ioc) hDisjoint hf.integrableOn]
  apply tsum_congr
  intro j
  have he : EqOn (fun x => f (meshSample h s x)) (fun _ => f (h*(s+j))) (C j) :=
    fun _ hx => congrArg f (meshSample_cell hh s j hx)
  rw [setIntegral_congr_fun measurableSet_Ioc he,setIntegral_const,Measure.real,Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linear_combination (norm := (ring_nf; norm_num)) hh.le : 0≤ h*(s+(j:ℝ)+1)-h*(s+j)),smul_eq_mul]
  ring

#print axioms meshSample_integral_tsum
end PoweredBinomialRatios

open Set MeasureTheory Filter
open scoped Topology
namespace PoweredBinomialRatios

theorem meshSample_tendsto (p x : ℝ) :
    Tendsto (fun n : ℕ => meshSample (mesh n) (-(n:ℝ)*p) x) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun n : ℕ => mesh n) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    simp only [Real.dist_eq]
    exact meshSample_distance (mesh_pos (by exact_mod_cast (show 0<n by omega))) _ _
  · exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem shift_gaussian_dominator {b M : ℝ} (hb : 0<b) (hM : 0≤M) (k : ℕ)
    {x y : ℝ} (hxy : |y-x|≤1) :
    M*(1+|y|^k)*Real.exp (-b*y^2) ≤
      (M*(1+2^k)*Real.exp b)*polynomialGaussian (b/2) (1+Polynomial.X^(2*k)) x := by
  have hY : |y| ≤ 1+|x| := by
    have H := abs_add_le (y-x) x
    rw [sub_add_cancel] at H
    linarith
  have hY' : |y|^k ≤ 2^k*(1+x^(2*k)) := by
    by_cases h : |x|≤1
    · have H := pow_le_pow_left₀ (abs_nonneg y) (show |y|≤2 by linarith) k
      refine H.trans (le_mul_of_one_le_right (by positivity) ?_)
      exact le_add_of_nonneg_right (by rw [pow_mul]; positivity)
    · have hx : 1 ≤ |x| := le_of_lt (lt_of_not_ge h)
      have H := pow_le_pow_left₀ (abs_nonneg y) (show |y|≤2*|x| by linarith) k
      rw [mul_pow] at H
      apply H.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have H₁ := pow_le_pow_right₀ hx (show k≤2*k by omega)
      rw [pow_mul,sq_abs] at H₁
      rw [pow_mul]
      linarith
  have hX : 0≤x^(2*k) := by rw [pow_mul]; positivity
  have H := abs_le.mp hxy
  have hs := pow_le_pow_left₀ (abs_nonneg _) hxy 2
  rw [sq_abs,one_pow] at hs
  have hsq : x^2/2-1≤y^2 := by nlinarith [sq_nonneg (x-2*y)]
  have hE : Real.exp (-b*y^2) ≤ Real.exp b * Real.exp (-(b/2)*x^2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left hsq hb.le
      linarith only [this])
  have hP : 1+|y|^k ≤ (1+2^k)*(1+x^(2*k)) := by nlinarith only [hY',hX, show (0:ℝ) ≤ 2^k by positivity]
  unfold polynomialGaussian
  simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hP hM) hE (Real.exp_pos _).le
    (by positivity)).trans_eq (by ring)

#print axioms meshSample_tendsto
#print axioms shift_gaussian_dominator
end PoweredBinomialRatios
