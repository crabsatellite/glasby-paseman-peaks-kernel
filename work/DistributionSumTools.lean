import DistributionTails

open Finset Filter
open scoped Topology
namespace PoweredBinomialRatios

theorem central_Gaussian_abs_sum_bound {b : ℝ} (hb : 0 < b) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      mesh n*(∑ i ∈ centralIndices p n,
        (1+|centeredPoint p n i|^k)*Real.exp (-b*(centeredPoint p n i)^2)) ≤ C := by
  let P : Polynomial ℝ := 2+Polynomial.X^(2*k)
  have hP (x : ℝ) : 0 ≤ P.eval x := by simp [P,pow_mul]; positivity
  obtain ⟨C,hC,hB⟩ := nonnegative_gaussian_lattice_bound hb P hP
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_integer_window_inside hp hp1] with n hn hI
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have he := mesh_pos hn'
  have he1 : mesh n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have hpw (x : ℝ) : |x|^k ≤ 1+x^(2*k) := by
    by_cases h : |x|≤1
    · have hh := pow_le_pow_left₀ (abs_nonneg x) h k
      rw [one_pow] at hh
      exact hh.trans (le_add_of_nonneg_right (by rw [pow_mul]; positivity))
    · have hh := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (show k≤2*k by omega)
      rw [pow_mul,sq_abs] at hh
      rw [pow_mul]
      linarith
  have hterm (i : ℕ) : (1+|centeredPoint p n i|^k)*Real.exp (-b*(centeredPoint p n i)^2) ≤
      polynomialGaussian b P (centeredPoint p n i) := by
    unfold polynomialGaussian
    simp only [P,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X]
    exact mul_le_mul_of_nonneg_right (by linarith [hpw (centeredPoint p n i)]) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) he.le).trans ?_
  unfold centralIndices
  rw [window_sum_eq_lattice_tsum hI]
  let x := -(n:ℝ)*p
  have hz (i : ℤ) : centeredPoint p n i = mesh n*(x+i) := by unfold centeredPoint x; ring
  simp_rw [hz]
  refine (mul_le_mul_of_nonneg_left ?_ he.le).trans (hB (mesh n) he he1 x)
  let F := fun i : ℤ => polynomialGaussian b P (mesh n*(x+i))
  let T := fun i : ℤ => if |mesh n*(x+i)|≤radius n then F i else 0
  have hF := lattice_gaussian_summable hb he P x
  have hFn (i : ℤ) : 0≤F i := mul_nonneg (hP _) (Real.exp_pos _).le
  have hComp (i : ℤ) : T i ≤ F i := by dsimp [T]; split_ifs; exact le_rfl; exact hFn i
  have hT (i : ℤ) : 0≤T i := by dsimp [T]; split_ifs; exact hFn i; exact le_rfl
  exact Summable.tsum_le_tsum hComp (Summable.of_nonneg_of_le hT hComp hF) hF

#print axioms central_Gaussian_abs_sum_bound
end PoweredBinomialRatios
