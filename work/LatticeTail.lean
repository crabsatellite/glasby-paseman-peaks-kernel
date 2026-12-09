import RealLattice
import CentralWindow

open Polynomial
namespace PoweredBinomialRatios

lemma gaussian_abs_polynomial_majorant {b : ℝ} (P : ℝ[X]) (y : ℝ) :
    |polynomialGaussian b P y| ≤ polynomialGaussian b (1+P^2) y := by
  unfold polynomialGaussian
  rw [abs_mul,abs_of_pos (Real.exp_pos _),eval_add,eval_one,eval_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (P.eval y-1),sq_nonneg (P.eval y+1)]

theorem gaussian_lattice_tail_decay {b : ℝ} (hb : 0 < b) (P : ℝ[X]) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x R : ℝ, 0 < R →
      h*(∑' n : ℤ, if R < |h*(x+n)| then |polynomialGaussian b P (h*(x+n))| else 0) ≤
        K/R^(2*m) := by
  let Q := X^(2*m)*(1+P^2)
  have hQ (y : ℝ) : 0 ≤ Q.eval y := by
    simp [Q,pow_mul]
    positivity
  obtain ⟨K,hK,hbound⟩ := nonnegative_gaussian_lattice_bound hb Q hQ
  refine ⟨K,hK,?_⟩
  intro h hh h1 x R hR
  let T := fun n : ℤ => if R < |h*(x+n)| then |polynomialGaussian b P (h*(x+n))| else 0
  let F := fun n : ℤ => polynomialGaussian b Q (h*(x+n))/R^(2*m)
  have hf : Summable F := (lattice_gaussian_summable hb hh Q x).div_const _
  have hcomp (n : ℤ) : T n ≤ F n := by
    let y := h*(x+n)
    change (if R < |y| then |polynomialGaussian b P y| else 0) ≤
      polynomialGaussian b Q y / R^(2*m)
    have hpow : 0 < R^(2*m) := pow_pos hR _
    have hQn : 0 ≤ polynomialGaussian b Q y := mul_nonneg (hQ y) (Real.exp_pos _).le
    split_ifs with hy
    · apply (le_div_iff₀ hpow).mpr
      have hAbs := gaussian_abs_polynomial_majorant (b := b) P y
      have hPow := pow_le_pow_left₀ hR.le hy.le (2*m)
      rw [show |y|^(2*m) = y^(2*m) by rw [pow_mul,pow_mul,sq_abs]] at hPow
      refine (mul_le_mul hAbs hPow hpow.le
        ((abs_nonneg _).trans hAbs)).trans_eq ?_
      unfold polynomialGaussian Q
      simp only [eval_mul,eval_pow,eval_X]
      ring
    · exact div_nonneg hQn hpow.le
  have hT : Summable T := Summable.of_nonneg_of_le (fun n => by
    dsimp [T]; split_ifs <;> positivity) hcomp hf
  change h*(∑' n, T n) ≤ K/R^(2*m)
  refine (mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hcomp hT hf) hh.le).trans ?_
  dsimp [F]
  simp only [div_eq_mul_inv,tsum_mul_right,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound h hh h1 x) (inv_nonneg.mpr (pow_nonneg hR.le _))

#print axioms gaussian_lattice_tail_decay
end PoweredBinomialRatios
