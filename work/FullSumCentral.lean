import FullSumPolynomials

open Polynomial Finset Filter
open scoped Topology
namespace PoweredBinomialRatios
noncomputable def centralIndices (p : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun i : ℕ => |centeredPoint p N i| ≤ radius N)

noncomputable def localPoly (p ell e : ℝ) : ℝ[X] :=
  1+C e*gaussA p ell+C (e^2)*gaussB p ell+C (e^3)*gaussC p ell

lemma scaleLead (p ell N y : ℝ) :
    massScale p ell N * massGaussianLead p ell N y =
      Real.exp (-(ell/(2*(p*(1-p))))*y^2) := by
  unfold massScale massGaussianLead
  rw [← Real.exp_add]
  congr 1
  ring

lemma abs_growth12 (y : ℝ) : (1+|y|)^12 ≤ 4096*(1+y^12) := by
  have he : |y|^12=y^12 := by rw [show (12:ℕ)=2*6 by decide,pow_mul,pow_mul,sq_abs]
  by_cases h : |y| ≤ 1
  · have hs := pow_le_pow_left₀ (show 0 ≤ 1+|y| by positivity)
      (show 1+|y|≤2 by linarith) 12
    norm_num at hs
    linarith [show 0 ≤ y^12 by positivity]
  · have hs := pow_le_pow_left₀ (show 0 ≤ 1+|y| by positivity)
      (show 1+|y|≤2*|y| by linarith [lt_of_not_ge h]) 12
    rw [mul_pow,he] at hs
    linarith

theorem normalized_central_error {p ell : ℝ} (hp : 0 < p) (hp1 : p < 1) (hell : 0 < ell) :
    let b := ell/(2*(p*(1-p)))
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
    |mesh N * massScale p ell N * (∑ i ∈ centralIndices p N, (binomialMass p N i)^ell) -
      mesh N * (∑ i ∈ centralIndices p N, polynomialGaussian b (localPoly p ell (mesh N))
        (centeredPoint p N i))| ≤ K/(N:ℝ)^2 := by
  let b := ell/(2*(p*(1-p)))
  have hq := sub_pos.mpr hp1
  have hb : 0 < b := by dsimp [b]; positivity
  let c := centralC p
  have hc : 0 < c := div_pos (lt_min hp hq) (by norm_num)
  let J := (81*Real.exp 3+Real.exp 4+8)*(gradingC ell p c)^4*4096
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let P : ℝ[X] := 1+X^12
  have hP (x : ℝ) : 0 ≤ P.eval x := by simp [P]; positivity
  obtain ⟨K,hK,hBound⟩ := nonnegative_gaussian_lattice_bound hb P hP
  refine ⟨J*K,mul_nonneg hJ hK,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_central_conditions hp hp1 hell,
    eventually_integer_window_inside hp hp1] with N hN hcentral hins
  have hn' : 0<N := by omega
  have hn : (0:ℝ)<N := by exact_mod_cast hn'
  let e := mesh N
  let z (i : ℕ) := centeredPoint p N i
  let W := centralIndices p N
  let S := massScale p ell N
  have he : 0 < e := mesh_pos hn
  have hs : 0 < S := massScale_pos _ _ _
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
  have hpoint (i : ℕ) (hi : i ∈ W) :
      |S*(binomialMass p N i)^ell-polynomialGaussian b (localPoly p ell e) (z i)| ≤
        J/(N:ℝ)^2 * polynomialGaussian b P (z i) := by
    have hR : |z i| ≤ radius N := (mem_filter.mp hi).2
    have hrel := centeredPoint_relation (p := p) hn' (i:ℤ)
    push_cast at hrel
    obtain ⟨hi0,hiN,hlo,hup,h₁,h₂,h₃⟩ := hcentral i (z i) hrel hR
    have heq := powered_local_mass_weighted hp hp1 hell hc hi0 hiN hlo hup hrel h₁ h₂
      (mesh_sq_relation hn) he.le h₃
    have hfactor :
        polynomialGaussian b (localPoly p ell e) (z i) =
        (S*massGaussianLead p ell N (z i))*powerLocalBracket
          (ell*(binomialP (1-2*p) (p*(1-p)) (z i)*e))
          (ell*(binomialQ (p*(1-p)) (z i)*e^2)) (ell*(binomialU p (z i)*e^3)) 1 := by
      rw [show S*massGaussianLead p ell N (z i)=Real.exp (-b*(z i)^2) from scaleLead _ _ _ _,
        bracket_polynomials]
      simp [polynomialGaussian,localPoly,mul_comm]
    rw [hfactor,mul_assoc,← mul_sub,abs_mul,abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left heq hs.le).trans ?_
    rw [← mul_assoc, show S*massGaussianLead p ell N (z i)=Real.exp (-b*(z i)^2) from scaleLead _ _ _ _]
    have hg := abs_growth12 (z i)
    unfold polynomialGaussian
    simp only [P, eval_add,eval_one,eval_pow,eval_X]
    dsimp [J]
    calc
      _ ≤ Real.exp (-b*(z i)^2)*((81*Real.exp 3+Real.exp 4+8)*(gradingC ell p c)^4*
          (4096*(1+(z i)^12))/(N:ℝ)^2) := by gcongr
      _ = _ := by ring
  have hzBound : e*(∑ i ∈ W, polynomialGaussian b P (z i)) ≤ K := by
    change mesh N*(∑ i ∈ (Finset.range (N+1)).filter (fun i : ℕ =>
      |centeredPoint p N i| ≤ radius N),polynomialGaussian b P (centeredPoint p N i)) ≤ K
    rw [window_sum_eq_lattice_tsum hins]
    let x := -(N:ℝ)*p
    have hpc (n : ℤ) : centeredPoint p N n = e*(x+n) := by unfold centeredPoint e x; ring
    simp_rw [hpc]
    refine (mul_le_mul_of_nonneg_left ?_ he.le).trans (hBound e he he1 x)
    let F := fun n : ℤ => polynomialGaussian b P (e*(x+n))
    have hF := lattice_gaussian_summable hb he P x
    have hFn (n : ℤ) : 0 ≤ F n := mul_nonneg (hP _) (Real.exp_pos _).le
    let G := fun n : ℤ => if |e*(x+n)| ≤ radius N then F n else 0
    have hcmp (n : ℤ) : G n ≤ F n := by dsimp [G]; split_ifs; exact le_rfl; exact hFn n
    have hGn (n : ℤ) : 0 ≤ G n := by dsimp [G]; split_ifs; exact hFn n; exact le_rfl
    exact Summable.tsum_le_tsum hcmp (Summable.of_nonneg_of_le hGn hcmp hF) hF
  change |e*S*(∑ i ∈ W, (binomialMass p N i)^ell)-
    e*(∑ i ∈ W, polynomialGaussian b (localPoly p ell e) (z i))| ≤ _
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos he,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ e*(∑ i ∈ W, |S*(binomialMass p N i)^ell-polynomialGaussian b (localPoly p ell e) (z i)|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) he.le
    _ ≤ e*(∑ i ∈ W, J/(N:ℝ)^2*polynomialGaussian b P (z i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) he.le
    _ = (J/(N:ℝ)^2)*(e*(∑ i ∈ W, polynomialGaussian b P (z i))) := by
      rw [← Finset.mul_sum]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hzBound (by positivity)).trans_eq (by ring)

#print axioms normalized_central_error
end PoweredBinomialRatios
