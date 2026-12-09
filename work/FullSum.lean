import FullSumCentral

open Polynomial Finset Filter MeasureTheory
open scoped Topology
namespace PoweredBinomialRatios

theorem local_poly_quadrature {p ell : ℝ} (hp : 0 < p) (hp1 : p < 1) (hell : 0 < ell) :
    let b := ell/(2*(p*(1-p)))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      |mesh N * (∑ i ∈ centralIndices p N, polynomialGaussian b
          (localPoly p ell (mesh N)) (centeredPoint p N i)) -
        (gaussianIntegral b 0 * (1+kappa ell (p*(1-p))/(N:ℝ)))| ≤ C/(N:ℝ)^2 := by
  let b := ell/(2*(p*(1-p)))
  have hq := sub_pos.mpr hp1
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨C₀,hC₀,h₀⟩ := gaussian_window_integral_error hb 1 p hp hp1
  obtain ⟨C₁,hC₁,h₁⟩ := gaussian_window_integral_error hb (gaussA p ell) p hp hp1
  obtain ⟨C₂,hC₂,h₂⟩ := gaussian_window_integral_error hb (gaussB p ell) p hp hp1
  obtain ⟨C₃,hC₃,h₃⟩ := gaussian_window_integral_error hb (gaussC p ell) p hp hp1
  refine ⟨C₀+C₁+C₂+C₃, by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),h₀,h₁,h₂,h₃] with N hN h0 h1 h2 h3
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let e := mesh N
  have he : 0 < e := mesh_pos hn
  have he' : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
  have hes : e^2=1/(N:ℝ) := (eq_div_iff hn.ne').mpr (by linarith [mesh_sq_relation hn,mul_comm (N:ℝ) (e^2)])
  let T := fun P : ℝ[X] => e*(∑ i ∈ centralIndices p N, polynomialGaussian b P (centeredPoint p N i))
  let I := fun P : ℝ[X] => ∫ y : ℝ, polynomialGaussian b P y
  have hEval (y : ℝ) :
      polynomialGaussian b (localPoly p ell e) y =
        polynomialGaussian b 1 y+e*polynomialGaussian b (gaussA p ell) y+
          e^2*polynomialGaussian b (gaussB p ell) y+
          e^3*polynomialGaussian b (gaussC p ell) y := by
    simp [polynomialGaussian, localPoly]
    ring
  have hT : T (localPoly p ell e) =
      T 1+e*T (gaussA p ell)+e^2*T (gaussB p ell)+e^3*T (gaussC p ell) := by
    dsimp [T]
    simp_rw [hEval, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hI₀ : I 1 = gaussianIntegral b 0 := by simp [I,polynomialGaussian,gaussianIntegral,gaussianPower]
  have hI₁ : I (gaussA p ell)=0 := gaussA_integral p ell b
  have hI₂ : I (gaussB p ell)=kappa ell (p*(1-p))*gaussianIntegral b 0 := gaussB_integral hp hp1 hell
  have hI₃ : I (gaussC p ell)=0 := gaussC_integral p ell b
  have hErr : T (localPoly p ell e) - gaussianIntegral b 0*(1+kappa ell (p*(1-p))/(N:ℝ)) =
      (T 1-I 1)+e*(T (gaussA p ell)-I (gaussA p ell))+
        e^2*(T (gaussB p ell)-I (gaussB p ell))+e^3*(T (gaussC p ell)-I (gaussC p ell)) := by
    rw [hT,hI₀,hI₁,hI₂,hI₃,hes]
    ring
  change |T (localPoly p ell e) - _| ≤ _
  rw [hErr]
  have hm (P : ℝ[X]) (C : ℝ) {k : ℕ} (h : |T P-I P|≤C/(N:ℝ)^2) :
      |e^k*(T P-I P)| ≤ C/(N:ℝ)^2 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg he.le _)]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ he.le he') (abs_nonneg _)).trans (by simpa using h)
  have hg {a b c d : ℝ} (h : |a|≤c) (h' : |b|≤d) : |a+b|≤c+d :=
    (abs_add_le _ _).trans (add_le_add h h')
  have hA := hm (gaussA p ell) C₁ (k := 1) h1
  rw [pow_one] at hA
  exact (hg (hg (hg h0 hA) (hm (gaussB p ell) C₂ h2)) (hm (gaussC p ell) C₃ h3)).trans_eq (by ring)

theorem normalized_fullsum_expansion {p ell : ℝ} (hp : 0 < p) (hp1 : p < 1) (hell : 0 < ell) :
    let v := p*(1-p)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      |mesh N*massScale p ell N*(∑ i ∈ Finset.range (N+1),(binomialMass p N i)^ell) -
        gaussianIntegral (ell/(2*v)) 0*(1+kappa ell v/(N:ℝ))| ≤ C/(N:ℝ)^2 := by
  let b := ell/(2*(p*(1-p)))
  obtain ⟨A,hA,hA'⟩ := normalized_central_error hp hp1 hell
  obtain ⟨B,hB,hB'⟩ := local_poly_quadrature hp hp1 hell
  refine ⟨1+A+B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hA',hB',normalized_outer_tail hp hp1 hell] with N hN heA heB hTail
  let e := mesh N
  let S := massScale p ell N
  let F := fun i => (binomialMass p N i)^ell
  let W := centralIndices p N
  let H := (Finset.range (N+1)).filter (fun i : ℕ => radius N < |centeredPoint p N i|)
  have hsum : (∑ i ∈ Finset.range (N+1), F i) = (∑ i ∈ W, F i)+(∑ i ∈ H,F i) := by
    unfold W H centralIndices
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not
      (s := Finset.range (N+1)) (p := fun i : ℕ => |centeredPoint p N i| ≤ radius N) F).symm
  let T := e*(∑ i ∈ W, polynomialGaussian b (localPoly p ell e) (centeredPoint p N i))
  let G := gaussianIntegral b 0*(1+kappa ell (p*(1-p))/(N:ℝ))
  change |e*S*(∑ i ∈ Finset.range (N+1), F i)-G| ≤ _
  rw [hsum]
  have hrep : e*S*((∑ i ∈ W,F i)+(∑ i ∈ H,F i))-G =
      (e*S*(∑ i ∈ H,F i))+(e*S*(∑ i ∈ W,F i)-T)+(T-G) := by ring
  rw [hrep]
  have htail0 : 0 ≤ e*S*(∑ i ∈ H,F i) := by
    have hh : 0 < e := mesh_pos (by exact_mod_cast (show 0<N by omega))
    exact mul_nonneg (mul_nonneg hh.le (massScale_pos _ _ _).le)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (mass_nonneg hp.le hp1.le N i) ell)
  have ha : |e*S*(∑ i ∈ H,F i)| ≤ 1/(N:ℝ)^2 := by rwa [abs_of_nonneg htail0]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha heA)) heB)).trans_eq
    (by ring)

#print axioms normalized_fullsum_expansion
end PoweredBinomialRatios

open Polynomial Finset Filter MeasureTheory
open scoped Topology
namespace PoweredBinomialRatios

lemma gaussian_integral_zero {b : ℝ} (_hb : 0 < b) :
    gaussianIntegral b 0 = Real.sqrt (Real.pi/b) := by
  unfold gaussianIntegral gaussianPower
  simpa using (integral_gaussian b)

lemma fullsum_scale_identity {p ell N : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hell : 0 < ell) (hn : 0 < N) :
    gaussianIntegral (ell/(2*(p*(1-p)))) 0/(mesh N*massScale p ell N) =
      (2*Real.pi*N*(p*(1-p)))^(-(ell-1)/2) / Real.sqrt ell := by
  let v := p*(1-p)
  let A := 2*Real.pi*N*v
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hb : 0 < ell/(2*v) := by positivity
  rw [gaussian_integral_zero hb]
  change Real.sqrt (Real.pi/(ell/(2*v))) / (mesh N * massScale p ell N) =
    A^(-(ell-1)/2)/Real.sqrt ell
  have hrad : Real.pi/(ell/(2*v)) = (A/N)/ell := by
    dsimp [A]
    field_simp [hell.ne',hn.ne',hv.ne']
  have hM : massScale p ell N = A^(ell/2) := by
    unfold massScale
    change Real.exp (ell*Real.log A/2) = _
    rw [Real.rpow_def_of_pos hA]
    congr 1
    ring
  rw [hrad,hM,Real.sqrt_div (by positivity),Real.sqrt_div hA.le,Real.sqrt_eq_rpow A,
    Real.sqrt_eq_rpow N]
  unfold mesh
  have hinv : N^(-(1/2:ℝ)) = (N^(1/2:ℝ))⁻¹ := Real.rpow_neg hn.le _
  have hposN : 0 < N^(1/2:ℝ) := by positivity
  have hposL : 0 < Real.sqrt ell := Real.sqrt_pos_of_pos hell
  have hposA : 0 < A^(ell/2) := by positivity
  rw [hinv]
  have heq : A^(-(ell-1)/2) = A^(1/2:ℝ) / A^(ell/2) := by
    calc
      _ = A^((1/2:ℝ)+ -(ell/2)) := by congr 1; ring
      _ = A^(1/2:ℝ)*(A^(ell/2))⁻¹ := by rw [Real.rpow_add hA,Real.rpow_neg hA.le]
      _ = _ := (div_eq_mul_inv _ _).symm
  rw [heq]
  field_simp [hposN.ne',hposL.ne',hposA.ne']

theorem powered_binomial_fullsum_expansion {p ell : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hell : 0 < ell) :
    let v := p*(1-p)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∃ E : ℝ,
      |E| ≤ C/(N:ℝ)^2 ∧
      (∑ i ∈ Finset.range (N+1), (binomialMass p N i)^ell) =
        (2*Real.pi*(N:ℝ)*v)^(-(ell-1)/2)/Real.sqrt ell *
          (1+kappa ell v/(N:ℝ)+E) := by
  let v := p*(1-p)
  let G := gaussianIntegral (ell/(2*v)) 0
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  have hG : 0 < G := by
    rw [show G=Real.sqrt (Real.pi/(ell/(2*v))) from gaussian_integral_zero (by positivity)]
    positivity
  obtain ⟨C,hC,hErr⟩ := normalized_fullsum_expansion hp hp1 hell
  refine ⟨C/G,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hErr] with N hN hE
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let S := ∑ i ∈ Finset.range (N+1), (binomialMass p N i)^ell
  let L := mesh N*massScale p ell N
  have hL : 0 < L := mul_pos (mesh_pos hn) (massScale_pos _ _ _)
  let E := (L*S-G*(1+kappa ell v/(N:ℝ)))/G
  refine ⟨E,?_,?_⟩
  · dsimp [E]
    rw [abs_div,abs_of_pos hG]
    exact (div_le_div_of_nonneg_right hE hG.le).trans_eq (by ring)
  · rw [← fullsum_scale_identity hp hp1 hell hn]
    change S = G/L * (1+kappa ell v/(N:ℝ)+E)
    dsimp [E]
    field_simp [hL.ne',hG.ne']
    ring

#print axioms powered_binomial_fullsum_expansion
end PoweredBinomialRatios
