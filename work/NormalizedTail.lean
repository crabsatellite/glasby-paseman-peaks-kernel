import WindowAssembly

open Filter Finset
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def massScale (p ell N : ℝ) : ℝ :=
  Real.exp (ell*Real.log (2*Real.pi*N*(p*(1-p)))/2)

lemma massScale_pos (p ell N : ℝ) : 0 < massScale p ell N := Real.exp_pos _

theorem normalized_outer_tail {p ell : ℝ} (hp : 0 < p) (hp1 : p < 1) (hell : 0 < ell) :
    ∀ᶠ N : ℕ in atTop,
      mesh N*massScale p ell N *
        (∑ i ∈ (Finset.range (N+1)).filter (fun i : ℕ => radius N < |centeredPoint p N i|),
            (binomialMass p N i)^ell) ≤ 1/(N:ℝ)^2 := by
  let v := p*(1-p)
  let C := (2:ℝ)*(2*Real.pi*v)^(ell/2)
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hz := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (15*(ell/2+3)) (2*ell) (by positivity)).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/15)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul C
  have hevent := hz.eventually_lt_const (show C*0 < 1 by simp)
  filter_upwards [eventually_ge_atTop (1:ℕ),hevent] with N hN hE
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ)<N := by linarith
  have hn' : 0<N := by omega
  have hm := mesh_pos hn
  have hmesh₁ : mesh N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN' (by norm_num)
  let δ := radius N*mesh N
  have hδ : 0 ≤ δ := by dsimp [δ,radius]; positivity
  have hδeq : -(2*ell)*(N:ℝ)*δ^2 = -(2*ell)*(N:ℝ)^(1/15:ℝ) := by
    have hrad : radius N^2 = (N:ℝ)^(1/15:ℝ) := by
      unfold radius
      rw [← Real.rpow_natCast,← Real.rpow_mul hn.le]
      norm_num
    dsimp [δ]
    rw [mul_pow,hrad]
    calc
      _ = -(2*ell)*(N:ℝ)^(1/15:ℝ)*((N:ℝ)*mesh N^2) := by ring
      _ = _ := by rw [mesh_sq_relation hn,mul_one]
  have hf : (Finset.range (N+1)).filter (fun i : ℕ => radius N < |centeredPoint p N i|) ⊆
      (Finset.range (N+1)).filter (fun i : ℕ => δ ≤ |(i:ℝ)/N-p|) := by
    intro i hi
    obtain ⟨hm₀,hy⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hm₀,?_⟩
    have he := centeredPoint_relation (p := p) hn' (i:ℤ)
    push_cast at he
    rw [show (i:ℝ)/N-p = centeredPoint p N (i:ℤ)*mesh N by linarith,abs_mul,abs_of_pos hm]
    exact mul_le_mul_of_nonneg_right hy.le hm.le
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg hf (fun i _ _ =>
    Real.rpow_nonneg (mass_nonneg hp.le hp1.le N i) ell)).trans
    (powered_outer_tail hell hp hp1 hδ hn')
  rw [show -2*ell*(N:ℝ)*δ^2 = -(2*ell)*(N:ℝ)^(1/15:ℝ) by linear_combination hδeq] at hsum
  have hscale : massScale p ell N = (2*Real.pi*v)^(ell/2)*(N:ℝ)^(ell/2) := by
    unfold massScale
    change Real.exp (ell*Real.log (2*Real.pi*(N:ℝ)*v)/2) = _
    rw [show 2*Real.pi*(N:ℝ)*v=(2*Real.pi*v)*(N:ℝ) by ring,← Real.mul_rpow (by positivity) hn.le,
      Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  have hx : C*((N:ℝ)^(1/15:ℝ))^(15*(ell/2+3))*Real.exp (-(2*ell)*(N:ℝ)^(1/15:ℝ)) ≤ 1 :=
    by simpa only [Function.comp_apply,mul_assoc,neg_mul] using hE.le
  rw [← Real.rpow_mul hn.le,show (1/15:ℝ)*(15*(ell/2+3))=ell/2+3 by ring,
    Real.rpow_add hn,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hx
  have hE' := Real.exp_pos (-(2*ell)*(N:ℝ)^(1/15:ℝ))
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg hm.le (massScale_pos _ _ _).le)).trans ?_
  rw [hscale]
  apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
  calc
    _ ≤ (1*((2*Real.pi*v)^(ell/2)*(N:ℝ)^(ell/2)))*
        ((2*(N:ℝ))*Real.exp (-(2*ell)*(N:ℝ)^(1/15:ℝ)))*(N:ℝ)^2 := by
      gcongr
      linarith
    _ = C*((N:ℝ)^(ell/2)*(N:ℝ)^3)*Real.exp (-(2*ell)*(N:ℝ)^(1/15:ℝ)) := by
      dsimp [C]
      ring
    _ ≤ 1 := hx

#print axioms normalized_outer_tail
end PoweredBinomialRatios
