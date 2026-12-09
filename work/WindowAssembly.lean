import LatticeTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def centeredPoint (p : ℝ) (N : ℕ) (n : ℤ) : ℝ :=
  mesh N*((n:ℝ)-(N:ℝ)*p)

lemma centeredPoint_relation {p : ℝ} {N : ℕ} (hN : 0 < N) (n : ℤ) :
    (n:ℝ)/(N:ℝ) = p+centeredPoint p N n * mesh N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hE := mesh_sq_relation hn
  unfold centeredPoint
  apply (div_eq_iff hn.ne').mpr
  linear_combination -((n:ℝ)-(N:ℝ)*p)*hE

theorem eventually_integer_window_inside {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℤ, |centeredPoint p N n| ≤ radius N → 0 ≤ n ∧ n ≤ N := by
  have hc : 0 < centralC p := div_pos (lt_min hp (sub_pos.mpr hp1)) (by norm_num)
  have hshift := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const hc
  filter_upwards [eventually_ge_atTop (1:ℕ),hshift] with N hN hS
  intro n hn
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have h := abs_le.mp ((central_shift_bound hN' hn).trans hS.le)
  have hm₁ : centralC p ≤ p/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hm₂ : centralC p ≤ (1-p)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hRel := centeredPoint_relation (p := p) (show 0<N by omega) n
  have hL : 0 ≤ (n:ℝ)/(N:ℝ) := by linarith [h.1]
  have hU : (n:ℝ)/(N:ℝ) ≤ 1 := by linarith [h.2]
  constructor
  · exact_mod_cast (show 0 ≤ (n:ℝ) by simpa only [zero_mul] using (le_div_iff₀ hN').mp hL)
  · exact_mod_cast ((div_le_one hN').mp hU)

theorem window_sum_eq_lattice_tsum {p : ℝ} {N : ℕ}
    (hinside : ∀ n : ℤ, |centeredPoint p N n| ≤ radius N → 0 ≤ n ∧ n ≤ N)
    (f : ℝ → ℝ) :
    (∑ i ∈ (range (N+1)).filter (fun i : ℕ => |centeredPoint p N i| ≤ radius N),
      f (centeredPoint p N i)) =
      ∑' n : ℤ, if |centeredPoint p N n| ≤ radius N then f (centeredPoint p N n) else 0 := by
  let A := (range (N+1)).filter (fun i : ℕ => |centeredPoint p N i| ≤ radius N)
  let E : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
  rw [tsum_eq_sum (s := A.map E)]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i hi
    exact (if_pos (Finset.mem_filter.mp hi).2).symm
  · intro n hn
    apply if_neg
    intro hp'
    obtain ⟨h0,h1⟩ := hinside n hp'
    have he : (n.toNat:ℤ)=n := Int.toNat_of_nonneg h0
    apply hn
    apply Finset.mem_map.mpr
    refine ⟨n.toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩,he⟩
    · have hcast : (n.toNat:ℤ) ≤ (N:ℤ) := by rwa [he]
      exact Nat.lt_succ_iff.mpr (by exact_mod_cast hcast)
    · simpa only [he] using hp'

#print axioms eventually_integer_window_inside
#print axioms window_sum_eq_lattice_tsum
end PoweredBinomialRatios

open Filter Finset Polynomial MeasureTheory
open scoped Topology SchwartzMap FourierTransform
namespace PoweredBinomialRatios

theorem gaussian_window_integral_error {b : ℝ} (hb : 0 < b) (P : ℝ[X]) (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      |mesh N * (∑ i ∈ (Finset.range (N+1)).filter (fun i : ℕ => |centeredPoint p N i| ≤ radius N),
        polynomialGaussian b P (centeredPoint p N i))-(∫ y : ℝ, polynomialGaussian b P y)| ≤
        K/(N:ℝ)^2 := by
  obtain ⟨C,hC,hTail⟩ := gaussian_lattice_tail_decay hb P 30
  obtain ⟨D,hD,hFourier⟩ := gaussian_polynomial_real_lattice_via_fourier hb P (k := 4) (by decide)
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_integer_window_inside hp hp1] with N hN hinside
  have hN' : (1:ℝ)≤N := by exact_mod_cast hN
  have hn : (0:ℝ)<N := by linarith
  have hh := mesh_pos hn
  have hhl : mesh N ≤ 1 := by
    unfold mesh
    exact Real.rpow_le_one_of_one_le_of_nonpos hN' (by norm_num)
  have hRn : 0 < radius N := by unfold radius; positivity
  have hmesh4 : mesh N^4=1/(N:ℝ)^2 := by
    unfold mesh
    rw [← Real.rpow_natCast,← Real.rpow_mul hn.le,show -(1/2:ℝ)*(4:ℕ)=(-(2:ℕ):ℝ) by norm_num,
      Real.rpow_neg hn.le,Real.rpow_natCast,one_div]
  have hrad : radius N^(2*30)=(N:ℝ)^2 := by
    unfold radius
    rw [← Real.rpow_natCast,← Real.rpow_mul hn.le,show (1/30:ℝ)*(↑(2*30:ℕ))=(2:ℕ) by norm_num,
      Real.rpow_natCast]
  let x := -(N:ℝ)*p
  let F := fun n : ℤ => polynomialGaussian b P (centeredPoint p N n)
  let G := fun n : ℤ => if |centeredPoint p N n| ≤ radius N then F n else 0
  let B := fun n : ℤ => if radius N < |centeredPoint p N n| then |F n| else 0
  have hpoint (n : ℤ) : centeredPoint p N n = mesh N*(x+n) := by
    unfold centeredPoint x
    ring
  have hF : Summable F := (lattice_gaussian_summable hb hh P x).congr fun n => by dsimp [F]; rw [hpoint]
  have hG : Summable G := by
    let A := (Finset.range (N+1)).map (⟨Int.ofNat,Int.ofNat_injective⟩ : ℕ ↪ ℤ)
    apply summable_of_ne_finset_zero (s := A)
    intro n hn'
    by_cases hy : |centeredPoint p N n| ≤ radius N
    · obtain ⟨h0,h1⟩ := hinside n hy
      have hcast := Int.toNat_of_nonneg h0
      apply False.elim
      apply hn'
      apply Finset.mem_map.mpr
      refine ⟨n.toNat, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ?_),hcast⟩
      have hc : (n.toNat:ℤ) ≤ (N:ℤ) := by rwa [hcast]
      exact_mod_cast hc
    · exact if_neg hy
  have hB : Summable B := by
    have hEq (n : ℤ) : B n = |G n-F n| := by
      dsimp [B,G]
      by_cases hw : |centeredPoint p N n| ≤ radius N
      · simp [hw,not_lt.mpr hw]
      · simp [hw,lt_of_not_ge hw]
    have hFn : Summable (fun n => |F n|) := by
      let g := polynomialGaussianSchwartz hb (1+P^2)
      have hsum := lattice_gaussian_summable hb hh (1+P^2) x
      apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ hsum
      intro n
      rw [← hpoint]
      exact gaussian_abs_polynomial_majorant P _
    have hGnorm : Summable (fun n => |G n|) := by
      apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ hFn
      intro n
      dsimp [G]
      split_ifs <;> simp
    have hm := hGnorm.add hFn
    apply Summable.of_nonneg_of_le (fun n => by rw [hEq]; positivity) _ hm
    intro n
    rw [hEq]
    exact abs_sub _ _
  have htail := hTail (mesh N) hh hhl x (radius N) hRn
  simp_rw [← hpoint] at htail
  rw [hrad] at htail
  have he := hFourier (mesh N) hh x
  simp_rw [← hpoint] at he
  rw [hmesh4] at he
  have hclose : |mesh N*(∑' n, G n)-mesh N*(∑' n, F n)| ≤ C/(N:ℝ)^2 := by
    rw [← mul_sub, ← hG.tsum_sub hF, abs_mul, abs_of_pos hh]
    refine (mul_le_mul_of_nonneg_left ?_ hh.le).trans htail
    have hnorm (n : ℤ) : ‖G n-F n‖=B n := by
      rw [Real.norm_eq_abs]
      dsimp [G,B]
      by_cases hw : |centeredPoint p N n| ≤ radius N
      · simp [hw,not_lt.mpr hw]
      · simp [hw,lt_of_not_ge hw]
    have hsum : Summable (fun n => ‖G n-F n‖) := by simpa only [hnorm] using hB
    have h := norm_tsum_le_tsum_norm hsum
    simpa only [Real.norm_eq_abs,hnorm,← Real.norm_eq_abs] using h
  rw [window_sum_eq_lattice_tsum hinside]
  change |mesh N*(∑' n,G n)-(∫ y : ℝ, polynomialGaussian b P y)| ≤ _
  calc
    _ ≤ |mesh N*(∑' n,G n)-mesh N*(∑' n,F n)|+
        |mesh N*(∑' n,F n)-(∫ y : ℝ, polynomialGaussian b P y)| := abs_sub_le _ _ _
    _ ≤ _ := (add_le_add hclose he).trans_eq (by ring)

#print axioms gaussian_window_integral_error
end PoweredBinomialRatios
