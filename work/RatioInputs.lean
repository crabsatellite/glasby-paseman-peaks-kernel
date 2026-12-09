import FullSum
import EndpointSum
import SquareQuotient

open Finset Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def binomP (a : ℝ) := a/(1+a)

lemma binomP_pos {a : ℝ} (ha : 0 < a) : 0 < binomP a := by unfold binomP; positivity

lemma binomP_lt_one {a : ℝ} (ha : 0 < a) : binomP a < 1 := by
  unfold binomP
  apply (div_lt_one (by positivity)).mpr
  linarith

lemma binomialMass_tilt {a : ℝ} (ha : 0 < a) {N i : ℕ} (hi : i ≤ N) :
    binomialMass (binomP a) N i = (N.choose i:ℝ)*a^i/(1+a)^N := by
  have h : 1-binomP a = 1/(1+a) := by
    unfold binomP
    field_simp; ring
  unfold binomialMass
  rw [h,binomP,div_pow,one_div_pow]
  rw [show (1+a)^N = (1+a)^i*(1+a)^(N-i) by rw [←pow_add,Nat.add_sub_cancel' hi]]
  have hd : (1+a:ℝ) ≠ 0 := by positivity
  field_simp [hd]

lemma summand_tilt {a ell : ℝ} (ha : 0 < a) {N i : ℕ} (hi : i ≤ N) :
    summand ell a N i = (1+a)^(ell*(N:ℝ))*(binomialMass (binomP a) N i)^ell := by
  have hA : 0 < 1+a := by positivity
  rw [binomialMass_tilt ha hi]
  have hc : 0 ≤ (N.choose i:ℝ) := by positivity
  change ((N.choose i:ℝ)^ell)*a^(ell*(i:ℝ)) =
    (1+a)^(ell*(N:ℝ))*(((N.choose i:ℝ)*a^i)/(1+a)^N)^ell
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hc (by positivity),
    ← Real.rpow_natCast a i, ← Real.rpow_mul ha.le, ← Real.rpow_natCast (1+a) N,
    ← Real.rpow_mul hA.le]
  rw [mul_comm (i:ℝ) ell, mul_comm (N:ℝ) ell]
  have hpos : 0 < (1+a)^(ell*(N:ℝ)) := by positivity
  field_simp [hpos.ne']

theorem denominator_tilt {a ell : ℝ} (ha : 0 < a) (r : ℕ) :
    fullSum ell a r = (1+a)^(ell*(r:ℝ))*
      (∑ i ∈ Finset.range (r+1), (binomialMass (binomP a) r i)^ell) := by
  unfold fullSum rowPrefix
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi =>
    summand_tilt ha (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem denominator_expansion {a ell : ℝ} (ha : 0 < a) (hell : 0 < ell) :
    let v := binomP a*(1-binomP a)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℕ in atTop, ∃ E : ℝ,
      |E| ≤ C/(r:ℝ)^2 ∧
      fullSum ell a r =
        (1+a)^(ell*(r:ℝ))*((2*Real.pi*(r:ℝ)*v)^(-(ell-1)/2)/Real.sqrt ell)*
          (1+kappa ell v/(r:ℝ)+E) := by
  obtain ⟨C,hC,h⟩ :=
    powered_binomial_fullsum_expansion (binomP_pos ha) (binomP_lt_one ha) hell
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨E,hE,h⟩ := hr
  refine ⟨E,hE,?_⟩
  rw [denominator_tilt ha,h]
  ring

#print axioms denominator_expansion
end PoweredBinomialRatios
