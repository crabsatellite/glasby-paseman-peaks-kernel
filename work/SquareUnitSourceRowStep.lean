import SquareUnitSourceRecurrence

set_option autoImplicit false
open Finset
namespace PoweredBinomialRatios

/-- The binomial factor used in Byun–Poznanović, Lemma 2.3, with
the common denominator cleared before squaring. -/
theorem square_source_row_choose (m i : ℕ) (hi : i ≤ m+1) :
    ((m:ℝ)+1)^2 * (m.choose i:ℝ)^2 =
      ((m:ℝ)+1-i)^2 * ((m+1).choose i:ℝ)^2 := by
  have h : (m.choose i:ℝ)*((m:ℝ)+1) =
      ((m+1).choose i:ℝ)*((m:ℝ)+1-i) := by
    exact_mod_cast Nat.choose_mul_succ_eq m i
  rw [← mul_pow, ← mul_pow]
  rw [mul_comm ((m:ℝ)+1), mul_comm ((m:ℝ)+1-i), h]

/-- Lemma 2.3: the same real comparison factor is used on both rows.
The factor used in (2.9) is (r+1)/(3r+1), not (r+1)/(m+1). -/
theorem square_source_row_step (m r : ℕ) (hr : r+1 ≤ m) (N : ℝ)
    (h : N*((m+1).choose (r+1):ℝ)^2 <
      ∑ i ∈ range (r+1), ((m+1).choose i:ℝ)^2) :
    N*(m.choose (r+1):ℝ)^2 <
      ∑ i ∈ range (r+1), (m.choose i:ℝ)^2 := by
  let A : ℝ := (m:ℝ)+1
  let d : ℝ := (m:ℝ)-r
  let S : ℝ := ∑ i ∈ range (r+1), ((m+1).choose i:ℝ)^2
  let T : ℝ := ∑ i ∈ range (r+1), (m.choose i:ℝ)^2
  let B : ℝ := ((m+1).choose (r+1):ℝ)^2
  let C : ℝ := (m.choose (r+1):ℝ)^2
  have hd : 0 < d := by dsimp [d]; exact sub_pos.mpr (by exact_mod_cast (show r < m by omega))
  have hC : A^2*C = d^2*B := by
    dsimp [A,C,d,B]
    rw [square_source_row_choose m (r+1) (by omega), Nat.cast_add, Nat.cast_one]
    ring
  have hT : d^2*S ≤ A^2*T := by
    dsimp [S,T]
    simp only [mul_sum]
    apply sum_le_sum
    intro i hi
    have hir : i ≤ r := by have := mem_range.mp hi; omega
    rw [show A^2*(m.choose i:ℝ)^2 =
          ((m:ℝ)+1-i)^2*((m+1).choose i:ℝ)^2 by
        dsimp [A]; exact square_source_row_choose m i (by omega)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ hd.le
    dsimp [d]
    linarith [(by exact_mod_cast hir : (i:ℝ) ≤ r)]
  change N*C < T
  apply (lt_of_mul_lt_mul_left · (sq_nonneg A))
  calc
    A^2*(N*C) = d^2*(N*B) := by
      rw [← mul_assoc, mul_comm (A^2), mul_assoc, hC]
      ring
    _ < d^2*S := mul_lt_mul_of_pos_left h (sq_pos_of_pos hd)
    _ ≤ A^2*T := hT

#print axioms square_source_row_choose
#print axioms square_source_row_step
end PoweredBinomialRatios
