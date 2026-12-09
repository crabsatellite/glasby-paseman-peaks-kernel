import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

set_option autoImplicit false
open Finset
open scoped BigOperators
namespace PoweredBinomialRatios

private noncomputable def prefixStep (q j : ℕ) : ℝ :=
  if j < q then (((q:ℝ)-j)/(2*(q:ℝ)+j+1))^2 else 0

private noncomputable def prefixProduct (q : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => prefixProduct q j * prefixStep q j

private theorem prefixStep_bounds (q j : ℕ) (hq : 0 < q) :
    0 ≤ prefixStep q j ∧ prefixStep q j ≤ 1/4 ∧
      1/4-prefixStep q j ≤ (3*(j:ℝ)+1)/(4*(q:ℝ)) := by
  have hQ : (0:ℝ) < q := by exact_mod_cast hq
  have hj0 : (0:ℝ) ≤ j := by positivity
  unfold prefixStep
  split_ifs with hj
  · let N : ℝ := (q:ℝ)-j
    let D : ℝ := 2*(q:ℝ)+j+1
    have hJ : (j:ℝ) < q := by exact_mod_cast hj
    have hN : 0 ≤ N := by dsimp [N]; linarith
    have hD : 0 < D := by dsimp [D]; positivity
    have hs : N/D ≤ 1/2 := by
      apply (div_le_iff₀ hD).mpr
      dsimp [N,D]
      linarith
    have ha : 0 ≤ N/D := div_nonneg hN hD.le
    change 0 ≤ (N/D)^2 ∧ (N/D)^2 ≤ 1/4 ∧
      1/4-(N/D)^2 ≤ (3*(j:ℝ)+1)/(4*(q:ℝ))
    refine ⟨sq_nonneg _,by nlinarith [mul_nonneg ha (show 0 ≤ 1/2-N/D by linarith)],?_⟩
    have he : 1/2 - N/D = (3*(j:ℝ)+1)/(2*D) := by
      field_simp
      dsimp [N,D]
      ring
    have hb : 1/2 - N/D ≤ (3*(j:ℝ)+1)/(4*(q:ℝ)) := by
      rw [he]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      dsimp [D]
      linarith
    nlinarith [sq_nonneg (N/D-1/2)]
  · have hJ : (q:ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_gt hj
    refine ⟨by norm_num,by norm_num,?_⟩
    apply (le_div_iff₀ (by positivity)).mpr
    linarith

private theorem prefixProduct_bounds (q j : ℕ) (hq : 0 < q) :
    0 ≤ prefixProduct q j ∧ prefixProduct q j ≤ (1/4:ℝ)^j := by
  induction j with
  | zero => simp [prefixProduct]
  | succ j ih =>
    obtain ⟨h₀,h₁,_⟩ := prefixStep_bounds q j hq
    rw [prefixProduct,pow_succ]
    exact ⟨mul_nonneg ih.1 h₀, mul_le_mul ih.2 h₁ h₀ (by positivity)⟩

private theorem prefixProduct_telescopes (q m : ℕ) :
    ∑ j ∈ range m, prefixProduct q j * (1/4-prefixStep q j) =
      1-(3/4)*(∑ j ∈ range m, prefixProduct q j)-prefixProduct q m := by
  induction m with
  | zero => simp [prefixProduct]
  | succ m ih => rw [sum_range_succ, ih, sum_range_succ, prefixProduct]; ring

private theorem weighted_quarter_sum (m : ℕ) :
    ∑ j ∈ range m, ((3*(j:ℝ)+1)*(1/4:ℝ)^j) =
      8/3-(4*(m:ℝ)+8/3)*(1/4:ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [sum_range_succ,ih,pow_succ,Nat.cast_succ]; ring

private theorem prefixProduct_sum_lower (q : ℕ) (hq : 0 < q) :
    4/3-8/(9*(q:ℝ)) ≤ ∑ j ∈ range (q+1), prefixProduct q j := by
  let Q : ℝ := q
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hz : prefixProduct q (q+1) = 0 := by simp [prefixProduct,prefixStep]
  have h := calc
    (∑ j ∈ range (q+1), prefixProduct q j*(1/4-prefixStep q j))
        ≤ ∑ j ∈ range (q+1), (1/(4*Q))*((3*(j:ℝ)+1)*(1/4:ℝ)^j) := by
      apply sum_le_sum
      intro j _
      obtain ⟨hb₀,hb₁⟩ := prefixProduct_bounds q j hq
      obtain ⟨_,hr,hr'⟩ := prefixStep_bounds q j hq
      have hE := mul_le_mul hb₁ hr' (sub_nonneg.mpr hr) (by positivity : 0 ≤ (1/4:ℝ)^j)
      exact hE.trans (by dsimp [Q]; ring_nf; exact le_rfl)
    _ = (1/(4*Q))*(8/3-(4*((q+1:ℕ):ℝ)+8/3)*(1/4:ℝ)^(q+1)) := by
      rw [← mul_sum, weighted_quarter_sum]
    _ ≤ (1/(4*Q))*(8/3) := mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (by positivity)
  rw [prefixProduct_telescopes,hz,sub_zero] at h
  have he : (1/(4*Q))*(8/3) = (3/4)*(8/(9*Q)) := by ring
  rw [he] at h
  linarith

private theorem square_down_choose (n k : ℕ) (hk : k < n) :
    (n.choose k:ℝ)^2 =
      (((k:ℝ)+1)/((n:ℝ)-k))^2*(n.choose (k+1):ℝ)^2 := by
  have hh : (n.choose (k+1):ℝ)*((k:ℝ)+1) =
      (n.choose k:ℝ)*((n:ℝ)-k) := by
    have h := Nat.choose_succ_right_eq n k
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast h
  have hD : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have he : ((k:ℝ)+1)/((n:ℝ)-k)*(n.choose (k+1):ℝ) = (n.choose k:ℝ) := by
    rw [div_mul_eq_mul_div, mul_comm ((k:ℝ)+1), div_eq_iff hD.ne']
    exact hh
  rw [← mul_pow,he]

private theorem normalized_choose_ge (q n j : ℕ) (hq : 0 < q) (hqn : q ≤ n) (hn : n ≤ 3*q)
    (hj : j ≤ q) :
    prefixProduct q j ≤ (n.choose (q-j):ℝ)^2/(n.choose q:ℝ)^2 := by
  have hc : (0:ℝ) < n.choose q := by exact_mod_cast Nat.choose_pos hqn
  induction j with
  | zero => simp [prefixProduct,hc.ne']
  | succ j ih =>
    let b := q-j-1
    have hb : b < n := by dsimp [b]; omega
    have hqj : j < q := by omega
    have he := square_down_choose n b hb
    rw [show b+1=q-j by dsimp [b]; omega] at he
    have hb' : (b:ℝ) = (q:ℝ)-j-1 := by
      dsimp [b]
      push_cast [Nat.cast_sub (show 1 ≤ q-j by omega),Nat.cast_sub (show j ≤ q by omega)]
      rfl
    rw [show q-(j+1)=b by dsimp [b]; omega, he, mul_div_assoc, prefixProduct]
    have hStep : prefixStep q j ≤ (((b:ℝ)+1)/((n:ℝ)-b))^2 := by
      unfold prefixStep
      rw [if_pos hqj, hb', sub_add_cancel]
      apply pow_le_pow_left₀
      · apply div_nonneg
        · exact sub_nonneg.mpr (by exact_mod_cast hqj.le)
        · positivity
      · apply div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hqj.le))
        · have h := show (b:ℝ) < n by exact_mod_cast hb
          linarith
        · have h := show (n:ℝ) ≤ 3*(q:ℝ) by exact_mod_cast hn
          linarith
    rw [mul_comm ((((b:ℝ)+1)/((n:ℝ)-b))^2)]
    exact mul_le_mul (ih (by omega)) hStep (prefixStep_bounds q j hq).1 (by positivity)

/-- Descending adjacent comparison in the source's original binomial
quantities. The proof is by a uniform finite sum estimate; it assumes
neither the coefficient inequality nor the peak theorem. -/
theorem square_prefix_strict_descent (n q : ℕ) (hq : 0 < q) (hqn : q < n) (hn : n ≤ 3*q) :
    ((q:ℝ)+1)*(n.choose (q+1):ℝ)^2 <
      ((n:ℝ)+1)*∑ i ∈ range (q+1), (n.choose i:ℝ)^2 := by
  let Q : ℝ := q
  let N : ℝ := n
  let B : ℝ := (n.choose q:ℝ)^2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < n)
  have hNQ : Q < N := by dsimp [Q,N]; exact_mod_cast hqn
  have hN3 : N ≤ 3*Q := by dsimp [Q,N]; exact_mod_cast hn
  have hB : 0 < B := by
    have h : 0 < (n.choose q:ℝ) := by exact_mod_cast Nat.choose_pos hqn.le
    exact sq_pos_of_pos h
  have hSum : (4/3-8/(9*Q))*B ≤ ∑ i ∈ range (q+1), (n.choose i:ℝ)^2 := by
    apply (le_div_iff₀ hB).mp
    rw [sum_div]
    refine (prefixProduct_sum_lower q hq).trans ?_
    rw [← sum_range_reflect (fun i => (n.choose i:ℝ)^2/B) (q+1)]
    apply sum_le_sum
    intro j hj
    exact normalized_choose_ge q n j hq hqn.le hn (by have := mem_range.mp hj; omega)
  have hF : (n.choose (q+1):ℝ)^2 = ((N-Q)/(Q+1))^2*B := by
    have hh := square_down_choose n q hqn
    have hd : 0 < N-Q := by linarith
    have hqq : 0 < Q+1 := by linarith
    have h' : B = (Q+1)^2*(n.choose (q+1):ℝ)^2/(N-Q)^2 := by
      simpa only [div_pow,div_mul_eq_mul_div,N,Q,B] using hh
    have h'' := (eq_div_iff (pow_ne_zero 2 hd.ne')).mp h'
    rw [div_pow,div_mul_eq_mul_div]
    apply (eq_div_iff (pow_ne_zero 2 hqq.ne')).mpr
    linarith only [h'',show (N-Q)^2*B = B*(N-Q)^2 by ring]
  by_cases hq1 : q = 1
  · subst q
    have hCases : n=2 ∨ n=3 := by omega
    rcases hCases with rfl | rfl <;> norm_num [sum_range_succ,Nat.choose]
  have h2 : 2 ≤ Q := by dsimp [Q]; exact_mod_cast (by omega : 2 ≤ q)
  have hMon : (N-Q)^2/(N+1) ≤ (2*Q)^2/(3*Q+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hfa : (2*Q)^2*(N+1)-(N-Q)^2*(3*Q+1) =
        (3*Q-N)*((N-Q)*(3*Q+1)+2*Q*(Q+1)) := by ring
    have hpr := mul_nonneg (show 0 ≤ 3*Q-N by linarith)
      (show 0 ≤ (N-Q)*(3*Q+1)+2*Q*(Q+1) by positivity)
    linarith only [hfa,hpr]
  have hLead : (2*Q)^2/((Q+1)*(3*Q+1)) < 4/3-8/(9*Q) := by
    rw [show (4:ℝ)/3-8/(9*Q) = (12*Q-8)/(9*Q) by field_simp; ring]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hp : 0 < 24*Q^2-20*Q-8 := by
      nlinarith [mul_nonneg (show 0 ≤ Q-2 by linarith) (show 0 ≤ 24*Q+28 by positivity)]
    linarith only [hp, show (12*Q-8)*((Q+1)*(3*Q+1))-(2*Q)^2*(9*Q) =
      24*Q^2-20*Q-8 by ring]
  have hU : (N-Q)^2/((Q+1)*(N+1)) < 4/3-8/(9*Q) := by
    apply lt_of_le_of_lt _ hLead
    rw [mul_comm (Q+1), div_mul_eq_div_div, mul_comm (Q+1), div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hMon (by positivity)
  have hh := (div_lt_iff₀ (by positivity : 0 < (Q+1)*(N+1))).mp hU
  have hs := mul_lt_mul_of_pos_right hh hB
  have hL : (Q+1)*(((N-Q)/(Q+1))^2*B)*(Q+1) = (N-Q)^2*B := by
    field_simp
  rw [hF]
  change (Q+1)*(((N-Q)/(Q+1))^2*B) < (N+1)*_
  apply (lt_of_mul_lt_mul_right · (by positivity : 0 ≤ Q+1))
  rw [hL]
  exact hs.trans_le (by
    have h := mul_le_mul_of_nonneg_left hSum (show 0 ≤ (Q+1)*(N+1) by positivity)
    linarith only [h,show (4/3-8/(9*Q))*((Q+1)*(N+1))*B =
      ((Q+1)*(N+1))*((4/3-8/(9*Q))*B) by ring,
      show (N+1)*(∑ i ∈ range (q+1), (n.choose i:ℝ)^2)*(Q+1) =
        ((Q+1)*(N+1))*(∑ i ∈ range (q+1), (n.choose i:ℝ)^2) by ring])

end PoweredBinomialRatios
#print axioms PoweredBinomialRatios.square_prefix_strict_descent
