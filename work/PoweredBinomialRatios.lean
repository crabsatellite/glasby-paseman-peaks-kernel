import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace PoweredBinomialRatios

noncomputable def summand (ell a : Real) (n i : Nat) : Real :=
  Real.rpow (Nat.choose n i : Real) ell * Real.rpow a (ell * (i : Real))

noncomputable def ratio (ell a : Real) (n r : Nat) : Real :=
  (Finset.sum (Finset.range (r + 1)) (fun i => summand ell a n i)) /
    (Finset.sum (Finset.range (r + 1)) (fun i => summand ell a r i))

lemma summand_pos {ell a : Real} (_hell : 0 < ell) (ha : 0 < a)
    {n i : Nat} (hi : i <= n) : 0 < summand ell a n i := by
  unfold summand
  have hchoose : 0 < (Nat.choose n i : Real) := by
    exact_mod_cast Nat.choose_pos hi
  have hbin : 0 < Real.rpow (Nat.choose n i : Real) ell :=
    Real.rpow_pos_of_pos hchoose _
  have hw : 0 < Real.rpow a (ell * (i : Real)) := Real.rpow_pos_of_pos ha _
  exact mul_pos hbin hw

lemma summand_at_zero (ell a : Real) (n : Nat) : summand ell a n 0 = 1 := by
  norm_num [summand]

lemma denominator_pos {ell a : Real} (hell : 0 < ell) (ha : 0 < a)
    {r : Nat} : 0 < Finset.sum (Finset.range (r + 1)) (fun i => summand ell a r i) := by
  refine Finset.sum_pos' ?_ ?_
  exact fun i hi => (summand_pos hell ha (Nat.le_of_lt_succ (Finset.mem_range.1 hi))).le
  exact Exists.intro 0 (And.intro (Finset.mem_range.2 (Nat.zero_lt_succ r)) (summand_pos hell ha (Nat.zero_le _)))

lemma ratio_zero {ell a : Real} (_hell : 0 < ell) (_ha : 0 < a) (n : Nat) :
    ratio ell a n 0 = 1 := by
  unfold ratio
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [summand_at_zero ell a n, summand_at_zero ell a 0]
  norm_num

lemma ratio_diagonal {ell a : Real} (hell : 0 < ell) (ha : 0 < a) (n : Nat) :
    ratio ell a n n = 1 := by
  unfold ratio
  have hden : 0 < Finset.sum (Finset.range (n + 1)) (fun i => summand ell a n i) := by
    exact denominator_pos hell ha
  exact div_self (ne_of_gt hden)

lemma ratio_pos {ell a : Real} (hell : 0 < ell) (ha : 0 < a)
    {n r : Nat} (hr : r <= n) : 0 < ratio ell a n r := by
  unfold ratio
  have hnum : 0 < Finset.sum (Finset.range (r + 1)) (fun i => summand ell a n i) := by
    refine Finset.sum_pos' ?_ ?_
    exact fun i hi => (summand_pos hell ha (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) hr)).le
    exact Exists.intro 0 (And.intro (Finset.mem_range.2 (Nat.zero_lt_succ r)) (summand_pos hell ha (Nat.zero_le _)))
  have hden : 0 < Finset.sum (Finset.range (r + 1)) (fun i => summand ell a r i) := denominator_pos hell ha
  exact div_pos hnum hden

/-- Reversing the finite cutoff index gives the literal backward-sum carrier. -/
lemma summand_sum_reverse {f : Nat -> Real} (r : Nat) :
    Finset.sum (Finset.range (r + 1)) (fun j => f (r - j)) =
      Finset.sum (Finset.range (r + 1)) f := by
  apply Finset.sum_bij (fun j _ => r - j)
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_range] at hj₁ hj₂
    omega
  · intro b hb
    simp only [Finset.mem_range] at hb
    refine ⟨r - b, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro j hj
    rfl

/-- Exact ratio factorization into the terminal numerator, denominator, and
finite backward ratios. -/
lemma ratio_factorization {ell a : Real} (hell : 0 < ell) (ha : 0 < a)
    {n r : Nat} (hr : r <= n) :
    ratio ell a n r =
      (summand ell a n r /
        Finset.sum (Finset.range (r + 1)) (fun i => summand ell a r i)) *
      Finset.sum (Finset.range (r + 1))
        (fun j => summand ell a n (r - j) / summand ell a n r) := by
  unfold ratio
  have hsrev := summand_sum_reverse (f := fun i => summand ell a n i) r
  have hsrpos : 0 < summand ell a n r := summand_pos hell ha hr
  have hdenpos : 0 < Finset.sum (Finset.range (r + 1)) (fun i => summand ell a r i) :=
    denominator_pos hell ha
  rw [← hsrev]
  field_simp [ne_of_gt hsrpos, ne_of_gt hdenpos]
  simp only [div_eq_mul_inv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [ne_of_gt hsrpos]

/-- Exact first-cutoff identity obtained by expanding the two two-term sums.
This is the literal ratio at r = 1, before any asymptotic argument. -/
lemma ratio_one (ell a : Real) (n : Nat) :
    ratio ell a n 1 =
      (1 + Real.rpow (n : Real) ell * Real.rpow a ell) /
        (1 + Real.rpow a ell) := by
  unfold ratio
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [summand, Nat.choose]
/-- Exact adjacent ratio for the powered summands.  This is the j=1 case of
backward/forward ratios used by the endpoint geometric estimate. -/
lemma summand_succ_ratio {ell a : Real} (ha : 0 < a) {n i : Nat} (hi : i < n) :
    summand ell a n (i + 1) / summand ell a n i =
      Real.rpow (((n - i : Nat) : Real) / ((i + 1 : Nat) : Real) * a) ell := by
  unfold summand
  have hmul : Real.rpow (((n - i : Nat) : Real) / ((i + 1 : Nat) : Real) * a) ell =
      Real.rpow (((n - i : Nat) : Real) / ((i + 1 : Nat) : Real)) ell * Real.rpow a ell := by
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [hmul]
  have hexp : ell * ((i + 1 : Nat) : Real) = ell * (i : Real) + ell := by
    push_cast
    ring
  rw [hexp]
  have hpow_add : Real.rpow a (ell * (i : Real) + ell) = Real.rpow a (ell * (i : Real)) * Real.rpow a ell := Real.rpow_add ha _ _
  rw [hpow_add]
  have hchoose_i : 0 < (Nat.choose n i : Real) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt hi)
  have hchoose_succ : 0 < (Nat.choose n (i + 1) : Real) := by
    exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hi)
  have hpow_i : 0 < Real.rpow a (ell * (i : Real)) := Real.rpow_pos_of_pos ha _
  have hpow_ell : 0 < Real.rpow a ell := Real.rpow_pos_of_pos ha _
  field_simp [ne_of_gt hpow_i, ne_of_gt hchoose_i, ne_of_gt hchoose_succ]
  have hdiv : Real.rpow (Nat.choose n (i + 1) : Real) ell /
      Real.rpow (Nat.choose n i : Real) ell =
      Real.rpow ((Nat.choose n (i + 1) : Real) /
        (Nat.choose n i : Real)) ell :=
    (Real.div_rpow hchoose_succ.le hchoose_i.le ell).symm
  rw [hdiv]
  congr 1
  have hchoose := Nat.choose_succ_right_eq n i
  have hcast := congrArg (fun z : Nat => (z : Real)) hchoose
  push_cast at hcast
  apply (div_eq_div_iff (ne_of_gt hchoose_i) (by positivity)).2
  simpa [mul_comm] using hcast
/-- The explicit inverse factor in the source backward product. -/
noncomputable def backwardFactor (ell a : Real) (n i : Nat) : Real :=
  (Real.rpow (((n - i : Nat) : Real) / ((i + 1 : Nat) : Real) * a) ell)⁻¹

/-- Finite product of inverse adjacent factors over the first j steps back
from r. The theorem below proves that this product is the literal summand
ratio, rather than assuming a telescoping surrogate. -/
noncomputable def backwardProduct (ell a : Real) (n r j : Nat) : Real :=
  Finset.prod (Finset.range j) (fun h => backwardFactor ell a n (r - h - 1))
/-- One-step backward ratio, stated in the inverse form used by the source
backward-product argument. -/
lemma summand_pred_ratio {ell a : Real} (hell : 0 < ell) (ha : 0 < a)
    {n i : Nat} (hi : 0 < i) (hin : i <= n) :
    summand ell a n (i - 1) / summand ell a n i =
      (Real.rpow (((n - (i - 1) : Nat) : Real) / ((i - 1 + 1 : Nat) : Real) * a) ell)⁻¹ := by
  have hi1 : i - 1 < n := by omega
  have hsucc := summand_succ_ratio (ell := ell) ha hi1
  have hpos_i : 0 < summand ell a n i := summand_pos hell ha hin
  have hpos_pred : 0 < summand ell a n (i - 1) := summand_pos hell ha (by omega)
  have hdiv : summand ell a n (i - 1) / summand ell a n i =
      (summand ell a n i / summand ell a n (i - 1))⁻¹ := by
    field_simp [ne_of_gt hpos_i, ne_of_gt hpos_pred]
  have hi_le : 1 <= i := hi
  have hi_eq : i - 1 + 1 = i := Nat.sub_add_cancel hi_le
  have hsucc' : summand ell a n i / summand ell a n (i - 1) =
      Real.rpow (((n - (i - 1) : Nat) : Real) / ((i - 1 + 1 : Nat) : Real) * a) ell := by
    simpa [hi_eq] using hsucc
  rw [hdiv, hsucc']
/-- Exact finite backward product for powered summands. -/
lemma summand_backward_product {ell a : Real} (hell : 0 < ell) (ha : 0 < a)
    {n r j : Nat} (hj : j <= r) (hr : r <= n) :
    summand ell a n (r - j) / summand ell a n r = backwardProduct ell a n r j := by
  induction j generalizing r with
  | zero =>
      have htop : 0 < summand ell a n r := summand_pos hell ha hr
      simp only [backwardProduct, Finset.range_zero, Finset.prod_empty]
      exact div_self (ne_of_gt htop)
  | succ j ih =>
      have hjr : j < r := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj
      have hpred : 0 < r - j := by omega
      have hlow : r - j <= n := by omega
      have hratio := summand_pred_ratio hell ha (n := n) (i := r - j) hpred hlow
      have hratio' : summand ell a n (r - j - 1) / summand ell a n (r - j) =
          backwardFactor ell a n (r - j - 1) := by
        simpa [backwardFactor] using hratio
      have hleft : 0 < summand ell a n (r - (j + 1)) := summand_pos hell ha (by omega)
      have hmid : 0 < summand ell a n (r - j) := summand_pos hell ha hlow
      have htop : 0 < summand ell a n r := summand_pos hell ha hr
      calc
        summand ell a n (r - (j + 1)) / summand ell a n r =
            (summand ell a n (r - (j + 1)) / summand ell a n (r - j)) *
              (summand ell a n (r - j) / summand ell a n r) := by
                field_simp [ne_of_gt hleft, ne_of_gt hmid, ne_of_gt htop]
        _ = backwardFactor ell a n (r - j - 1) * backwardProduct ell a n r j := by
              rw [show r - (j + 1) = r - j - 1 by omega, hratio', ih (r := r) (by omega) hr]
        _ = backwardProduct ell a n r (j + 1) := by
              unfold backwardProduct
              rw [Finset.prod_range_succ]
              ring
/-- Every inverse powered factor is nonnegative, including the truncated
out-of-range values where the binomial numerator vanishes. -/
lemma backwardFactor_nonneg (ell a : Real) (ha : 0 < a) (n i : Nat) :
    0 <= backwardFactor ell a n i := by
  unfold backwardFactor
  apply inv_nonneg.mpr
  apply Real.rpow_nonneg
  positivity

/-- The inverse factor is positive while its binomial numerator is nonzero. -/
lemma backwardFactor_pos (ell a : Real) (ha : 0 < a) (n i : Nat) (hi : i < n) :
    0 < backwardFactor ell a n i := by
  have hni : 0 < n - i := Nat.sub_pos_of_lt hi
  have hbase : 0 < ((n - i : Nat) : Real) / ((i + 1 : Nat) : Real) * a := by
    positivity
  unfold backwardFactor
  apply inv_pos.mpr
  exact Real.rpow_pos_of_pos hbase _

/-- The unpowered endpoint base decreases with the index. -/
lemma backwardFactor_mono_base {a : Real} (ha : 0 < a)
    {n i k : Nat} (hik : i <= k) (hk : k < n) :
    ((n - k : Nat) : Real) / ((k + 1 : Nat) : Real) * a <=
      ((n - i : Nat) : Real) / ((i + 1 : Nat) : Real) * a := by
  have hi_n : i <= n := le_trans hik (Nat.le_of_lt hk)
  have hnum : (n - k : Nat) <= (n - i : Nat) := Nat.sub_le_sub_left hik n
  have hnumR : ((n - k : Nat) : Real) <= ((n - i : Nat) : Real) := by
    exact_mod_cast hnum
  have hden_i : 0 < ((i + 1 : Nat) : Real) := by positivity
  have hden_k : 0 < ((k + 1 : Nat) : Real) := by positivity
  have hcross : ((n - k : Nat) : Real) * ((i + 1 : Nat) : Real) <=
      ((n - i : Nat) : Real) * ((k + 1 : Nat) : Real) := by
    have hcast_k : ((n - k : Nat) : Real) = (n : Real) - (k : Real) := by
      rw [Nat.cast_sub (Nat.le_of_lt hk)]
    have hcast_i : ((n - i : Nat) : Real) = (n : Real) - (i : Real) := by
      rw [Nat.cast_sub hi_n]
    push_cast
    nlinarith [hik]
  have hdiv : ((n - k : Nat) : Real) / ((k + 1 : Nat) : Real) <=
      ((n - i : Nat) : Real) / ((i + 1 : Nat) : Real) := by
    exact (div_le_div_iff₀ hden_k hden_i).2 hcross
  exact (mul_le_mul_of_nonneg_right hdiv (le_of_lt ha))

/-- Inverse powered factors increase along the endpoint tail. -/
lemma backwardFactor_mono {ell a : Real} (hell : 0 < ell) (ha : 0 < a)
    {n i k : Nat} (hik : i <= k) (hk : k < n) :
    backwardFactor ell a n i <= backwardFactor ell a n k := by
  unfold backwardFactor
  have hbase_ik : ((n - k : Nat) : Real) / ((k + 1 : Nat) : Real) * a <=
      ((n - i : Nat) : Real) / ((i + 1 : Nat) : Real) * a := by
    exact backwardFactor_mono_base ha hik hk
  have hbase_k_pos : 0 < ((n - k : Nat) : Real) / ((k + 1 : Nat) : Real) * a := by
    have hnk : 0 < n - k := Nat.sub_pos_of_lt hk
    positivity
  have hrpow : Real.rpow (((n - k : Nat) : Real) / ((k + 1 : Nat) : Real) * a) ell <=
      Real.rpow (((n - i : Nat) : Real) / ((i + 1 : Nat) : Real) * a) ell := by
    exact Real.rpow_le_rpow (le_of_lt hbase_k_pos) hbase_ik (le_of_lt hell)
  have hpow_i_pos : 0 < Real.rpow (((n - i : Nat) : Real) / ((i + 1 : Nat) : Real) * a) ell := by
    have hni : 0 < n - i := Nat.sub_pos_of_lt (lt_of_le_of_lt hik hk)
    exact Real.rpow_pos_of_pos (by positivity) _
  have hpow_k_pos : 0 < Real.rpow (((n - k : Nat) : Real) / ((k + 1 : Nat) : Real) * a) ell := by
    exact Real.rpow_pos_of_pos hbase_k_pos _
  exact (inv_le_inv₀ hpow_i_pos hpow_k_pos).2 hrpow

/-- The boundary inverse factor has the paper's explicit endpoint form. -/
lemma backwardFactor_endpoint (ell a : Real) (ha : 0 < a)
    {n r : Nat} (hr : 0 < r) (hrn : r <= n) :
    backwardFactor ell a n (r - 1) =
      Real.rpow (((r : Nat) : Real) / ((n - r + 1 : Nat) : Real) / a) ell := by
  have hsub : n - (r - 1) = n - r + 1 := by omega
  have hnr : 0 < n - r + 1 := by omega
  have hF' : 0 <= (((n - (r - 1) : Nat) : Real) /
      ((r - 1 + 1 : Nat) : Real) * a) := by positivity
  unfold backwardFactor
  calc
    (Real.rpow (((n - (r - 1) : Nat) : Real) / ((r - 1 + 1 : Nat) : Real) * a) ell)⁻¹ =
        Real.rpow ((((n - (r - 1) : Nat) : Real) / ((r - 1 + 1 : Nat) : Real) * a)⁻¹) ell :=
      (Real.inv_rpow hF' ell).symm
    _ = Real.rpow (((r : Nat) : Real) / ((n - r + 1 : Nat) : Real) / a) ell := by
      congr 1
      rw [hsub]
      have hr1 : r - 1 + 1 = r :=
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hr))
      rw [hr1]
      field_simp

/-- The endpoint factor is below one whenever its explicit base is below one. -/
lemma backwardFactor_endpoint_lt_one {ell a : Real} (hell : 0 < ell) (ha : 0 < a)
    {n r : Nat} (hr : 0 < r) (hrn : r <= n)
    (hbase : ((r : Nat) : Real) / ((n - r + 1 : Nat) : Real) / a < 1) :
    backwardFactor ell a n (r - 1) < 1 := by
  rw [backwardFactor_endpoint ell a ha hr hrn]
  have hbase_nonneg : 0 <= ((r : Nat) : Real) / ((n - r + 1 : Nat) : Real) / a := by
    positivity
  have hpow := Real.rpow_lt_rpow hbase_nonneg hbase hell
  simpa using hpow

/-- The finite backward product is bounded by the endpoint factor raised to
its length, the exact finite precursor to the geometric tail estimate. -/
lemma backwardProduct_le_endpoint_pow {ell a : Real} (hell : 0 < ell) (ha : 0 < a)
    {n r j : Nat} (hrpos : 0 < r) (hj : j <= r) (hr : r <= n) :
    backwardProduct ell a n r j <= backwardFactor ell a n (r - 1) ^ j := by
  induction j generalizing r with
  | zero => simp [backwardProduct]
  | succ j ih =>
      have hjr : j < r := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj
      have hidx : r - j - 1 <= r - 1 := by omega
      have hidx_lt : r - j - 1 < n := by omega
      have hq_lt : r - 1 < n := by omega
      have hfac_nonneg := backwardFactor_nonneg ell a ha n (r - j - 1)
      have hfac_le := backwardFactor_mono hell ha hidx hq_lt
      have hprev := ih (r := r) hrpos (by omega) hr
      unfold backwardProduct at *
      rw [Finset.prod_range_succ, pow_succ]
      calc
        (Finset.prod (Finset.range j) (fun h => backwardFactor ell a n (r - h - 1))) *
              backwardFactor ell a n (r - j - 1) <=
            (backwardFactor ell a n (r - 1) ^ j) * backwardFactor ell a n (r - j - 1) :=
          mul_le_mul_of_nonneg_right hprev hfac_nonneg
        _ <= (backwardFactor ell a n (r - 1) ^ j) * backwardFactor ell a n (r - 1) :=
          mul_le_mul_of_nonneg_left hfac_le
            (pow_nonneg (backwardFactor_nonneg ell a ha n (r - 1)) j)
/-- A nonnegative finite product whose factors are uniformly bounded by q is
bounded by the corresponding geometric power. -/
lemma finset_range_prod_le_pow {f : Nat -> Real} {q : Real}
    (hf_nonneg : forall i : Nat, 0 <= f i)
    (hf_le : forall i : Nat, f i <= q)
    (hq : 0 <= q) (j : Nat) :
    Finset.prod (Finset.range j) f <= q ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.prod_range_succ, pow_succ]
      calc
        (Finset.prod (Finset.range j) f) * f j <= q ^ j * f j :=
          mul_le_mul_of_nonneg_right ih (hf_nonneg j)
        _ <= q ^ j * q :=
          mul_le_mul_of_nonneg_left (hf_le j) (pow_nonneg hq j)
/-- Exact finite geometric sum, used before passing to the infinite tail. -/
lemma geometric_sum_range {q : Real} (hq : q ≠ 1) (m : Nat) :
    (Finset.sum (Finset.range m) (fun j => q ^ j)) = (1 - q ^ m) / (1 - q) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp [hq]
      ring

/-- Every finite nonnegative geometric partial sum is bounded by its infinite
sum whenever the ratio lies in [0,1). -/
lemma geometric_sum_range_le {q : Real} (hq : 0 <= q) (hql : q < 1) (m : Nat) :
    Finset.sum (Finset.range m) (fun j => q ^ j) <= 1 / (1 - q) := by
  rw [geometric_sum_range (ne_of_lt hql)]
  have hden : 0 < 1 - q := by linarith
  have hpow : 0 <= q ^ m := pow_nonneg hq m
  apply (div_le_div_iff_of_pos_right hden).2
  nlinarith

/-- The finite backward endpoint sum is bounded by the corresponding geometric
sum under the explicit contraction condition from the manuscript. -/
lemma backward_sum_le_geometric {ell a : Real} (hell : 0 < ell) (ha : 0 < a)
    {n r : Nat} (hr : 0 < r) (hrn : r <= n)
    (hbase : ((r : Nat) : Real) / ((n - r + 1 : Nat) : Real) / a < 1) :
    Finset.sum (Finset.range (r + 1))
        (fun j => summand ell a n (r - j) / summand ell a n r) <=
      1 / (1 - backwardFactor ell a n (r - 1)) := by
  have hq_nonneg : 0 <= backwardFactor ell a n (r - 1) :=
    backwardFactor_nonneg ell a ha n (r - 1)
  have hq_lt : backwardFactor ell a n (r - 1) < 1 :=
    backwardFactor_endpoint_lt_one hell ha hr hrn hbase
  have hratio_sum :
      Finset.sum (Finset.range (r + 1))
          (fun j => summand ell a n (r - j) / summand ell a n r) =
        Finset.sum (Finset.range (r + 1))
          (fun j => backwardProduct ell a n r j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < r + 1 := Finset.mem_range.1 hj
    have hjr : j <= r := by omega
    exact summand_backward_product hell ha hjr hrn
  rw [hratio_sum]
  calc
    Finset.sum (Finset.range (r + 1)) (fun j => backwardProduct ell a n r j) <=
        Finset.sum (Finset.range (r + 1))
          (fun j => backwardFactor ell a n (r - 1) ^ j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < r + 1 := Finset.mem_range.1 hj
      have hjr : j <= r := by omega
      exact backwardProduct_le_endpoint_pow hell ha hr hjr hrn
    _ <= 1 / (1 - backwardFactor ell a n (r - 1)) :=
      geometric_sum_range_le hq_nonneg hq_lt (r + 1)

/-- Combining the exact factorization with the geometric endpoint sum gives a
source-faithful finite endpoint upper bound for the ratio itself. -/
lemma ratio_endpoint_upper_bound {ell a : Real} (hell : 0 < ell) (ha : 0 < a)
    {n r : Nat} (hr : 0 < r) (hrn : r <= n)
    (hbase : ((r : Nat) : Real) / ((n - r + 1 : Nat) : Real) / a < 1) :
    ratio ell a n r <=
      (summand ell a n r /
        Finset.sum (Finset.range (r + 1)) (fun i => summand ell a r i)) *
      (1 / (1 - backwardFactor ell a n (r - 1))) := by
  rw [ratio_factorization hell ha hrn]
  have hsum := backward_sum_le_geometric hell ha hr hrn hbase
  have hleft : 0 <= summand ell a n r /
      Finset.sum (Finset.range (r + 1)) (fun i => summand ell a r i) := by
    exact le_of_lt (div_pos (summand_pos hell ha hrn) (denominator_pos hell ha))
  exact mul_le_mul_of_nonneg_left hsum hleft

/-- Convergent geometric tail identity used by the endpoint estimate. -/
lemma geometric_tsum_real {q : Real} (hq : 0 <= q) (hql : q < 1) :
    (∑' j : Nat, q ^ j) = 1 / (1 - q) := by
  have hnorm : ‖q‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hql
  simpa [one_div] using (tsum_geometric_of_norm_lt_one hnorm)
/-- The numerical sanity check in equation (1.5) of the manuscript. -/
theorem example_values :
    ratio 2 1 5 0 = 1 /\
    ratio 2 1 5 1 = 13 /\
    ratio 2 1 5 2 = 21 /\
    ratio 2 1 5 3 = (113 : Real) / 10 /\
    ratio 2 1 5 4 = (251 : Real) / 70 /\
    ratio 2 1 5 5 = 1 := by
  norm_num [ratio, summand, Finset.sum_range_succ, Real.rpow_natCast, Nat.choose]
#print axioms summand_pos
#print axioms denominator_pos
#print axioms ratio_zero
#print axioms ratio_diagonal
#print axioms ratio_pos

end PoweredBinomialRatios







