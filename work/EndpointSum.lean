import EndpointUniform

open Finset
namespace PoweredBinomialRatios

noncomputable def endpointTerm (ell a : ℝ) (n r j : ℕ) : ℝ :=
  if j ≤ r then backwardProduct ell a n r j else 0

noncomputable def endpointConst (ell c : ℝ) : ℝ :=
  (16*ell^2+4*ell)/c^2 + 4*(1+2*ell/c)/c^2

lemma endpointLinear_coarse {ell c : ℝ} (hell : 0 ≤ ell) (hc : 0 < c)
    {n r j : ℕ} (hr : r < n)
    (h₁ : c*(n:ℝ) ≤ r) (h₂ : c*(n:ℝ) ≤ (n:ℝ)-(r:ℝ)) :
    0 ≤ endpointLinear ell n r j ∧ endpointLinear ell n r j ≤ (2*ell/c)*(j:ℝ)^2 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hcn : c ≤ c*(n:ℝ) := by nlinarith
  have hR := hc.trans_le (hcn.trans h₁)
  have hD := hc.trans_le (hcn.trans h₂)
  unfold endpointLinear
  constructor
  · apply mul_nonneg hell
    apply Finset.sum_nonneg
    intro h _
    unfold endpointX endpointY
    positivity
  · have hS : (∑ h ∈ range j, (endpointX r h+endpointY n r h)) ≤ (j:ℝ)*(2*(j:ℝ)/c) := by
      calc
        _ ≤ ∑ _h ∈ range j, 2*(j:ℝ)/c := by
          apply Finset.sum_le_sum
          intro h hh
          have hh' := Finset.mem_range.mp hh
          have hJ : (h:ℝ)+1 ≤ j := by exact_mod_cast hh'
          unfold endpointX endpointY
          have ha : (h:ℝ)/(r:ℝ) ≤ (j:ℝ)/c :=
            (div_le_div_of_nonneg_right (by linarith) hR.le).trans
              (div_le_div_of_nonneg_left (by positivity) hc (hcn.trans h₁))
          have hb : ((h:ℝ)+1)/((n:ℝ)-(r:ℝ)) ≤ (j:ℝ)/c :=
            (div_le_div_of_nonneg_right hJ hD.le).trans
              (div_le_div_of_nonneg_left (by positivity) hc (hcn.trans h₂))
          exact (add_le_add ha hb).trans_eq (by ring)
        _ = _ := by simp
    exact (mul_le_mul_of_nonneg_left hS hell).trans_eq (by ring)

theorem endpoint_product_full_error {ell a c : ℝ} (hell : 0 ≤ ell) (ha : 0 < a)
    (hc : 0 < c) {n r : ℕ} (hr : r < n)
    (h₁ : c*(n:ℝ) ≤ r) (h₂ : c*(n:ℝ) ≤ (n:ℝ)-(r:ℝ)) (j : ℕ) :
    |endpointTerm ell a n r j - endpointQ ell a n r ^ j * (1-endpointLinear ell n r j)| ≤
      endpointQ ell a n r ^ j * (endpointConst ell c * ((j:ℝ)+1)^4 / (n:ℝ)^2) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr : (r:ℝ) < n := by exact_mod_cast hr
  have hq : 0 ≤ endpointQ ell a n r ^ j := by unfold endpointQ; positivity
  have hC₁ : 0 ≤ (16*ell^2+4*ell)/c^2 := by positivity
  have hC₂ : 0 ≤ 4*(1+2*ell/c)/c^2 := by positivity
  by_cases hjcut : 2*(j:ℝ) ≤ c*(n:ℝ)
  · have hj : j ≤ r := by
      have hcj : (j:ℝ) ≤ r := by linarith [show (0:ℝ) ≤ j by positivity]
      exact_mod_cast hcj
    simp only [endpointTerm, if_pos hj]
    refine (endpoint_product_compact_bound hell ha hc hr hj h₁ h₂ hjcut).trans ?_
    unfold endpointConst
    gcongr
    linarith
  · have hj' : c*(n:ℝ) < 2*(j:ℝ) := lt_of_not_ge hjcut
    have hjpos : 0 < j := by
      have h : (0:ℝ) < j := by linarith [mul_pos hc hn]
      exact_mod_cast h
    have hjone : (1:ℝ) ≤ j := by exact_mod_cast hjpos
    let u := if j ≤ r then Real.exp (endpointLog ell n r j) else 0
    have hu₀ : 0 ≤ u := by dsimp [u]; split_ifs <;> positivity
    have hu₁ : u ≤ 1 := by
      dsimp [u]
      split_ifs with hj
      · exact Real.exp_le_one_iff.mpr (endpointLog_nonpos hell hr hj)
      · norm_num
    have hu : endpointTerm ell a n r j = endpointQ ell a n r ^ j * u := by
      unfold endpointTerm u
      split_ifs with hj
      · exact backwardProduct_normalize ha hr hj
      · rw [mul_zero]
    rw [hu, ← mul_sub, abs_mul, abs_of_nonneg hq]
    apply mul_le_mul_of_nonneg_left _ hq
    obtain ⟨hl₀,hl₁⟩ := endpointLinear_coarse hell hc hr h₁ h₂ (j := j)
    have hb : |u-(1-endpointLinear ell n r j)| ≤ (1+2*ell/c)*(j:ℝ)^2 := by
      have hsq : 1 ≤ (j:ℝ)^2 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    refine hb.trans ?_
    have hsq : (c*(n:ℝ))^2 ≤ (2*(j:ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) hj'.le _
    have hpow : (j:ℝ)^4 ≤ ((j:ℝ)+1)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hnonneg : 0 ≤ 1+2*ell/c := by positivity
    have hcomp : (1+2*ell/c)*(j:ℝ)^2*(n:ℝ)^2 ≤
        4*(1+2*ell/c)/c^2 * ((j:ℝ)+1)^4 := by
      rw [show 4*(1+2*ell/c)/c^2 * ((j:ℝ)+1)^4 =
        (4*(1+2*ell/c)*((j:ℝ)+1)^4)/c^2 by ring]
      apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
      calc
        _ = ((1+2*ell/c)*(j:ℝ)^2)*(c*(n:ℝ))^2 := by ring
        _ ≤ ((1+2*ell/c)*(j:ℝ)^2)*(2*(j:ℝ))^2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4*(1+2*ell/c)*(j:ℝ)^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
    refine hcomp.trans ?_
    unfold endpointConst
    rw [add_mul]
    exact le_add_of_nonneg_left (mul_nonneg hC₁ (by positivity))

#print axioms endpoint_product_full_error
end PoweredBinomialRatios

open Finset
namespace PoweredBinomialRatios

lemma summable_geometric_shifted_four {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun j : ℕ => ((j:ℝ)+1)^4*q^j) := by
  have hn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq]
  have h (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k hn
  refine ((((h 4).add ((h 3).mul_left 4)).add ((h 2).mul_left 6)).add
    (((h 1).mul_left 4).add (h 0))).congr (fun j => ?_)
  ring

theorem endpoint_logarithmic_tail {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hq₁ : q₀ < 1) :
    ∃ L > 0, ∃ C ≥ 0, ∀ n : ℕ, 0 < n → ∀ q ∈ Set.Icc 0 q₀,
      (∑' j : ℕ, if L*Real.log (n:ℝ)<(j:ℝ) then ((j:ℝ)+1)^4*q^j else 0)
        ≤ C/(n:ℝ)^3 := by
  let Q := (q₀+1)/2
  let L := 3/(-Real.log Q)
  let majorant (j : ℕ) := ((j:ℝ)+1)^4*(q₀/Q)^j
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hQ₁ : Q < 1 := by dsimp [Q]; linarith
  have hqQ : q₀ < Q := by dsimp [Q]; linarith
  have hlog : Real.log Q < 0 := Real.log_neg hQ hQ₁
  have hL : 0 < L := div_pos (by norm_num) (neg_pos.mpr hlog)
  have hmaj (j : ℕ) : 0 ≤ majorant j := by dsimp [majorant]; positivity
  have hsum : Summable majorant :=
    summable_geometric_shifted_four (div_nonneg hq₀ hQ.le) ((div_lt_one hQ).mpr hqQ)
  refine ⟨L,hL,∑' j, majorant j,tsum_nonneg hmaj,?_⟩
  intro n hn q hq
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let tail (j : ℕ) := if L*Real.log (n:ℝ)<(j:ℝ) then ((j:ℝ)+1)^4*q^j else 0
  have htail0 (j : ℕ) : 0 ≤ tail j := by
    unfold tail
    split
    · exact mul_nonneg (by positivity) (pow_nonneg hq.1 _)
    · rfl
  have htail (j : ℕ) : tail j ≤ majorant j/(n:ℝ)^3 := by
    by_cases hj : L*Real.log (n:ℝ)<(j:ℝ)
    · have hcut : 3*Real.log (n:ℝ) < (j:ℝ)*(-Real.log Q) := by
        have h := mul_lt_mul_of_pos_right hj (neg_pos.mpr hlog)
        have he : L*(-Real.log Q) = 3 := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hlog))
        rwa [mul_right_comm, he] at h
      have hdecay : Q^j ≤ 1/(n:ℝ)^3 := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hQ]
        calc
          _ ≤ Real.exp (-(Real.log (n:ℝ)*3)) := Real.exp_le_exp.mpr (by linarith [hcut])
          _ = _ := by
            rw [Real.exp_neg, ← Real.rpow_def_of_pos hn']
            norm_num [Real.rpow_natCast]
      have hsplit : (q₀/Q)*Q = q₀ := div_mul_cancel₀ _ hQ.ne'
      have hgeom : q^j ≤ (q₀/Q)^j*Q^j := by
        rw [← mul_pow, hsplit]
        exact pow_le_pow_left₀ hq.1 hq.2 j
      rw [show tail j = ((j:ℝ)+1)^4*q^j by simp [tail,hj]]
      calc
        _ ≤ majorant j*Q^j := by
          dsimp [majorant]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ majorant j*(1/(n:ℝ)^3) := mul_le_mul_of_nonneg_left hdecay (hmaj j)
        _ = _ := by ring
    · simp [tail,hj,div_nonneg (hmaj j) (by positivity : 0 ≤ (n:ℝ)^3)]
  have hsum' := hsum.div_const ((n:ℝ)^3)
  have ht := hsum'.of_nonneg_of_le htail0 htail
  calc
    (∑' j : ℕ, tail j) ≤ ∑' j : ℕ, majorant j/(n:ℝ)^3 :=
      ht.tsum_le_tsum htail hsum'
    _ = _ := tsum_div_const

#print axioms endpoint_logarithmic_tail

theorem endpoint_summed_error {ell a c Q : ℝ} (hell : 0 ≤ ell) (ha : 0 < a)
    (hc : 0 < c) {n r : ℕ} (hr : r < n)
    (h₁ : c*(n:ℝ) ≤ r) (h₂ : c*(n:ℝ) ≤ (n:ℝ)-(r:ℝ))
    (hQ : endpointQ ell a n r ≤ Q) (hQ1 : Q < 1) :
    |(∑' j : ℕ, endpointTerm ell a n r j) -
      (∑' j : ℕ, endpointQ ell a n r ^ j * (1-endpointLinear ell n r j))| ≤
      (endpointConst ell c / (n:ℝ)^2) * ∑' j : ℕ, ((j:ℝ)+1)^4*Q^j := by
  have hnr : (r:ℝ) < n := by exact_mod_cast hr
  let q := endpointQ ell a n r
  have hq : 0 ≤ q := by dsimp [q,endpointQ]; positivity
  have hC : 0 ≤ endpointConst ell c / (n:ℝ)^2 := by unfold endpointConst; positivity
  let e := fun j : ℕ => endpointTerm ell a n r j - q^j*(1-endpointLinear ell n r j)
  have hb (j : ℕ) : |e j| ≤ (endpointConst ell c/(n:ℝ)^2)*(((j:ℝ)+1)^4*Q^j) := by
    refine (endpoint_product_full_error hell ha hc hr h₁ h₂ j).trans ?_
    calc
      _ = (endpointConst ell c/(n:ℝ)^2)*(((j:ℝ)+1)^4*q^j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hq hQ j) (by positivity)) hC
  have hmajor := (summable_geometric_shifted_four (hq.trans hQ) hQ1).mul_left
    (endpointConst ell c/(n:ℝ)^2)
  have he : Summable e := Summable.of_norm_bounded hmajor (by simpa only [Real.norm_eq_abs] using hb)
  have hea : Summable (fun j => |e j|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hmajor
  have ht : Summable (endpointTerm ell a n r) := by
    apply summable_of_ne_finset_zero (s := range (r+1))
    intro j hj
    simp only [mem_range, not_lt] at hj
    simp [endpointTerm, show ¬j ≤ r by omega]
  have hs : Summable (fun j : ℕ => q^j*(1-endpointLinear ell n r j)) :=
    (ht.sub he).congr fun j => by dsimp [e]; ring
  rw [← ht.tsum_sub hs]
  have habs : |∑' j, e j| ≤ ∑' j, |e j| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (show Summable (fun j => ‖e j‖) by simpa only [Real.norm_eq_abs] using hea))
  exact habs.trans
    ((Summable.tsum_le_tsum hb hea hmajor).trans_eq (by rw [tsum_mul_left]))

#print axioms endpoint_summed_error
end PoweredBinomialRatios

open Finset
namespace PoweredBinomialRatios

noncomputable def endpointFirstCorrection (ell q : ℝ) (n r : ℕ) : ℝ :=
  -ell * (q^2/(r:ℝ) + q/((n:ℝ)-(r:ℝ))) / (1-q)^2

theorem endpoint_approximation_tsum {ell q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (n r : ℕ) :
    (∑' j : ℕ, q^j * (1-endpointLinear ell n r j)) =
      (1+endpointFirstCorrection ell q n r)/(1-q) := by
  have hn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq]
  have h₀ := summable_geometric_of_norm_lt_one hn
  have h₁ := summable_moment₂ hq hq1 (-1)
  have h₂ := summable_moment₂ hq hq1 1
  simp only [← sub_eq_add_neg] at h₁
  have he (j : ℕ) : q^j * (1-endpointLinear ell n r j) =
      q^j - ((ell/2)/r * ((j:ℝ)*((j:ℝ)-1)*q^j) +
        (ell/2)/((n:ℝ)-(r:ℝ)) * ((j:ℝ)*((j:ℝ)+1)*q^j)) := by
    rw [endpointLinear_exact]
    ring
  simp_rw [he]
  rw [h₀.tsum_sub ((h₁.mul_left _).add (h₂.mul_left _)),
    (h₁.mul_left _).tsum_add (h₂.mul_left _), tsum_mul_left, tsum_mul_left,
    geometric_tsum_real hq hq1, geometric_pair_minus hq hq1, geometric_pair_plus hq hq1]
  unfold endpointFirstCorrection
  have hq' : 1-q ≠ 0 := by linarith
  field_simp [hq']
  ring

#print axioms endpoint_approximation_tsum
end PoweredBinomialRatios

open Finset
namespace PoweredBinomialRatios

lemma endpointTerm_tsum {ell a : ℝ} (hell : 0 < ell) (ha : 0 < a)
    {n r : ℕ} (hr : r ≤ n) :
    (∑' j : ℕ, endpointTerm ell a n r j) =
      (∑ i ∈ range (r+1), summand ell a n i)/summand ell a n r := by
  rw [tsum_eq_sum (s := range (r+1))]
  · rw [Finset.sum_div, ← summand_sum_reverse (r := r)
      (f := fun i => summand ell a n i / summand ell a n r)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [endpointTerm, if_pos hjr, summand_backward_product hell ha hjr hr]
  · intro j hj
    simp [endpointTerm, show ¬j ≤ r by
      simp only [mem_range, not_lt] at hj
      omega]

/-- Quantified and uniform version of the manuscript endpoint lemma.
The ratio t=r/n lies away from both endpoints, and q(t) is bounded by Q<1. -/
theorem endpoint_uniform_expansion {ell a c Q : ℝ} (hell : 0 < ell) (ha : 0 < a)
    (hc : 0 < c) {n r : ℕ} (hr : r < n)
    (h₁ : c*(n:ℝ) ≤ r) (h₂ : c*(n:ℝ) ≤ (n:ℝ)-(r:ℝ))
    (hQ : endpointQ ell a n r ≤ Q) (hQ1 : Q < 1) :
    ∃ E : ℝ,
      |E| ≤ (endpointConst ell c * (∑' j : ℕ, ((j:ℝ)+1)^4*Q^j))/(n:ℝ)^2 ∧
      (∑ i ∈ range (r+1), summand ell a n i) =
        summand ell a n r / (1-endpointQ ell a n r) *
          (1+endpointFirstCorrection ell (endpointQ ell a n r) n r + E) := by
  let q := endpointQ ell a n r
  let w := summand ell a n r
  let S := ∑ i ∈ range (r+1), summand ell a n i
  let E := (1-q)*(S/w) - (1+endpointFirstCorrection ell q n r)
  have hnr : (r:ℝ) < n := by exact_mod_cast hr
  have hq : 0 ≤ q := by dsimp [q,endpointQ]; positivity
  have hq1 : q < 1 := hQ.trans_lt hQ1
  have hw : 0 < w := summand_pos hell ha hr.le
  have hsub : 0 < 1-q := sub_pos.mpr hq1
  have hsub' : 1-q ≤ 1 := by linarith
  have hsum := endpoint_summed_error hell.le ha hc hr h₁ h₂ hQ hQ1
  rw [endpointTerm_tsum hell ha hr.le, endpoint_approximation_tsum hq hq1] at hsum
  refine ⟨E, ?_, ?_⟩
  · have heq : E = (1-q)*(S/w - (1+endpointFirstCorrection ell q n r)/(1-q)) := by
      dsimp [E]
      field_simp [hsub.ne']
    rw [heq, abs_mul, abs_of_nonneg hsub.le]
    calc
      _ ≤ 1*|S/w - (1+endpointFirstCorrection ell q n r)/(1-q)| :=
        mul_le_mul_of_nonneg_right hsub' (abs_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact hsum.trans_eq (by ring)
  · change S = w / (1-q) * (1+endpointFirstCorrection ell q n r+E)
    dsimp [E]
    field_simp [hw.ne', hsub.ne']
    ring

#print axioms endpoint_uniform_expansion
end PoweredBinomialRatios

open Finset
namespace PoweredBinomialRatios

noncomputable def endpointQt (ell a t : ℝ) : ℝ := (t/(1-t)/a)^ell

noncomputable def endpointE₁ (ell a t : ℝ) : ℝ :=
  -ell * ((endpointQt ell a t)^2/t + endpointQt ell a t/(1-t)) /
    (1-endpointQt ell a t)^2

/-- Literal compact-interval formulation of the manuscript's endpoint lemma,
including the prescribed E₁(t) / n and a single constant for the interval. -/
theorem endpoint_lemma_compact {ell a l u : ℝ} (hell : 0 < ell) (ha : 0 < a)
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < a/(1+a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n r : ℕ, 0 < n →
      l ≤ (r:ℝ)/n → (r:ℝ)/n ≤ u →
      ∃ E : ℝ, |E| ≤ C/(n:ℝ)^2 ∧
        (∑ i ∈ range (r+1), summand ell a n i) =
          summand ell a n r / (1-endpointQt ell a ((r:ℝ)/n)) *
            (1+endpointE₁ ell a ((r:ℝ)/n)/(n:ℝ)+E) := by
  let c := min l (1-u)
  let Q := endpointQt ell a u
  have hu1 : u < 1 := hu.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hu0 : 0 < u := hl.trans_le hlu
  have hc : 0 < c := lt_min hl (by linarith)
  have hQ0 : 0 ≤ Q := by dsimp [Q,endpointQt]; positivity
  have hQ1 : Q < 1 := by
    dsimp [Q,endpointQt]
    have hu' := (lt_div_iff₀ (by positivity : (0:ℝ)<1+a)).mp hu
    have hbase : u/(1-u)/a < 1 := by
      apply (div_lt_one ha).mpr
      apply (div_lt_iff₀ (by linarith : 0<1-u)).mpr
      linarith
    simpa using (Real.rpow_lt_rpow (show 0 ≤ u/(1-u)/a by positivity) hbase hell)
  refine ⟨endpointConst ell c*(∑' j : ℕ, ((j:ℝ)+1)^4*Q^j), ?_, ?_⟩
  · unfold endpointConst
    exact mul_nonneg (by positivity) (tsum_nonneg fun j => by positivity)
  intro n r hn htl htu
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have htr : (r:ℝ)/n < 1 := htu.trans_lt hu1
  have hr' : (r:ℝ) < n := (div_lt_one hn').mp htr
  have hr : r < n := by exact_mod_cast hr'
  have hrt : 0 < (r:ℝ) := by
    have h := hl.trans_le htl
    exact (div_pos_iff.mp h).elim And.left (fun hg => False.elim (by linarith [hg.2]))
  have h₁ : c*(n:ℝ) ≤ r := (le_div_iff₀ hn').mp ((min_le_left _ _).trans htl)
  have h₂ : c*(n:ℝ) ≤ (n:ℝ)-(r:ℝ) := by
    have h := (div_le_iff₀ hn').mp htu
    have hc' := mul_le_mul_of_nonneg_right (min_le_right l (1-u)) hn'.le
    nlinarith
  have hq : endpointQ ell a n r = endpointQt ell a ((r:ℝ)/n) := by
    unfold endpointQ endpointQt
    congr 1
    field_simp [hn'.ne', sub_ne_zero.mpr hr'.ne', show 1-(r:ℝ)/n ≠ 0 by linarith]
  have hQ : endpointQ ell a n r ≤ Q := by
    rw [hq]
    have hz : 0 < 1-(r:ℝ)/n := by linarith
    apply Real.rpow_le_rpow (div_nonneg (div_nonneg (div_nonneg hrt.le hn'.le) hz.le) ha.le) _ hell.le
    apply div_le_div_of_nonneg_right _ ha.le
    apply (div_le_div_iff₀ (by linarith : 0<1-(r:ℝ)/n) (by linarith : 0<1-u)).mpr
    nlinarith
  obtain ⟨E,hE,heq⟩ := endpoint_uniform_expansion hell ha hc hr h₁ h₂ hQ hQ1
  refine ⟨E,hE,?_⟩
  rw [heq, hq]
  have hq1 : endpointQt ell a ((r:ℝ)/n) < 1 := by rw [← hq]; exact hQ.trans_lt hQ1
  rw [show endpointFirstCorrection ell (endpointQt ell a ((r:ℝ)/n)) n r =
      endpointE₁ ell a ((r:ℝ)/n)/(n:ℝ) by
    unfold endpointFirstCorrection endpointE₁
    field_simp [hn'.ne', hrt.ne', sub_ne_zero.mpr hr'.ne',
      show 1-(r:ℝ)/n ≠ 0 by linarith, show 1-endpointQt ell a ((r:ℝ)/n) ≠ 0 by linarith]
    ]

#print axioms endpoint_lemma_compact
end PoweredBinomialRatios
