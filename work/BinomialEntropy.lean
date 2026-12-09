import BinomialLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

open Finset
namespace PoweredBinomialRatios

lemma mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (N i : ℕ) :
    0 ≤ binomialMass p N i := by unfold binomialMass; positivity

lemma mass_sum {p : ℝ} (N : ℕ) :
    (∑ i ∈ range (N+1), binomialMass p N i) = 1 := by
  have h := add_pow p (1-p) N
  rw [show p+(1-p)=1 by ring, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  unfold binomialMass
  ring

lemma mass_le_one {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) {N i : ℕ} (hi : i ≤ N) :
    binomialMass p N i ≤ 1 := by
  rw [← mass_sum (p := p) N]
  exact Finset.single_le_sum (fun j _ => mass_nonneg hp hp₁ N j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem interior_entropy_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {N i : ℕ}
    (hi : 0 < i) (hiN : i < N) :
    binomialMass p N i ≤ Real.exp (-(N:ℝ)*binomialKL p ((i:ℝ)/N)) := by
  let t := (i:ℝ)/N
  have hN : 0 < (N:ℝ) := by exact_mod_cast hi.trans hiN
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hiN' : (i:ℝ) < N := by exact_mod_cast hiN
  have ht : 0 < t := div_pos hi' hN
  have ht' : t < 1 := (div_lt_one hN).mpr hiN'
  have hmass : 0 < binomialMass t N i := by
    unfold binomialMass
    have h : 0 < (N.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hiN.le
    positivity
  have hlog (p' : ℝ) (hp' : 0 < p') (hp'₁ : p' < 1) :
      Real.log (binomialMass p' N i) =
        Real.log (N.choose i:ℝ)+(i:ℝ)*Real.log p' + ((N-i:ℕ):ℝ)*Real.log (1-p') := by
    have h : 0 < (N.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hiN.le
    unfold binomialMass
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h.ne' (by positivity),
      Real.log_pow, Real.log_pow]
  have he : Real.log (binomialMass p N i) =
      Real.log (binomialMass t N i) - (N:ℝ)*binomialKL p t := by
    rw [hlog p hp hp1, hlog t ht ht']
    unfold binomialKL
    rw [Real.log_div ht.ne' hp.ne', Real.log_div (sub_pos.mpr ht').ne' (sub_pos.mpr hp1).ne',
      Nat.cast_sub hiN.le]
    dsimp [t]
    field_simp [hN.ne']
    ring
  have hm := mass_le_one ht.le ht'.le hiN.le
  have hn : Real.log (binomialMass t N i) ≤ 0 := Real.log_nonpos hmass.le hm
  have hmp : 0 < binomialMass p N i := by
    unfold binomialMass
    have h : 0 < (N.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hiN.le
    positivity
  rw [← Real.exp_log hmp]
  apply Real.exp_le_exp.mpr
  linarith

theorem kl_hasDerivAt {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (binomialKL p)
      (Real.log (t/p)-Real.log ((1-t)/(1-p))) t := by
  have f := (hasDerivAt_id t).div_const p
  have g := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).div_const (1-p)
  have h₁ : t/p ≠ 0 := (div_pos ht hp).ne'
  have h₂ : (1-t)/(1-p) ≠ 0 := (div_pos (sub_pos.mpr ht1) (sub_pos.mpr hp1)).ne'
  unfold binomialKL
  convert ((hasDerivAt_id t).mul (f.log h₁)).add
     (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul (g.log h₂)) using 1
  simp only [Pi.sub_apply,id_eq,one_mul,zero_sub]
  have ht' : 1-t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hp' : 1-p ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp [hp.ne',ht.ne',hp',ht']
  ring

#print axioms interior_entropy_bound
#print axioms kl_hasDerivAt
end PoweredBinomialRatios

open Set
namespace PoweredBinomialRatios

noncomputable def klSlope (p t : ℝ) : ℝ := Real.log (t/p)-Real.log ((1-t)/(1-p))

theorem klSlope_hasDerivAt {p t : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (klSlope p) (1/(t*(1-t))) t := by
  have f := (hasDerivAt_id t).div_const p
  have g := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).div_const (1-p)
  unfold klSlope
  convert ((f.log (div_pos ht hp).ne').sub (g.log (div_pos
    (sub_pos.mpr ht1) (sub_pos.mpr hp1)).ne')) using 1
  simp only [Pi.sub_apply,id_eq,zero_sub]
  have ht' := sub_pos.mpr ht1
  have hp' := sub_pos.mpr hp1
  field_simp [ht.ne',hp.ne',ht'.ne',hp'.ne']
  ring

theorem kl_quadratic_lower {p t : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ht : 0 < t) (ht1 : t < 1) : 2*(t-p)^2 ≤ binomialKL p t := by
  let U := Ioo (0:ℝ) 1
  let f := fun x : ℝ => binomialKL p x-2*(x-p)^2
  let g := fun x : ℝ => klSlope p x-4*(x-p)
  have hg (x : ℝ) (hx : x ∈ U) : HasDerivAt g (1/(x*(1-x))-4) x := by
    convert (klSlope_hasDerivAt hp hp1 hx.1 hx.2).sub
      (((hasDerivAt_id x).sub_const p).const_mul 4) using 1
    ring
  have hf (x : ℝ) (hx : x ∈ U) : HasDerivAt f (g x) x := by
    convert (kl_hasDerivAt hp hp1 hx.1 hx.2).sub
      ((((hasDerivAt_id x).sub_const p).pow 2).const_mul 2) using 1
    dsimp [g,klSlope]
    ring
  have hU : IsOpen U := isOpen_Ioo
  have hgm : MonotoneOn g U := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1/(x*(1-x))-4)
      (convex_Ioo _ _) (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    · rw [hU.interior_eq]
      exact fun x hx => (hg x hx).hasDerivWithinAt
    · rw [hU.interior_eq]
      intro x hx
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (mul_pos hx.1 (sub_pos.mpr hx.2))).mpr
      nlinarith [sq_nonneg (2*x-1)]
  have hpU : p ∈ U := ⟨hp,hp1⟩
  have htU : t ∈ U := ⟨ht,ht1⟩
  have hg0 : g p = 0 := by
    dsimp [g,klSlope]
    rw [div_self hp.ne', div_self (sub_pos.mpr hp1).ne']
    simp
  have hf0 : f p = 0 := by
    dsimp [f,binomialKL]
    rw [div_self hp.ne',div_self (sub_pos.mpr hp1).ne']
    simp
  have hmin : f p ≤ f t := by
    rcases le_total p t with h | h
    · have hs : Icc p t ⊆ U := fun _ hx => ⟨hp.trans_le hx.1, hx.2.trans_lt ht1⟩
      have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc p t)
        (fun x hx => (hf x (hs hx)).continuousAt.continuousWithinAt)
        (fun x hx => (hf x (hs (interior_subset hx))).hasDerivWithinAt)
        (fun x hx => hg0 ▸ hgm hpU (hs (interior_subset hx)) (interior_subset hx).1)
      exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    · have hs : Icc t p ⊆ U := fun _ hx => ⟨ht.trans_le hx.1, hx.2.trans_lt hp1⟩
      have hm := antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc t p)
        (fun x hx => (hf x (hs hx)).continuousAt.continuousWithinAt)
        (fun x hx => (hf x (hs (interior_subset hx))).hasDerivWithinAt)
        (fun x hx => hg0 ▸ hgm (hs (interior_subset hx)) hpU (interior_subset hx).2)
      exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  exact sub_nonneg.mp (hf0 ▸ hmin)

#print axioms kl_quadratic_lower
end PoweredBinomialRatios

namespace PoweredBinomialRatios

theorem mass_gaussian_envelope {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    binomialMass p N i ≤ Real.exp (-2*(N:ℝ)*((i:ℝ)/N-p)^2) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hlog {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
      Real.log q ≤ -2*(1-q)^2 := by
    have h₁ := Real.log_le_sub_one_of_pos hq
    by_cases hhalf : 1/2 ≤ q
    · have h := mul_nonneg (show 0 ≤ 1-q by linarith) (show 0 ≤ 2*q-1 by linarith)
      nlinarith
    · have he : Real.log q ≤ Real.log (1/2) := Real.log_le_log hq (by linarith)
      -- This branch needs a stronger endpoint bound; use -log q ≥ 2(1-q)^2
      -- by the same exact derivative estimate as the KL interior.
      let f := fun x : ℝ => -Real.log x - 2*(1-x)^2
      have hf (x : ℝ) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
          HasDerivAt f (-1/x+4*(1-x)) x := by
        convert ((Real.hasDerivAt_log hx.1.ne').neg).sub
          ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow 2).const_mul 2) using 1
        simp only [Pi.sub_apply,id_eq]
        ring
      have hanti : AntitoneOn f (Set.Ioc (0:ℝ) 1) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -1/x+4*(1-x))
          (convex_Ioc _ _) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
        · exact fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt
        · intro x hx
          have hpos : 0 < x := (interior_subset hx).1
          rw [show -1/x+4*(1-x)=4*(1-x)-1/x by ring]
          apply sub_nonpos.mpr
          apply (le_div_iff₀ hpos).mpr
          nlinarith [sq_nonneg (2*x-1)]
      have hq' := hanti ⟨hq,hq1⟩ ⟨by norm_num,le_rfl⟩ hq1
      dsimp [f] at hq'
      norm_num at hq'
      linarith
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi₀
  · have hp' : 0 < 1-p := sub_pos.mpr hp1
    have he := hlog hp' (by linarith)
    have hex : (1-p)^N = Real.exp ((N:ℝ)*Real.log (1-p)) := by
      rw [← Real.rpow_natCast (1-p), Real.rpow_def_of_pos hp']
      rw [mul_comm]
    simp only [binomialMass,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,Nat.sub_zero,
      Nat.cast_zero,zero_div,zero_sub,neg_sq]
    rw [one_mul,hex]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left he hn.le])
  rcases eq_or_lt_of_le hi with rfl | hiN
  · have he := hlog hp hp1.le
    have hex : p^i = Real.exp ((i:ℝ)*Real.log p) := by
      rw [← Real.rpow_natCast p, Real.rpow_def_of_pos hp]
      rw [mul_comm]
    simp only [binomialMass,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,pow_zero,mul_one,
      div_self hn.ne']
    rw [hex]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left he hn.le])
  have hit : 0 < (i:ℝ) := by exact_mod_cast hi₀
  have hiN' : (i:ℝ) < N := by exact_mod_cast hiN
  refine (interior_entropy_bound hp hp1 hi₀ hiN).trans (Real.exp_le_exp.mpr ?_)
  have h := kl_quadratic_lower hp hp1 (div_pos hit hn) ((div_lt_one hn).mpr hiN')
  nlinarith [mul_le_mul_of_nonneg_left h hn.le]

#print axioms mass_gaussian_envelope
end PoweredBinomialRatios

open Finset
namespace PoweredBinomialRatios

theorem powered_outer_tail {ell p delta : ℝ} (hell : 0 < ell) (hp : 0 < p) (hp1 : p < 1)
    (hdelta : 0 ≤ delta) {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ (Finset.range (N+1)).filter (fun i : ℕ => delta ≤ |(i:ℝ)/N-p|),
      (binomialMass p N i)^ell) ≤ ((N:ℝ)+1)*Real.exp (-2*ell*(N:ℝ)*delta^2) := by
  have hnn : (0:ℝ) ≤ N := by positivity
  let A := (Finset.range (N+1)).filter (fun i : ℕ => delta ≤ |(i:ℝ)/N-p|)
  let b := Real.exp (-2*ell*(N:ℝ)*delta^2)
  change (∑ i ∈ A, (binomialMass p N i)^ell) ≤ ((N:ℝ)+1)*b
  calc
    _ ≤ ∑ _i ∈ A, b := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_filter.mp hi
      have hij : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi₁)
      have he : delta^2 ≤ ((i:ℝ)/N-p)^2 := by
        rw [← sq_abs ((i:ℝ)/N-p)]
        exact pow_le_pow_left₀ hdelta hi₂ _
      have hm := Real.rpow_le_rpow (mass_nonneg hp.le hp1.le _ _)
        (mass_gaussian_envelope hp hp1 hN hij) hell.le
      rw [← Real.exp_mul] at hm
      refine hm.trans (Real.exp_le_exp.mpr ?_)
      change _ ≤ -2*ell*(N:ℝ)*delta^2
      have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*ell*(N:ℝ) by positivity)
      nlinarith only [h]
    _ = (A.card:ℝ)*b := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have h := Finset.card_le_card (Finset.filter_subset (s := Finset.range (N+1))
        (fun i : ℕ => delta ≤ |(i:ℝ)/N-p|))
      simp only [Finset.card_range] at h
      exact_mod_cast h

#print axioms powered_outer_tail
end PoweredBinomialRatios
