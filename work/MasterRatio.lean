import RatioPrefactor

open Set Filter Finset
open scoped Topology
namespace PoweredBinomialRatios

lemma compact_bound_nonneg {f : ℝ → ℝ} {l u : ℝ}
    (hf : ContinuousOn f (Icc l u)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc l u, |f t| ≤ L := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hf.abs
  exact ⟨max B 0,le_max_right _ _, fun t ht => (hB ⟨t,ht,rfl⟩).trans (le_max_left _ _)⟩

theorem master_ratio_expansion {ell a l u : ℝ}
    (hell : 0 < ell) (ha : 0 < a) (hl : 0 < l) (hlu : l ≤ u) (hu : u < binomP a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      let t := (r:ℝ)/n
      t ∈ Icc l u →
      ∃ E : ℝ, |E| ≤ C/(n:ℝ)^2 ∧
        ratio ell a n r = peakA ell a t / Real.sqrt n * Real.exp (ell*(n:ℝ)*peakF a t) *
          (1+peakH ell a t/(n:ℝ)+E) := by
  let v := binomP a*(1-binomP a)
  let c := min l (1-u)
  have hu1 := hu.trans (binomP_lt_one ha)
  have hc : 0 < c := lt_min hl (sub_pos.mpr hu1)
  have hnz (t : ℝ) (ht : t ∈ Icc l u) : t ≠ 0 := (hl.trans_le ht.1).ne'
  have hnz' (t : ℝ) (ht : t ∈ Icc l u) : 1-t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt hu1)).ne'
  have hQt : ContinuousOn (endpointQt ell a) (Icc l u) := by
    unfold endpointQt
    have h1 : ContinuousOn (fun t : ℝ => t/(1-t)/a) (Icc l u) :=
      (continuous_id.continuousOn.div (by fun_prop) hnz').div_const a
    exact h1.rpow_const fun t ht => Or.inl (div_ne_zero (div_ne_zero (hnz t ht) (hnz' t ht)) ha.ne')
  have hT : ContinuousOn (terminalCorrection ell) (Icc l u) := by
    unfold terminalCorrection
    exact (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.div (by fun_prop) (fun t ht => mul_ne_zero (hnz t ht) (hnz' t ht))))).div_const 12
  have hE : ContinuousOn (endpointE₁ ell a) (Icc l u) := by
    unfold endpointE₁
    apply (continuousOn_const.mul ((hQt.pow 2 |>.div continuous_id.continuousOn hnz).add
      (hQt.div (by fun_prop) hnz'))).div
      ((continuousOn_const.sub hQt).pow 2)
    intro t ht
    exact pow_ne_zero _ (sub_pos.mpr (endpointQt_lt_one hell ha (hl.trans_le ht.1) (ht.2.trans_lt hu))).ne'
  have hK : ContinuousOn (fun t : ℝ => kappa ell v/t) (Icc l u) :=
    continuousOn_const.div continuous_id.continuousOn hnz
  obtain ⟨L₁,hL₁,hb₁⟩ := compact_bound_nonneg hT
  obtain ⟨L₂,hL₂,hb₂⟩ := compact_bound_nonneg hE
  obtain ⟨L₃,hL₃,hb₃⟩ := compact_bound_nonneg hK
  obtain ⟨C₂,hC₂,hEP⟩ := endpoint_lemma_compact hell ha hl hlu hu
  obtain ⟨C₃,hC₃,hDen⟩ := denominator_expansion ha hell
  obtain ⟨R,hR⟩ := eventually_atTop.mp hDen
  let D := ell*((1+2/c^3)/12)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C₁ := (L₁+D)^2+D
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let L := L₁+L₂+L₃
  let C := C₁+C₂+C₃/l^2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let M := max (L₁+D) (max (2*(1+L+C)) ((R:ℝ)/l))
  obtain ⟨m,hm⟩ := exists_nat_ge M
  refine ⟨26*(1+L+C)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max m 1)] with n hn
  intro r t ht
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right m 1) hn)
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by linarith
  have ht0 := hl.trans_le ht.1
  have ht' := ht.2.trans_lt hu1
  have hr' : (0:ℝ)<r := (div_pos_iff.mp ht0).elim And.left (fun h => False.elim (by linarith [h.2]))
  have hrn' : (r:ℝ)<n := (div_lt_one hn').mp ht'
  have hr : 0 < r := by exact_mod_cast hr'
  have hrn : r < n := by exact_mod_cast hrn'
  have hnM : M ≤ n := hm.trans (by exact_mod_cast (le_trans (le_max_left m 1) hn))
  have h₁ : c*(n:ℝ) ≤ r := (le_div_iff₀ hn').mp ((min_le_left _ _).trans ht.1)
  have h₂ : c*(n:ℝ) ≤ (n:ℝ)-(r:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (min_le_right l (1-u)) hn'.le
    have hh := (div_le_iff₀ hn').mp ht.2
    nlinarith
  have hrl := (le_div_iff₀ hn').mp ht.1
  have hRr' : (R:ℝ) ≤ r := by
    have hmm : ((R:ℝ)/l) ≤ n := (le_max_right (2*(1+L+C)) _).trans ((le_max_right (L₁+D) _).trans hnM)
    have H := (div_le_iff₀ hl).mp hmm
    linarith
  have hRr : R ≤ r := by exact_mod_cast hRr'
  obtain ⟨e₁,he₁,hs⟩ := terminal_relative_error_bound hell ha hc hL₁ hr hrn h₁ h₂ (hb₁ t ht)
    ((le_max_left (L₁+D) _).trans hnM)
  obtain ⟨e₂,he₂,hP⟩ := hEP n r hn0 ht.1 ht.2
  obtain ⟨e₃,he₃,hDenum⟩ := hR r hRr
  have hDerr : |e₃| ≤ (C₃/l^2)/(n:ℝ)^2 := by
    have hpow := pow_le_pow_left₀ (show 0 ≤ l*(n:ℝ) by positivity) hrl 2
    exact (he₃.trans (div_le_div_of_nonneg_left hC₃ (by positivity) hpow)).trans_eq (by ring)
  let U := terminalCorrection ell t
  let V := endpointE₁ ell a t
  let W := kappa ell v/t
  have hW : kappa ell v/(r:ℝ)=W/(n:ℝ) := by
    dsimp [W,t]
    field_simp [hr'.ne',hn'.ne']
  have H := ratio_of_uniform_remainders hn' hn1 hL hC
    ((hb₁ t ht).trans (show L₁≤L by dsimp [L]; linarith))
    ((hb₂ t ht).trans (show L₂≤L by dsimp [L]; linarith))
    ((hb₃ t ht).trans (show L₃≤L by dsimp [L]; linarith))
    (he₁.trans (div_le_div_of_nonneg_right (show C₁≤C by dsimp [C]; linarith [show 0≤C₃/l^2 by positivity]) (sq_nonneg _)))
    (he₂.trans (div_le_div_of_nonneg_right (show C₂≤C by dsimp [C]; linarith [show 0≤C₃/l^2 by positivity]) (sq_nonneg _)))
    (hDerr.trans (div_le_div_of_nonneg_right (show C₃/l^2≤C by dsimp [C]; linarith) (sq_nonneg _)))
    (rfl : U/(n:ℝ)+e₁=_) (rfl : V/(n:ℝ)+e₂=_) (rfl : W/(n:ℝ)+e₃=_)
    ((le_max_left (2*(1+L+C)) _).trans ((le_max_right (L₁+D) _).trans hnM))
  let Z := (1+U/(n:ℝ)+e₁)*(1+V/(n:ℝ)+e₂)/(1+W/(n:ℝ)+e₃)
  let E := Z-(1+(U+V-W)/(n:ℝ))
  refine ⟨E,by simpa only [E,Z,add_assoc] using H,?_⟩
  have hnt : (n:ℝ)*t=r := by dsimp [t]; field_simp
  have hpref := peak_prefactor_identity hell ha hn' ht0 (ht.2.trans_lt hu)
  rw [hnt] at hpref
  have hv : 0 < v := mul_pos (binomP_pos ha) (sub_pos.mpr (binomP_lt_one ha))
  have hDenLead : (1+a)^(ell*(r:ℝ))*((2*Real.pi*(r:ℝ)*v)^(-(ell-1)/2)/Real.sqrt ell) ≠ 0 := by positivity
  have hcor : 1+W/(n:ℝ)+e₃ ≠ 0 := by
    have hh : 0 < fullSum ell a r := denominator_pos hell ha
    rw [hDenum,hW] at hh
    intro hz
    exact (ne_of_gt hh) (by rw [hz,mul_zero])
  have hform : 1+peakH ell a t/(n:ℝ)+E=Z := by dsimp [peakH,U,V,W,E,v]; ring
  rw [hform,← hpref]
  change (∑ i ∈ range (r+1),summand ell a n i)/fullSum ell a r = _
  rw [hP,hs,hDenum,hW]
  dsimp [Z,U,V,W,t,v]
  field_simp [hDenLead,hcor,(sub_pos.mpr (endpointQt_lt_one hell ha ht0 (ht.2.trans_lt hu))).ne']

#print axioms master_ratio_expansion
end PoweredBinomialRatios
