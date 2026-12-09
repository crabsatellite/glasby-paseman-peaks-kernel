import PeakSmooth

open Set Filter
open scoped Topology
namespace PoweredBinomialRatios

noncomputable def peakFpp (t : ℝ) := -1/(t*(1-t))
noncomputable def peakCorrectionSlope (ell a t : ℝ) := ell*peakFpp t/2+peakGSlope ell a t

theorem adjacent_log_expansion {ell a l u : ℝ}
    (hell : 0 < ell) (ha : 0 < a) (hl : 0 < l) (hlu : l ≤ u) (hu : u < binomP a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      let t := (r:ℝ)/n
      let v := ((r+1:ℕ):ℝ)/n
      t ∈ Icc l u → v ∈ Icc l u →
      |Real.log (ratio ell a n (r+1))-Real.log (ratio ell a n r) -
        (ell*peakSlope a t+peakCorrectionSlope ell a t/(n:ℝ))| ≤ C/(n:ℝ)^2 := by
  have hpos (t : ℝ) (ht : t ∈ Icc l u) : 0 < t := hl.trans_le ht.1
  have hp (t : ℝ) (ht : t ∈ Icc l u) : t < binomP a := ht.2.trans_lt hu
  have hone (t : ℝ) (ht : t ∈ Icc l u) : t < 1 := (hp t ht).trans (binomP_lt_one ha)
  obtain ⟨L,hL,hFL⟩ := derivative_bounds_compact (f := peakFpp)
    (fun t ht => peakSmoothFpp (hpos t ht) (hone t ht) 2)
  obtain ⟨J,hJ,hGJ⟩ := derivative_bounds_compact (f := peakGSlope ell a)
    (fun t ht => peakSmoothGSlope hell ha (hpos t ht) (hp t ht) 2)
  obtain ⟨K,hK,hHK⟩ := derivative_bounds_compact (f := peakH ell a)
    (fun t ht => peakSmoothH hell ha (hpos t ht) (hp t ht) 2)
  obtain ⟨C,hC,hlog⟩ := log_master_expansion hell ha hl hlu hu
  refine ⟨ell*L+J+K+2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hlog] with n hn hN
  intro r t v ht hv
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hΔ : v-t=1/(n:ℝ) := by dsimp [v,t]; push_cast; ring
  have htv : t≤v := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have hsub : Icc t v ⊆ Icc l u := fun _ hz => ⟨ht.1.trans hz.1,hz.2.trans hv.2⟩
  have hF := second_taylor_mvt htv hL
    (fun x hx => peak_F_hasDeriv ha (hpos x (hsub hx)) (hone x (hsub hx)))
    (fun x hx => peak_slope_hasDeriv a (hpos x (hsub hx)) (hone x (hsub hx)))
    (fun x hx => ((peakSmoothFpp (hpos x (hsub hx)) (hone x (hsub hx)) 2).differentiableAt
      (by norm_num)).hasDerivAt) (fun x hx => hFL x (hsub hx))
  have hG := first_taylor_mvt htv hJ
    (fun x hx => peak_G_hasDeriv hell ha (hpos x (hsub hx)) (hp x (hsub hx)))
    (fun x hx => ((peakSmoothGSlope hell ha (hpos x (hsub hx)) (hp x (hsub hx)) 2).differentiableAt
      (by norm_num)).hasDerivAt) (fun x hx => hGJ x (hsub hx))
  have hH := mvt_bound htv
    (fun x hx => ((peakSmoothH hell ha (hpos x (hsub hx)) (hp x (hsub hx)) 2).differentiableAt
      (by norm_num)).hasDerivAt) (fun x hx => hHK x (hsub (Ioo_subset_Icc_self hx)))
  rw [hΔ] at hF hG hH
  let E₀ := Real.log (ratio ell a n r)-
    (ell*(n:ℝ)*peakF a t+peakG ell a t-Real.log (Real.sqrt n)+peakH ell a t/(n:ℝ))
  let E₁ := Real.log (ratio ell a n (r+1))-
    (ell*(n:ℝ)*peakF a v+peakG ell a v-Real.log (Real.sqrt n)+peakH ell a v/(n:ℝ))
  have h := adjacent_from_remainders hn' hell (fp := peakSlope a t) (fpp := peakFpp t)
    (gp := peakGSlope ell a t) (R₀ := E₀) (R₁ := E₁)
    (show |peakF a v-peakF a t-peakSlope a t/(n:ℝ)-peakFpp t/(2*(n:ℝ)^2)| ≤ L/(n:ℝ)^3 by
      unfold peakFpp; convert hF using 1 <;> ring)
    (show |peakG ell a v-peakG ell a t-peakGSlope ell a t/(n:ℝ)| ≤ J/(n:ℝ)^2 by
      convert hG using 1 <;> ring)
    (show |peakH ell a v-peakH ell a t| ≤ K/(n:ℝ) by convert hH using 1 ; ring)
    (hN r ht) (hN (r+1) hv)
  convert h using 1
  congr 1
  unfold peakCorrectionSlope
  dsimp [E₀,E₁]
  ring

#print axioms adjacent_log_expansion
end PoweredBinomialRatios
