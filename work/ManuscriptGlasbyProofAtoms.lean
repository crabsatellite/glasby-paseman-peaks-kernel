import ManuscriptGlasbyComparison
import PaperEntropy
import PaperGeometricTruncation

open Set Filter
open scoped Topology BigOperators
open PoweredBinomialRatios
namespace ManuscriptGlasby

noncomputable def sourceEntropy (x : ℝ) := -x*Real.log x-(1-x)*Real.log (1-x)
noncomputable def sourceJ (a t : ℝ) : ℝ :=
  sSup ((fun u => sourceEntropy u+u*Real.log a) '' Set.Icc 0 t)-t*Real.log (1+a)

theorem check_entropy_endpoints : sourceEntropy 0=0 ∧ sourceEntropy 1=0 := by
  norm_num [sourceEntropy]

theorem check_global_bound {a l : ℝ} (ha : 0<a) (hl : 0<l) {n r : ℕ} (hn : 0<n) (hr : r≤n) :
    G a l n r ≤ ((n:ℝ)+1)*((r:ℝ)+1)^l*Real.exp (l*(n:ℝ)*sourceJ a ((r:ℝ)/n)) :=
  paper_ratio_global_bound ha hl hn hr

theorem check_global_entropy_max {a : ℝ} (ha : 0<a) :
    sourceJ a (rho a)=Real.log (B a) ∧
    ∀ t∈Icc (0:ℝ) 1, t≠rho a → sourceJ a t < sourceJ a (rho a) := by
  simpa only [peakRho_formula ha,peakBase_formula ha,rho,B] using paperRate_unique_maximum ha

theorem check_geometric_tail {q₀ : ℝ} (hq : 0<q₀) (h₁ : q₀<1) :
    ∃ L C : ℝ, 0<L ∧ 0≤C ∧ ∀ n : ℕ, 2≤n → ∀ q : ℝ, 0≤q → q≤q₀ →
      ∀ k : ℕ, k≤4 → (∑' j : ℕ, if L*Real.log (n:ℝ)<(j:ℝ) then (j:ℝ)^k*q^j else 0)
        ≤ C/(n:ℝ)^3 :=
  paper_geometric_log_tail q₀ hq h₁ 4

theorem check_closed_off_peak {a l : ℝ} (ha : 0<a) (hl : 0<l)
    {F : Set ℝ} (hF : IsClosed F) (hI : F⊆Icc 0 1) (hne : rho a∉F) :
    ∃ c>0, ∀ n r : ℕ, 0<n → r≤n → (r:ℝ)/n∈F →
      G a l n r ≤ ((n:ℝ)+1)*((r:ℝ)+1)^l*(B a)^(l*(n:ℝ))*Real.exp (-c*(n:ℝ)) := by
  by_cases hN : F.Nonempty
  · have hK : IsCompact F := isCompact_Icc.of_isClosed_subset hF hI
    have hC : Continuous (fun x : ℝ => |x-rho a|) := (continuous_id.sub continuous_const).abs
    obtain ⟨t,ht,hmin⟩ := hK.exists_isMinOn hN hC.continuousOn
    let ε : ℝ := |t-rho a|
    have he : 0<ε := abs_pos.mpr (sub_ne_zero.mpr (fun e => hne (e ▸ ht)))
    let c := min (l*ε^2/2) (l*ε*Real.log (1+a)/2)
    have hlog := Real.log_pos (show 1<1+a by linarith)
    have hc : 0<c := lt_min (by positivity) (by positivity)
    refine ⟨c,hc,fun n r hn hr hf => ?_⟩
    have hs : ε ≤ |(r:ℝ)/n-peakRho a| := by
      rw [peakRho_formula ha]
      exact hmin hf
    simpa only [check_G, B, peakBase_formula ha, c] using paper_ratio_global_off_peak ha hl he hn hr hs
  · exact ⟨1,zero_lt_one,fun _ _ _ _ hf => (hN ⟨_,hf⟩).elim⟩


end ManuscriptGlasby
#print axioms ManuscriptGlasby.check_entropy_endpoints
#print axioms ManuscriptGlasby.check_global_bound
#print axioms ManuscriptGlasby.check_global_entropy_max
#print axioms ManuscriptGlasby.check_geometric_tail
#print axioms ManuscriptGlasby.check_closed_off_peak
