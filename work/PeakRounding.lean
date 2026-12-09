import PeakValue

namespace PoweredBinomialRatios

noncomputable def peakRound (x : ℝ) : ℤ := ⌊x+1/2⌋
noncomputable def peakGridDistance (x : ℝ) : ℝ := |(peakRound x:ℝ)-x|

lemma peakRound_half (x : ℝ) : peakGridDistance x ≤ 1/2 := by
  have h₁ := Int.floor_le (x+1/2)
  have h₂ := Int.lt_floor_add_one (x+1/2)
  unfold peakGridDistance peakRound
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma peakRound_min (x : ℝ) (k : ℤ) : peakGridDistance x ≤ |(k:ℝ)-x| := by
  by_cases h : k=peakRound x
  · subst k; rfl
  have he := abs_le.mp (peakRound_half x)
  change -(1/2:ℝ) ≤ (peakRound x:ℝ)-x ∧ (peakRound x:ℝ)-x ≤ 1/2 at he
  have hD := peakRound_half x
  by_cases hh : k < peakRound x
  · have hk : (k:ℝ)+1 ≤ (peakRound x:ℝ) := by exact_mod_cast (show k+1≤peakRound x by omega)
    have hh' : (k:ℝ)-x ≤ -(1/2:ℝ) := by linarith [he.2]
    rw [abs_of_nonpos (hh'.trans (by norm_num))]
    exact hD.trans (by linarith)
  · have hk : (peakRound x:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (show peakRound x+1≤k by omega)
    have hh' : 1/2 ≤ (k:ℝ)-x := by linarith [he.1]
    rw [abs_of_nonneg ((by norm_num : (0:ℝ)≤1/2).trans hh')]
    exact hD.trans hh'

end PoweredBinomialRatios
