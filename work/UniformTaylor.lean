import AdjacentAlgebra

open Set
namespace PoweredBinomialRatios

lemma mvt_bound {f d : ℝ → ℝ} {x y C : ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (d t) t)
    (hC : ∀ t ∈ Ioo x y, |d t| ≤ C) :
    |f y-f x| ≤ C*(y-x) := by
  rcases eq_or_lt_of_le hxy with rfl | h
  · simp
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d h
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  have eq := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
  rw [← eq,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact mul_le_mul_of_nonneg_right (hC z hz) (sub_nonneg.mpr hxy)

theorem first_taylor_mvt {f d dd : ℝ → ℝ} {x y C : ℝ} (hxy : x ≤ y) (hC0 : 0 ≤ C)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc x y, HasDerivAt d (dd t) t)
    (hC : ∀ t ∈ Icc x y, |dd t| ≤ C) :
    |f y-f x-d x*(y-x)| ≤ C*(y-x)^2 := by
  have h := mvt_bound (f := fun t => f t-d x*(t-x)) (d := fun t => d t-d x) hxy
    (fun t ht => by
      have h := (hf t ht).sub (((hasDerivAt_id t).sub_const x).const_mul (d x))
      simpa only [mul_one] using h)
    (C := C*(y-x)) (fun t ht => by
      have hz := mvt_bound ht.1.le (fun z hz => hd z ⟨hz.1,hz.2.trans ht.2.le⟩)
        (fun z hz => hC z ⟨hz.1.le,hz.2.le.trans ht.2.le⟩)
      exact hz.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC0))
  simp only [sub_self,mul_zero,sub_zero] at h
  exact (show |f y-f x-d x*(y-x)| = |(f y-d x*(y-x))-f x| by congr 1; ring).le.trans
    (h.trans_eq (by ring))

theorem second_taylor_mvt {f d dd ddd : ℝ → ℝ} {x y C : ℝ} (hxy : x ≤ y) (hC0 : 0 ≤ C)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc x y, HasDerivAt d (dd t) t)
    (hdd : ∀ t ∈ Icc x y, HasDerivAt dd (ddd t) t)
    (hC : ∀ t ∈ Icc x y, |ddd t| ≤ C) :
    |f y-f x-d x*(y-x)-dd x/2*(y-x)^2| ≤ C*(y-x)^3 := by
  have h := mvt_bound
    (f := fun t => f t-d x*(t-x)-dd x/2*(t-x)^2)
    (d := fun t => d t-d x-dd x*(t-x)) hxy
    (fun t ht => by
      have h := ((hf t ht).sub (((hasDerivAt_id t).sub_const x).const_mul (d x))).sub
        ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (dd x/2))
      convert h using 1
      simp only [id_eq, mul_one]
      ring)
    (C := C*(y-x)^2) (fun t ht => by
      have hz := first_taylor_mvt ht.1.le hC0 (fun z hz => hd z ⟨hz.1,hz.2.trans ht.2.le⟩)
        (fun z hz => hdd z ⟨hz.1,hz.2.trans ht.2.le⟩)
        (fun z hz => hC z ⟨hz.1,hz.2.trans ht.2.le⟩)
      exact hz.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr ht.1.le) (by linarith [ht.2]) _) hC0))
  norm_num at h
  exact (show |f y-f x-d x*(y-x)-dd x/2*(y-x)^2| =
    |(f y-d x*(y-x)-dd x/2*(y-x)^2)-f x| by congr 1; ring).le.trans
    (h.trans_eq (by ring))

#print axioms first_taylor_mvt
#print axioms second_taylor_mvt
end PoweredBinomialRatios

open Set
namespace PoweredBinomialRatios

theorem mvt_bound_unordered {f d : ℝ → ℝ} {l u x y C : ℝ}
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u)
    (hf : ∀ t ∈ Icc l u, HasDerivAt f (d t) t)
    (hC : ∀ t ∈ Icc l u, |d t| ≤ C) :
    |f y-f x| ≤ C*|y-x| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact mvt_bound h (fun t ht => hf t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
      (fun t ht => hC t ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩)
  · rw [abs_sub_comm (f y),abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr h)]
    exact mvt_bound h (fun t ht => hf t ⟨hy.1.trans ht.1,ht.2.trans hx.2⟩)
      (fun t ht => hC t ⟨hy.1.trans ht.1.le,ht.2.le.trans hx.2⟩)

theorem first_taylor_unordered {f d dd : ℝ → ℝ} {l u x y C : ℝ}
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (hC0 : 0 ≤ C)
    (hf : ∀ t ∈ Icc l u, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc l u, HasDerivAt d (dd t) t)
    (hC : ∀ t ∈ Icc l u, |dd t| ≤ C) :
    |f y-f x-d x*(y-x)| ≤ C*(y-x)^2 := by
  rcases le_total x y with h | h
  · exact first_taylor_mvt h hC0 (fun t ht => hf t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
      (fun t ht => hd t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
      (fun t ht => hC t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
  · have hh := mvt_bound (f := fun t => f t-d x*(t-x)) (d := fun t => d t-d x) h
      (fun t ht => by
        have he := (hf t ⟨hy.1.trans ht.1,ht.2.trans hx.2⟩).sub
          (((hasDerivAt_id t).sub_const x).const_mul (d x))
        simpa only [mul_one] using he)
      (C := C*(x-y)) (fun t ht => by
        have ht' : t ∈ Icc l u := ⟨hy.1.trans ht.1.le,ht.2.le.trans hx.2⟩
        have hb := mvt_bound_unordered hx ht' hd hC
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le)] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hC0))
    simp only [sub_self,mul_zero,sub_zero] at hh
    rw [abs_sub_comm] at hh
    exact (show |f y-f x-d x*(y-x)| = |(f y-d x*(y-x))-f x| by congr 1; ring).le.trans
      (hh.trans_eq (by ring))

#print axioms first_taylor_unordered
end PoweredBinomialRatios

open Set
namespace PoweredBinomialRatios

theorem second_taylor_unordered {f d dd ddd : ℝ → ℝ} {l u x y C : ℝ}
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (hC0 : 0 ≤ C)
    (hf : ∀ t ∈ Icc l u, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc l u, HasDerivAt d (dd t) t)
    (hdd : ∀ t ∈ Icc l u, HasDerivAt dd (ddd t) t)
    (hC : ∀ t ∈ Icc l u, |ddd t| ≤ C) :
    |f y-f x-d x*(y-x)-dd x/2*(y-x)^2| ≤ C*|y-x|^3 := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact second_taylor_mvt h hC0 (fun t ht => hf t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
      (fun t ht => hd t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
      (fun t ht => hdd t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
      (fun t ht => hC t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
  · have hh := mvt_bound (f := fun t => f t-d x*(t-x)-dd x/2*(t-x)^2)
      (d := fun t => d t-d x-dd x*(t-x)) h
      (fun t ht => by
        have hh := (hf t ⟨hy.1.trans ht.1,ht.2.trans hx.2⟩).sub
          (((hasDerivAt_id t).sub_const x).const_mul (d x))
        have hv := hh.sub ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (dd x/2))
        convert hv using 1
        simp only [id_eq,mul_one]
        ring)
      (C := C*(x-y)^2) (fun t ht => by
        have ht' := show t ∈ Icc l u from ⟨hy.1.trans ht.1.le,ht.2.le.trans hx.2⟩
        have hb := first_taylor_unordered hx ht' hC0 hd hdd hC
        have htx : 0 ≤ x-t := by linarith [ht.2]
        have hyx : x-t ≤ x-y := by linarith [ht.1]
        have hs : (t-x)^2 ≤ (x-y)^2 := by
          rw [show (t-x)^2=(x-t)^2 by ring]
          exact pow_le_pow_left₀ htx hyx 2
        exact hb.trans (mul_le_mul_of_nonneg_left hs hC0))
    norm_num at hh
    rw [abs_sub_comm] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact (show |f y-f x-d x*(y-x)-dd x/2*(y-x)^2| =
      |(f y-d x*(y-x)-dd x/2*(y-x)^2)-f x| by congr 1; ring).le.trans (hh.trans_eq (by ring))

#print axioms second_taylor_unordered
end PoweredBinomialRatios
