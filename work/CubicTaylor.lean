import UniformTaylor

open Set
namespace PoweredBinomialRatios

theorem third_taylor_unordered {f d dd ddd dddd : ℝ → ℝ} {l u x y C : ℝ}
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (hC0 : 0 ≤ C)
    (hf : ∀ t ∈ Icc l u, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc l u, HasDerivAt d (dd t) t)
    (hdd : ∀ t ∈ Icc l u, HasDerivAt dd (ddd t) t)
    (hddd : ∀ t ∈ Icc l u, HasDerivAt ddd (dddd t) t)
    (hC : ∀ t ∈ Icc l u, |dddd t| ≤ C) :
    |f y-f x-d x*(y-x)-dd x/2*(y-x)^2-ddd x/6*(y-x)^3| ≤ C*|y-x|^4 := by
  let F := fun t => f t-d x*(t-x)-dd x/2*(t-x)^2-ddd x/6*(t-x)^3
  let D := fun t => d t-d x-dd x*(t-x)-ddd x/2*(t-x)^2
  have hDer (t : ℝ) (ht : t ∈ Icc l u) : HasDerivAt F (D t) t := by
    have h := (((hf t ht).sub (((hasDerivAt_id t).sub_const x).const_mul (d x))).sub
      ((((hasDerivAt_id t).sub_const x).pow 2).const_mul (dd x/2))).sub
      ((((hasDerivAt_id t).sub_const x).pow 3).const_mul (ddd x/6))
    convert h using 1
    simp only [D,id_eq,mul_one]
    ring
  have hEq : F y-F x = f y-f x-d x*(y-x)-dd x/2*(y-x)^2-ddd x/6*(y-x)^3 := by
    dsimp [F]
    ring
  have hD (t : ℝ) (ht : t ∈ Icc l u) : |D t| ≤ C*|t-x|^3 :=
    second_taylor_unordered hx ht hC0 hd hdd hddd hC
  rw [← hEq]
  rcases le_total x y with h | h
  · have H := mvt_bound h
      (fun t ht => hDer t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
      (C := C*(y-x)^3) (fun t ht => by
        have G := hD t ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at G
        exact G.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr ht.1.le) (by linarith [ht.2]) 3) hC0))
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact H.trans_eq (by ring)
  · have H := mvt_bound h
      (fun t ht => hDer t ⟨hy.1.trans ht.1,ht.2.trans hx.2⟩)
      (C := C*(x-y)^3) (fun t ht => by
        have G := hD t ⟨hy.1.trans ht.1.le,ht.2.le.trans hx.2⟩
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le),neg_sub] at G
        exact G.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]) 3) hC0))
    rw [abs_sub_comm (F y),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact H.trans_eq (by ring)

#print axioms third_taylor_unordered
end PoweredBinomialRatios
