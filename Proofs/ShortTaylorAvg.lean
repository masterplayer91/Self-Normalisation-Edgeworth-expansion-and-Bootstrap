import ShortTaylorLoss
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix ContDiff
open Set (Icc)
variable {p s r n : ℕ} {K : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Taylor applied before taking the expectation over the remainder parameters. -/
theorem scalar_av {l : ℕ} {h W : ℝ} (hp : 0 < h) (wp : 0 < W) (kn : 0 ≤ K)
    (f : ℝ → ℝ) (sm : ∀ t ∈ Icc 0 h, ContDiffAt ℝ ∞ f t)
    (bd : ∀ t ∈ Icc 0 h, |iteratedDeriv (l+1) f t| ≤ K * W^2 * W^(l+1)) :
    |f h - ∑ j ∈ range (l+1), h^j * ((j.factorial:ℝ)⁻¹ * iteratedDeriv j f 0)| ≤
     K * W^2 * (h*W)^(l+1) := by
  have u := uniqueDiffOn_Icc hp
  have j (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 h) := inf_jet (sm t ht) k
  have w := Curve.within_eq u j
  have b (t : ℝ) (ht : t ∈ Icc 0 h) :
      ‖iteratedDerivWithin (l+1) f (Icc 0 h) t‖ ≤ K * W^2 * W^(l+1) := by
    rw [Real.norm_eq_abs,w _ t ht]; exact bd t ht
  have main := taylor_mean_remainder_bound (f:=f) (n:=l) hp.le
    (Curve.smooth_of_jet u j l) (Set.right_mem_Icc.mpr hp.le) b
  rw [Real.norm_eq_abs,taylor_within_apply,sub_zero] at main
  have ce : (∑ k ∈ range (l+1), ((k.factorial:ℝ)⁻¹ * h ^ k) •
      iteratedDerivWithin k f (Icc 0 h) 0) =
      ∑ k ∈ range (l+1), h^k * ((k.factorial:ℝ)⁻¹ * iteratedDeriv k f 0) := by
    apply sum_congr rfl; intro k _
    rw [smul_eq_mul,w k 0 (Set.left_mem_Icc.mpr hp.le)]
    ring
  rw [ce] at main
  have h1 : 1 ≤ (l.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos l
  exact main.trans ((div_le_self (by positivity) h1).trans_eq (by rw [mul_pow]; ring))

def integrated (μ : Measure Ω) (F : Rows r p → Ω → ℝ → ℝ) (k : ℕ) (x : Rows r p) :=
  ∫ u, (k.factorial:ℝ)⁻¹ * iteratedDeriv k (F x u) 0 ∂μ

open Block (weight weight_pos weight_ge Local polyValue)

theorem integrated_local (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Rows r p → Ω → ℝ → ℝ)
    {h : ℝ} (ss : 1 ≤ s) (hp : 0 < h) (kn : 0 ≤ K) (G : Rows r p → ℝ) (mg : Measurable G)
    (mc : ∀ k < s, Measurable (fun z : Rows r p × Ω => iteratedDeriv k (F z.1 z.2) 0))
    (lo : ∀ k < s, ∀ x u, |iteratedDeriv k (F x u) 0| ≤ K * weight x ^ 2 * weight x ^ k)
    (large : ∀ x, 1 < h*weight x → |G x| ≤ K * weight x ^ 2)
    (eq : ∀ x, h*weight x ≤ 1 → G x = ∫ u, F x u h ∂μ)
    (mh : ∀ x, h*weight x ≤ 1 → Measurable (fun u => F x u h))
    (sm : ∀ x, h*weight x ≤ 1 → ∀ u, ∀ t ∈ Icc 0 h, ContDiffAt ℝ ∞ (F x u) t)
    (top : ∀ x, h*weight x ≤ 1 → ∀ u, ∀ k ≤ s, ∀ t ∈ Icc 0 h,
      |iteratedDeriv k (F x u) t| ≤ K * weight x ^ 2 * weight x ^ k) :
    Local s K h G (integrated μ F) := by
  let a := fun k (x : Rows r p) (u : Ω) => (k.factorial:ℝ)⁻¹ * iteratedDeriv k (F x u) 0
  have am (k : ℕ) (hk : k < s) : Measurable (Function.uncurry (a k)) :=
    measurable_const.mul (mc k hk)
  have ab (k : ℕ) (hk : k < s) (x : Rows r p) (u : Ω) :
      ‖a k x u‖ ≤ K * weight x ^ 2 * weight x ^ k := by
    unfold a
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹)]
    have h1 : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h1)).trans (lo k hk x u)
  have ai (k : ℕ) (hk : k < s) (x : Rows r p) : Integrable (a k x) μ :=
    (integrable_const (K * weight x ^ 2 * weight x ^ k)).mono'
      ((am k hk).comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ (ab k hk x))
  refine ⟨mg,?_,?_,large,?_⟩
  · intro k hk
    exact ((am k hk).stronglyMeasurable.integral_prod_right (ν:=μ)).measurable
  · intro k hk x
    have b := norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ (ab k hk x))
    rw [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] at b
    exact b
  intro x hx
  have wp := weight_pos x
  have fi : Integrable (fun u => F x u h) μ := by
    apply (integrable_const (K * weight x ^ 2)).mono' (mh x hx).aestronglyMeasurable
    refine ae_of_all _ fun u => ?_
    simpa only [iteratedDeriv_zero,pow_zero,mul_one,Real.norm_eq_abs] using
      top x hx u 0 (Nat.zero_le _) h (Set.right_mem_Icc.mpr hp.le)
  let P := fun u : Ω => ∑ k ∈ range s, h^k * a k x u
  have ci (k : ℕ) (hk : k ∈ range s) : Integrable (fun u => h^k * a k x u) μ :=
    (ai k (mem_range.mp hk) x).const_mul _
  have pi : Integrable P μ := integrable_finset_sum _ ci
  have av : polyValue s (integrated μ F) h x = ∫ u, P u ∂μ := by
    unfold polyValue integrated P
    rw [integral_finset_sum _ ci]
    simp only [integral_const_mul,a]
  have remainder (u : Ω) : ‖F x u h - P u‖ ≤ K * weight x^2 * (h*weight x)^s := by
    rw [Real.norm_eq_abs]
    have r := scalar_av (l:=s-1) hp wp kn (F x u) (sm x hx u)
      (by rw [Nat.sub_add_cancel ss]; exact top x hx u s le_rfl)
    rw [Nat.sub_add_cancel ss] at r
    exact r
  rw [av,eq x hx,← integral_sub fi pi,← Real.norm_eq_abs]
  simpa only [measureReal_univ_eq_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ remainder))

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.integrated_local
