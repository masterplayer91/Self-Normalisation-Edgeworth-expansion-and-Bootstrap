import ShortTaylorAvg
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix ContDiff
open Set (Icc)
variable {p s r n : ℕ} {K : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω]
open Block (weight weight_pos weight_ge Local)

def avCoeff (μ : Measure Ω) (F : Rows r p → Ω → ℝ → ℝ) :=
  integrated μ (fun x u t => pref r t * F x u t)

theorem local_avg (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Rows r p → Ω → ℝ → ℝ)
    {h : ℝ} (ss : 1 ≤ s) (hp : 0 < h) (kn : 0 ≤ K) (G : Rows r p → ℝ) (mg : Measurable G)
    (mc : ∀ k < s, Measurable (fun z : Rows r p × Ω => iteratedDeriv k (F z.1 z.2) 0))
    (sm0 : ∀ x u, ContDiffAt ℝ ∞ (F x u) 0)
    (lo : ∀ k < s, ∀ x u, |iteratedDeriv k (F x u) 0| ≤ K * weight x ^ 2 * weight x ^ k)
    (large : ∀ x, 1 < h*weight x → |G x| ≤ K * weight x ^ 2)
    (eq : ∀ x, h*weight x ≤ 1 → G x = pref r h * ∫ u, F x u h ∂μ)
    (mh : ∀ x, h*weight x ≤ 1 → Measurable (fun u => F x u h))
    (sm : ∀ x, h*weight x ≤ 1 → ∀ u, ∀ t ∈ Icc 0 h, ContDiffAt ℝ ∞ (F x u) t)
    (top : ∀ x, h*weight x ≤ 1 → ∀ u, ∀ k ≤ s, ∀ t ∈ Icc 0 h,
      |iteratedDeriv k (F x u) t| ≤ K * weight x ^ 2 * weight x ^ k) :
    Local s (loss r s * K) h G (avCoeff μ F) := by
  have le : K ≤ loss r s * K := le_mul_of_one_le_left kn (loss_ge r s)
  refine integrated_local μ (fun x u t => pref r t * F x u t) ss hp (kn.trans le) G mg
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact jet_mul_meas (fun z : Rows r p × Ω => F z.1 z.2) (fun z => sm0 _ _)
      (pref_smooth r).contDiffAt k (fun j hj => mc j (hj.trans_lt hk))
  · intro k hk x u
    exact pref_deriv_bound r hk.le (Set.left_mem_Icc.mpr zero_le_one) (weight_ge x) kn
      (sm0 x u) (fun j hj => lo j (hj.trans_lt hk) x u)
  · intro x hx
    exact (large x hx).trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))
  · intro x hx
    rw [eq x hx,integral_const_mul]
  · intro x hx
    exact measurable_const.mul (mh x hx)
  · intro x hx u t ht
    exact (pref_smooth r).contDiffAt.mul (sm x hx u t ht)
  · intro x hx u k hk t ht
    have h1 := (le_mul_of_one_le_right hp.le (weight_ge x)).trans hx
    exact pref_deriv_bound r hk ⟨ht.1,ht.2.trans h1⟩ (weight_ge x) kn (sm x hx u t ht)
      (fun j hj => top x hx u j (hj.trans hk) t ht)

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.local_avg
