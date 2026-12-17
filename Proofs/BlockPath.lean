import BlockPointwise
/-! It suffices to give a scalar smooth chart for the small-block test.
Neither a Taylor remainder estimate nor n-dependent coefficients need be supplied. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Block
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

open Set (Icc)

theorem of_path {l : ℕ} {h : ℝ} (hp : 0 < h) (kn : 0 ≤ K)
    (G : Rows r p → ℝ) (mg : Measurable G) (F : Rows r p → ℝ → ℝ)
    (mc : ∀ k < l+1, Measurable (fun x => iteratedDeriv k (F x) 0))
    (lower : ∀ k < l+1, ∀ x, |iteratedDeriv k (F x) 0| ≤ K * weight x ^ 2 * weight x ^ k)
    (large : ∀ x, 1 < h*weight x → |G x| ≤ K * weight x ^ 2)
    (eq : ∀ x, h*weight x ≤ 1 → G x = F x h)
    (jet : ∀ x, h*weight x ≤ 1 → ∀ k : ℕ, ∀ t ∈ Icc 0 h,
      HasDerivAt (iteratedDeriv k (F x)) (iteratedDeriv (k+1) (F x) t) t)
    (top : ∀ x, h*weight x ≤ 1 → ∀ t ∈ Icc 0 h,
      |iteratedDeriv (l+1) (F x) t| ≤ K * weight x ^ 2 * weight x ^ (l+1)) :
    Local (l+1) K h G (fun k x => (k.factorial:ℝ)⁻¹ * iteratedDeriv k (F x) 0) := by
  refine ⟨mg,fun k hk => measurable_const.mul (mc k hk),?_,large,?_⟩
  · intro k hk x
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹)]
    have h1 : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h1)).trans (lower k hk x)
  intro x hx
  have u := uniqueDiffOn_Icc hp
  have w := Curve.within_eq u (jet x hx)
  have main (t : ℝ) (ht : t ∈ Icc 0 h) :
      ‖iteratedDerivWithin (l+1) (F x) (Icc 0 h) t‖ ≤ K * weight x ^ 2 * weight x ^ (l+1) := by
    rw [Real.norm_eq_abs,w _ t ht]
    exact top x hx t ht
  have b := taylor_mean_remainder_bound (f:=F x) (n:=l) hp.le
    (Curve.smooth_of_jet u (jet x hx) l) (Set.right_mem_Icc.mpr hp.le) main
  rw [Real.norm_eq_abs,taylor_within_apply,sub_zero] at b
  have wp := weight_pos x
  have ce : (∑ k ∈ range (l+1), ((k.factorial:ℝ)⁻¹ * h ^ k) •
      iteratedDerivWithin k (F x) (Icc 0 h) 0) =
      polyValue (l+1) (fun k x => (k.factorial:ℝ)⁻¹ * iteratedDeriv k (F x) 0) h x := by
    unfold polyValue
    apply Finset.sum_congr rfl; intro k _
    rw [smul_eq_mul,w k 0 (Set.left_mem_Icc.mpr hp.le)]
    ring
  rw [ce] at b
  rw [eq x hx]
  have h1 : 1 ≤ (l.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos l
  exact b.trans ((div_le_self (by positivity) h1).trans_eq (by rw [mul_pow]; ring))

end SelfNormalized.FixedEndpoint.Block
#print axioms SelfNormalized.FixedEndpoint.Block.of_path
