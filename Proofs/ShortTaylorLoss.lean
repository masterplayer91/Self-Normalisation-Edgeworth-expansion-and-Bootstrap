import ShortTaylorPref
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix ContDiff
open Set (Icc)
variable {p s r n : ℕ} {K : ℝ}

theorem jet_mul_meas {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℝ → ℝ) {g : ℝ → ℝ}
    (sm : ∀ u, ContDiffAt ℝ ∞ (F u) 0) (hg : ContDiffAt ℝ ∞ g 0) (k : ℕ)
    (h : ∀ j ≤ k, Measurable fun u => iteratedDeriv j (F u) 0) :
    Measurable fun u => iteratedDeriv k (fun t => g t * F u t) 0 := by
  induction k generalizing g F with
  | zero =>
    simp only [iteratedDeriv_zero] at h ⊢
    exact measurable_const.mul (by simpa using h 0 le_rfl)
  | succ k ih =>
    simp_rw [fun u => jet_mul hg (sm u) k]
    refine (ih F sm (inf_deriv hg) (fun j hj => h j (by omega))).add ?_
    apply ih (fun u => deriv (F u)) (fun u => inf_deriv (sm u)) hg
    intro j hj
    simp_rw [← iteratedDeriv_succ']
    exact h _ (by omega)

theorem pref_finite (r s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ j ≤ s, ∀ t ∈ Icc (0:ℝ) 1, |iteratedDeriv j (pref r) t| ≤ C := by
  have h (j : ℕ) := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    ((pref_smooth r).continuous_iteratedDeriv j (nat_le_inf j)).continuousOn
  choose b hb using h
  refine ⟨∑ i ∈ range (s+1), |b i|,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro j hj t ht
  rw [← Real.norm_eq_abs]
  exact ((hb j t ht).trans (le_abs_self _)).trans
    (single_le_sum (f:=fun i => |b i|) (fun i _ => abs_nonneg _) (mem_range.mpr (by omega)))

def loss (r s : ℕ) : ℝ := 1 + 2^s * (pref_finite r s).choose

theorem loss_ge (r s : ℕ) : 1 ≤ loss r s := by
  have h := (pref_finite r s).choose_spec.1
  exact le_add_of_nonneg_right (by positivity : 0 ≤ (2:ℝ)^s * (pref_finite r s).choose)

theorem pref_deriv_bound (r : ℕ) {k : ℕ} (ks : k ≤ s) {t W : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (vw : 1 ≤ W) (kn : 0 ≤ K) {f : ℝ → ℝ}
    (sm : ContDiffAt ℝ ∞ f t)
    (bd : ∀ j ≤ k, |iteratedDeriv j f t| ≤ K * W^2 * W^j) :
    |iteratedDeriv k (fun t => pref r t * f t) t| ≤ loss r s * K * W^2 * W^k := by
  obtain ⟨cn,ch⟩ := (pref_finite r s).choose_spec
  have b := jet_mul_bound vw k (pref_smooth r).contDiffAt sm
    (fun j hj => ch j (hj.trans ks) t ht) bd
  refine b.trans ?_
  have wp := zero_lt_one.trans_le vw
  have le : 2^k * (pref_finite r s).choose ≤ loss r s :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ks) cn).trans
      (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le
    (by positivity : 0 ≤ K * W^2)) (pow_nonneg wp.le k)).trans_eq (by ring)

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.pref_deriv_bound
