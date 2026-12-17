import HD44.WZDCTLimit
open Filter Finset
open scoped Topology BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 1800000

/-- A pointwise eventually bounded family in the span of finitely many
functions inherits their common weight, uniformly in the evaluation point.
A nonzero evaluation eliminates one generator at each step. -/
theorem uniform_finset {E ι α : Type} (l : Filter α) (s : Finset ι)
    (w : E → ℝ) (wp : ∀ y,0 < w y) (a : α → ι → ℂ) (b : ι → E → ℂ)
    (bd : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖b i y‖ ≤ C * w y)
    (pt : ∀ y, ∃ C : ℝ, ∀ᶠ h in l, ‖∑ i ∈ s, a h i * b i y‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in l, ∀ y, ‖∑ i ∈ s, a h i * b i y‖ ≤ C * w y := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    refine ⟨1,zero_le_one,Eventually.of_forall fun h y => ?_⟩
    simpa using (wp y).le
  | @insert i s hi ih =>
    by_cases z : ∀ y, b i y = 0
    · simp only [sum_insert hi,z,mul_zero,zero_add] at pt ⊢
      exact ih b bd pt
    obtain ⟨y₀,nz⟩ := not_forall.mp z
    let d := fun y => b i y / b i y₀
    obtain ⟨A,an,ba⟩ := bd i
    let D := A / ‖b i y₀‖
    have dn : 0 ≤ D := div_nonneg an (norm_nonneg _)
    have db (y) : ‖d y‖ ≤ D*w y := by
      unfold d
      rw [norm_div]
      unfold D
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (ba y) (norm_nonneg _)
    let c := fun j y => b j y - b j y₀*d y
    have bc (j) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖c j y‖ ≤ C * w y := by
      obtain ⟨B,bn,bb⟩ := bd j
      refine ⟨B+‖b j y₀‖*D,by positivity,fun y => ?_⟩
      unfold c
      refine (norm_sub_le ..).trans ?_
      rw [norm_mul,add_mul,mul_assoc]
      exact add_le_add (bb y) (mul_le_mul_of_nonneg_left (db y) (norm_nonneg _))
    let F := fun h y => ∑ j ∈ insert i s,a h j*b j y
    have elim (h y) : (∑ j ∈ s, a h j*c j y) = F h y - F h y₀*d y := by
      have ed : b i y₀*d y = b i y := mul_div_cancel₀ _ nz
      simp only [c,F,sum_insert hi,mul_sub,sum_sub_distrib,←mul_assoc,←sum_mul]
      rw [add_mul,mul_assoc _ (b i y₀),ed]
      ring
    obtain ⟨T,tb⟩ := pt y₀
    have ub : ∀ᶠ h in l, ‖F h y₀‖ ≤ |T| := tb.mono fun _ v => v.trans (le_abs_self T)
    have pc (y) : ∃ C : ℝ, ∀ᶠ h in l, ‖∑ j ∈ s,a h j*c j y‖ ≤ C := by
      obtain ⟨B,bb⟩ := pt y
      refine ⟨B+|T| * ‖d y‖,?_⟩
      filter_upwards [bb,ub] with h h₁ h₂
      rw [elim]
      exact (norm_sub_le ..).trans (add_le_add h₁
        ((norm_mul ..).trans_le (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))))
    obtain ⟨C,cn,hc⟩ := ih c bc pc
    refine ⟨C+|T| * D,by positivity,?_⟩
    filter_upwards [hc,ub] with h h₁ h₂
    intro y
    change ‖F h y‖ ≤ _
    conv_lhs => rw [←sub_add_cancel (F h y) (F h y₀*d y),←elim]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,add_mul,mul_assoc]
    exact add_le_add (h₁ y) (mul_le_mul h₂ (db y) (norm_nonneg _) (abs_nonneg _))

theorem uniform_finite (E ι : Type) [Fintype ι] (w : E → ℝ) (wp : ∀ y,0 < w y)
    (a : ℝ → ι → ℂ) (b : ι → E → ℂ)
    (bd : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖b i y‖ ≤ C * w y)
    (pt : ∀ y, ∃ C : ℝ, ∀ᶠ h in 𝓝[≠] (0:ℝ), ‖∑ i, a h i * b i y‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ y, ‖∑ i, a h i * b i y‖ ≤ C * w y :=
  uniform_finset _ univ w wp a b bd pt

end HD44.Six.Counts.SparseRank.Tiles
