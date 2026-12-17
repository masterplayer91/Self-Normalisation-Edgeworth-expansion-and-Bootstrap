import HD44.Cross
import HD44.Precise
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1800000
variable {m n p k l : ℕ} {a b c s t u v x y z D M K L A B C δ η ρ κ : ℝ}

variable [NeZero n] [NeZero p] {P : RowLaw p}

def factor (L C M : ℝ) := 9 * L * (1+C*M)
def total (L C M : ℝ) := 2*L+11*L*factor L C M

/-- The deterministic strip tests use only zero, one and two fixed rows.
The distance d can be set to one on the exceptional samples. -/
structure Tests (P : RowLaw p) (n : ℕ) (a L C M : ℝ) where
  ω : Weights p C
  h : Rows n p → ℝ
  g : Rows n p → ℝ
  bad : Set (Rows n p)
  d : Rows n p → ℝ
  cost : (sample P n).real bad ≤ L * goalRate n p
  margin : ∀ x, x ∉ bad → d x ≤ |rawRank x - (a - h x)|
  strips : StripTest P d (factor L C M * goalRate n p) L
  pop : Sandwich (sample P n) p {x | rawRank x + h x ≤ a} a (L * goalRate n p)
  fits : ∀ x, x ∉ bad →
      testFit Wild45.W₁ x a (h x) (g x) (L * budget n 0 ω x) ∧
      testFit Wild45.W₂ x a (h x) (g x) (L * budget n 0 ω x)

theorem random_price (mom : Sixth (P:Measure (Vec p)) M) (mn : 0 ≤ M)
    (cn : 0 ≤ C) (lp : 0 < L) (t : Tests P n a L C M) :
    |coverage P (method (n:=n)) a - a| ≤ total L C M * goalRate n p := by
  have fp : 0 < factor L C M := by unfold factor;positivity
  let f : Vec p → ℝ := fun y => 9*L*rowPrice n t.ω y
  have fn : ∀ y, 0 ≤ f y := fun y => mul_nonneg (by positivity) (row_nn _ _)
  have fm : Measurable f := by unfold f rowPrice;fun_prop
  have h := row_mean (n:=n) mom mn t.ω
  have fe : (∫ y, f y ∂(P:Measure (Vec p))) ≤ factor L C M * widthScale n p := by
    unfold f
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ 9*L)).trans_eq ?_
    unfold factor;ring
  have rn : n * (factor L C M * widthScale n p) ≤ factor L C M * goalRate n p := by
    rw [mul_left_comm,cost_id]
  let E := {x | t.d x ≤ ∑ i, f (x i)}
  have e : (sample P n).real E ≤ 11*L*(factor L C M * goalRate n p) :=
    cross_toll (mul_pos fp goal_pos) lp.le t.strips fm fn (h.1.const_mul (9*L)) fe rn
  have eq : ∀ x, x ∉ t.bad ∪ E → (method x a ↔ rawRank x + t.h x ≤ a) := by
    intro x hx
    have ok : x ∉ t.bad := fun hx' => hx (Or.inl hx')
    obtain ⟨l,r⟩ := t.fits x ok
    have far : (∑ i, f (x i)) < t.d x := lt_of_not_ge (fun h => hx (Or.inr h))
    unfold f at far
    rw [← mul_sum,row_sum,mul_assoc] at far
    exact decide_off x (mul_pos lp (budget_pos le_rfl t.ω x)) ⟨l.local_fit,r.local_fit⟩
      (far.trans_le (t.margin x ok))
  have ht := event_bound (E:={x|method x a}) t.pop.bound eq
  refine ht.trans ((add_le_add le_rfl ((measureReal_union_le t.bad E).trans
    (add_le_add t.cost e))).trans_eq ?_)
  unfold total;ring

/-- Small n or large D need no Fourier estimate. Only the regime
D³ / n sufficiently small requires the tests. -/
theorem reduction (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M) (cn : 0 ≤ C)
    (lp : 0 < L) (dp : 0 < δ)
    (analytic : ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < δ →
      ∀ (P : RowLaw p), Laws P M κ K b ρ → ∀ a ∈ Set.Icc η (1-η),
        Nonempty (Tests P n a L C M)) :
    Target η M κ K b ρ := by
  have fp : 0 < factor L C M := by unfold factor;positivity
  have cp : 0 < total L C M := by unfold total;positivity
  refine ⟨max (total L C M) δ⁻¹,cp.trans_le (le_max_left _ _),?_⟩
  intro m k mnz knz Q law
  by_cases h : goalRate m k < δ
  · apply csSup_le
    · exact ⟨_,η,⟨le_rfl,by linarith⟩,rfl⟩
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨t⟩ := analytic m k h Q law r hr
    exact (random_price law.mom mn cn lp t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) goal_pos.le)
  · refine (small_sample Q ep eu).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) goal_pos.le))
    rw [← div_eq_inv_mul]
    exact (one_le_div dp).mpr (le_of_not_gt h)

end HD44
