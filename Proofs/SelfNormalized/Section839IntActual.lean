import SelfNormalized.Section839IntProfile
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base EvenFit.Motion EvenFit.Moving
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {ι:Type*} [Fintype ι] {B Λ L₀ r B₀ g s:ℝ}

def profileBudget (M B Λ L₀ r u ρ B₀ : ℝ) :=
  profileCost (L₀*r) ((B*√Λ)^2 * energy M (B₀^4)) u ρ

theorem profileBudget_pos (mn:0≤M) (ru:ρ<1) : 0<profileBudget M B Λ L₀ r u ρ B₀ :=
  profileCost_pos (by unfold energy; positivity) ru

/-- Monotone replacement of the fourth multiplier moment by the support
envelope. The Cramér and tilt parameters remain unchanged. -/
theorem profileCost_class {τ B₀:ℝ} (mn:0≤M) (ru:ρ<1) (cap:|τ|≤B₀^4) :
    profileCost (L₀*r) ((B*√Λ)^2 * energy M τ) u ρ ≤ profileBudget M B Λ L₀ r u ρ B₀ := by
  have hu : factor τ ≤ factor (B₀^4) := by
    unfold factor
    rw [abs_of_nonneg (show 0 ≤ B₀^4 by positivity)]
    exact add_le_add le_rfl cap
  have aa : (B*√Λ)^2 * energy M τ ≤ (B*√Λ)^2 * energy M (B₀^4) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold energy
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (factor_pos _).le hu 2) (by positivity)
  have cp : 0 < cushion ρ := by unfold cushion; linarith
  have ka : weight ((B*√Λ)^2 * energy M τ) ρ u ≤ weight ((B*√Λ)^2 * energy M (B₀^4)) ρ u := by
    unfold weight
    apply add_le_add
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl aa) cp.le)
    · rw [div_pow,div_pow,mul_pow (2*u),mul_pow (2*u)]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold energy; positivity) (add_le_add le_rfl aa) 2) (sq_nonneg _)
  unfold profileBudget profileCost intervalPrice
  apply max_le_max ka
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ka (by norm_num)) (sqrt_nonneg _)

variable [NeZero n] [NeZero p]
/-- Simultaneous concentration at the D²/n scale for the two measures
used in the actual endpoint strip inequalities. The tilt may also be zero.
No bound on the tangent parameter b or the fixed row parameter d is needed. -/
theorem actual_profiles
    (w : Weights ι p) (law:dataClass P M κ U) (mn:0≤M) (bn:0≤B) (rn:0≤r)
    (gn:0≤g) (gb:g≤B*√D) (dd:logSize n p≤D) (dl:D≤Λ*logSize n p)
    (ss:|s|≤L₀*√(logSize n p)) (gap:projectedGap P 1 u ρ)
    (up:0<u) (r0:0≤ρ) (r1:ρ<1) (bal:n≤3*m) (j:Fin p) (τ d b:ℝ) :
    let Y := scaled n g (rowScore P w τ d)
    let R := fun μ : Measure (Rows m p) => profile μ (adjusted n b j Y) (logSize n p^2/n)
    let C := profileCost (L₀*r) ((B*√Λ)^2 * energy M τ) u ρ
    (0≤R (Base.sample P m) ∧ R (Base.sample P m) ≤ C) ∧
    (0≤R (tilt n m P s r j) ∧ R (tilt n m P s r j) ≤ C) := by
  intro Y R C
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have ep : 0 < logSize n p^2/n := by positivity
  have ln := nonneg_of_mul_nonneg_left ((abs_nonneg s).trans ss) (sqrt_pos.mpr dp)
  have lnn := nonneg_of_mul_nonneg_left ((dp.le.trans dd).trans dl) dp
  have hscale : g ≤ (B*√Λ)*√(logSize n p) := by
    refine gb.trans ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt dl) bn).trans_eq ?_)
    rw [sqrt_mul lnn,←mul_assoc]
  have en : 0 ≤ energy M τ := by unfold energy; positivity
  have sc := scaled_score (actual_score law mn w τ d) en gn hscale
  have h (z:ℝ) (sz:|z|≤L₀*√(logSize n p)) :
      0≤R (tilt n m P z r j) ∧ R (tilt n m P z r j)≤C := by
    let h := r*√n/√(logSize n p)
    let v := fun x : Vec p => (z/√n)*cut h (x j)
    have vm : Measurable v := measurable_const.mul ((cut_measurable h).comp (measurable_pi_apply j))
    have cap : ∀ x, |v x|≤L₀*r := (cut_cap sz le_rfl rn j).2
    have eq : tilt n m P z r j = Base.sample (rowTilt P v vm cap) m :=
      sample_tilt_eq P v vm cap m
    rw [eq]
    exact ⟨(profile_finite _ _ ep).1,
      profile_adjusted j v vm cap gap up r0 r1 (mul_nonneg ln rn)
        (mul_nonneg (sq_nonneg _) en) sc bal b⟩
  refine ⟨?_,h s ss⟩
  have hz:=h 0 (by rw [abs_zero]; exact (abs_nonneg _).trans ss)
  have eq : tilt n m P 0 r j = Base.sample P m := by
    unfold tilt
    simp only [zero_div, zero_mul, sum_const_zero]
    exact tilted_const (Base.sample P m) 0
  rwa [eq] at hz

#print axioms profileCost_class
#print axioms actual_profiles
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
