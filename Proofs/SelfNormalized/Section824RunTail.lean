import SelfNormalized.Section824RunWindow
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

open SelfNormalized.Specification (liftGap)
variable {Ω : Type*} {d : ℕ} {a b ρ δ α c : ℝ}

def expCost (c : ℝ) (r : ℕ) : ℝ := (r.factorial:ℝ) / c^r

theorem expCost_pos (cp : 0 < c) (r : ℕ) : 0 < expCost c r :=
  div_pos (by exact_mod_cast Nat.factorial_pos r) (by positivity)

theorem exp_to_power (cp : 0 < c) (m r n : ℕ) [NeZero n] :
    (n:ℝ)^m * exp (-c*n) ≤ expCost c (m+r) / (n:ℝ)^r := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have fp : 0 < ((m+r).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h := (div_le_iff₀ fp).mp (Real.pow_div_factorial_le_exp (c*n) (by positivity) (m+r))
  rw [mul_pow,pow_add (n:ℝ)] at h
  rw [expCost, neg_mul, exp_neg, ← div_eq_mul_inv,div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

/-- Uniform control of a polynomially weighted Fourier tail for one
design. Both the law and the interpolation parameter may be chosen
after observing the sample. -/
def HighRemainder (Y : Fin d → Ω → ℝ) (x : Fin n → Ω) (δ E : ℝ) (m l : ℕ) : Prop :=
  ∀ ν : ProbabilityMeasure ℝ, ν = runOneLaw ∨ ν = runTwoLaw →
    ∀ α ∈ Icc (0:ℝ) 1, ∀ D : Finset (Fin n), D.card ≤ 4 →
    ∀ g : Frequencies d → ℂ, Continuous g →
      (∀ z ∈ highWindow d n m α δ, ‖g z‖ ≤ (n:ℝ)^l) →
      let F := fun z : Frequencies d => g z * pathTransform ν α Y x D z.1 z.2
      IntegrableOn F (highWindow d n m α δ) ∧
        (∫ z in highWindow d n m α δ, ‖F z‖) ≤ E

theorem high_of_path [NeZero n] {Y : Fin d → Ω → ℝ}
    {x : Fin n → Ω} (good : PathDamping Y a x) (ap : 0 < a)
    (dp : 0 < δ) (m l r : ℕ) :
    HighRemainder Y x δ
      ((2:ℝ)^(2*d)*expCost (a*min 1 δ) (l+m*(2*d)+r)/(n:ℝ)^r) m l := by
  intro ν law α ha D small g gc gb
  have h := integrated_high_window good ap law ha small δ m l g gc gb
  refine ⟨h.1,h.2.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exp_to_power (by positivity) _ _ _) (by positivity)

/-- An arbitrary polynomial cutoff and an arbitrary inverse-power target.
The integral and its exceptional probability both satisfy the requested
precision, uniformly over all intermediate products and omissions.
The only assumption on the data law is its stated fourth-lift gap. -/
theorem integrated_path_remainder [NeZero p] (P : RowLaw p)
    (gap : liftGap P 4 b ρ) (bp : 0 < b) (ru : ρ < 1)
    (dp : 0 < δ) (m l r : ℕ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ n : ℕ, ∀ [NeZero n],
      (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
        {x | ¬ HighRemainder (rawFeature p 4) x δ (C/(n:ℝ)^r) m l} ≤ K/(n:ℝ)^r := by
  obtain ⟨a,c,N,ap,cp,design⟩ := path_damping_design P gap bp ru
  let d := liftDim p 4
  let K := 1+(N:ℝ)^r + (d:ℝ)^2*2*expCost c r
  have f := expCost_pos cp r
  have g := expCost_pos (mul_pos ap (lt_min zero_lt_one dp)) (l+m*(2*d)+r)
  refine ⟨(2:ℝ)^(2*d)*expCost (a*min 1 δ) (l+m*(2*d)+r),K,by positivity,by unfold K; positivity,?_⟩
  intro n inst
  by_cases large : N ≤ n
  · have h : exp (-c*n) ≤ expCost c r/(n:ℝ)^r := by
      simpa only [pow_zero,one_mul,zero_add] using exp_to_power cp 0 r n
    have cost : (d:ℝ)^2 * (2*exp (-c*n)) ≤ K/(n:ℝ)^r := by
      rw [←mul_assoc]
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d:ℝ)^2*2)).trans ?_
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    refine le_trans (measureReal_mono ?_) ((design n large).trans cost)
    exact fun x failed good => failed (high_of_path good ap dp m l r)
  · letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))) :=
      Measure.pi.instIsProbabilityMeasure _
    have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    refine measureReal_le_one.trans ((one_le_div (by positivity)).mpr ?_)
    have nn : (n:ℝ)^r ≤ (N:ℝ)^r := pow_le_pow_left₀ np.le (Nat.cast_le.mpr (le_of_not_ge large)) _
    unfold K
    exact nn.trans ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity)))

#print axioms integrated_path_remainder

end SelfNormalized.TwoRunBounds
end
