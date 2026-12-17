import SelfNormalized.Section825RunExpansion
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

variable [NeZero p] {b ρ:ℝ}

theorem weighted_damping_design (P:RowLaw p) (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1):
    ∃ a:ℝ, 0<a ∧ ∀ r:ℕ, ∃ A:ℝ, 0<A ∧ ∀ n:ℕ, ∀ [NeZero n],
      (n:ℝ)^r * (Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))).real
        {x | ¬ PathDamping (rawFeature p 4) a x} ≤ A/(n:ℝ)^2 := by
  obtain ⟨a,c,N,ap,cp,h⟩:=path_damping_design P gap bp ru
  refine ⟨a,ap,?_⟩
  intro r
  have cp':=expCost_pos cp (r+2)
  let B:=(liftDim p 4:ℝ)^2 * (2*expCost c (r+2))
  have bn:0≤B:=by unfold B;positivity
  refine ⟨(1+(N:ℝ)^(r+2))+B,by positivity,?_⟩
  intro n inst
  by_cases large:N≤n
  · refine (mul_le_mul_of_nonneg_left (h n large) (by positivity:(0:ℝ)≤(n:ℝ)^r)).trans ?_
    rw [show (n:ℝ)^r*((liftDim p 4:ℝ)^2*(2*exp (-c*n)))=
      (liftDim p 4:ℝ)^2*(2*((n:ℝ)^r * exp (-c*n))) by ring]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_to_power cp r 2 n)
      (by norm_num:(0:ℝ)≤2)) (sq_nonneg _)).trans ?_
    rw [←mul_div_assoc,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let Q:=Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
  letI : IsProbabilityMeasure Q:=Measure.pi.instIsProbabilityMeasure _
  refine (mul_le_mul_of_nonneg_left (measureReal_le_one (μ:=Q)) (by positivity:(0:ℝ)≤(n:ℝ)^r)).trans ?_
  rw [mul_one,le_div_iff₀ (by positivity),←pow_add]
  exact (pow_le_pow_left₀ np.le (Nat.cast_le.mpr (le_of_not_ge large)) _).trans
    ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right bn))

end SelfNormalized.TwoRunBounds
end
