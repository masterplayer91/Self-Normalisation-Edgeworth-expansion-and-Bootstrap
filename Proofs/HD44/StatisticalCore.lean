import HD44.Tuning
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}

/-- The residual analytic assertions at arbitrarily generous choices of the
numerical constants. Their dependence on the fixed law-class parameters
is allowed. None of them may depend on n or p. -/
def StatisticalCore (η M κ K b ρ : ℝ) : Prop :=
  ∃ C B H A : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 < H ∧ 1 ≤ A ∧
    ∃ᶠ J in atTop, ∃ᶠ L in atTop, ∃ᶠ δ in 𝓝[>] (0:ℝ),
      ∃ τ : ℝ, 0 < τ ∧ JetCore η M κ K b ρ C B J A L δ H τ

/-- Conditional, not a proof of StatisticalCore. All scalar compatibility
conditions and the extensions to large rates are discharged. -/
theorem coverage_from_core (en : 0 < η) (eu : η < 1/2)
    (mn : 0 ≤ M) (kn : 0 ≤ κ) (kp : 0 < K)
    (core : StatisticalCore η M κ K b ρ) :
    HD44.Target η M κ K b ρ := by
  obtain ⟨C,B,H,A,cn,bn,hp,ap,g⟩ := core
  obtain ⟨J,gj,tj⟩ := (g.and_eventually (tuning en ap M K B H)).exists
  obtain ⟨L,gl,tl⟩ := (gj.and_eventually tj).exists
  obtain ⟨δ,⟨τ,tp,d⟩,u⟩ := (gl.and_eventually tl).exists
  exact theorem44_of_jets u.constants u.price u.lp eu mn cn bn kn kp
    u.base u.strip u.move hp u.cutoff u.coefficient tp d

end Correction
end HD44.Six
