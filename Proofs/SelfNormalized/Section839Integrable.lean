import SelfNormalized.Section839Transform
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
variable {p k:ℕ}
theorem FitRep.base {ρ : Vec p → ℝ} {F : (Fin p → ℂ) → ℂ}
    (h : FitRep ρ F) : Integrable ρ (fitStd p) := by
  simpa [fitPhase] using (h.intg 0).re

theorem FitRep.factor_intg {ρ : Vec p → ℝ} {F : (Fin p → ℂ) → ℂ}
    (h : FitRep ρ F) (A : Fin k → Vec p) (a : Vec k) :
    Integrable (fun w => |ρ w| * ∏ j,Real.exp (a j * fitFactor A w j)) (fitStd p) := by
  refine (h.intg (fitPull A (fun j => (a j:ℂ)))).norm.congr ?_
  filter_upwards with w
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,←fit_phase_eq, Complex.norm_exp,
    Complex.re_sum, ←Real.exp_sum]
  simp [Complex.mul_re]

end OrdinaryWildThreeHalves.EvenFit
