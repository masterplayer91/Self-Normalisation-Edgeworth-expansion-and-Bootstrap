import HD44.FullScatter
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {l : Labels ι p} {hw : Weight ν} {b : Base ι} {a : Tensor ι n}
  {Ω : Type} [MeasurableSpace Ω] {X : Ω → Vec n}

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}

theorem remove_density {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (bg : BD g) (f : Ω → E) :
    Mill.Z μ g • (∫ x, f x ∂μ.tilted g) = ∫ x, exp (g x) • f x ∂μ := by
  have hp := integral_exp_pos (bg.ex.int μ)
  rw [integral_tilted,← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_smul,Mill.Z,mul_div_cancel₀ _ hp.ne']

theorem event_payment (bg : BD g) (U : Set Ω) (um : MeasurableSet U) (b : ℝ) :
    Mill.Z μ g * (μ.tilted g).real U ≤
      exp (-b) * Mill.Z μ (fun x => 2*g x) + μ.real U * exp b := by
  have h := remove_density (μ:=μ) bg (U.indicator (1 : Ω → ℝ))
  haveI : IsProbabilityMeasure (μ.tilted g) := isProbabilityMeasure_tilted (bg.ex.int μ)
  rw [integral_indicator_one um,smul_eq_mul] at h
  have big := ((BD.const 2).mul bg).ex.int μ
  have e (x : Ω) : exp (g x) • U.indicator (1 : Ω → ℝ) x ≤
      exp (-b)*exp (2*g x) + U.indicator (fun _ => exp b) x := by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Pi.one_apply,smul_eq_mul,mul_one]
      rcases le_total (g x) b with q|q
      · exact le_add_of_nonneg_of_le (by positivity) (exp_le_exp.mpr q)
      · apply le_add_of_le_of_nonneg _ (exp_pos _).le
        rw [←exp_add];exact exp_le_exp.mpr (by linarith)
    · simp [hx];positivity
  have i : Integrable (fun x => exp (g x) • U.indicator (1 : Ω → ℝ) x) μ := by
    simp_rw [smul_eq_mul]
    refine (bg.ex.int μ).mono' ((bg.ex.m).mul (measurable_one.indicator um)).aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ U <;> simp [hx,abs_of_pos (exp_pos _),(exp_pos _).le]
  have j := big.const_mul (exp (-b))
  have k := (integrable_const (μ:=μ) (exp b)).indicator um
  rw [h]
  refine (integral_mono i (j.add k) e).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add j k,integral_const_mul,integral_indicator_const _ um,smul_eq_mul]
  rfl

end Cubic
end Uniform
end HD44.Six
