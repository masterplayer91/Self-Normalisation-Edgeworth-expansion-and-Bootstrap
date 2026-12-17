import HD44.RScoreRelative
import HD44.RLiftPrices
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {σ h : ℝ}
open Correction


open Wild45 (W₁ W₂)
open HD44.Six.Uniform.Cubic (UniformFitReduction)
variable {ω : Weights p C} {S V D R₀ c₀ τ j₀ L₀ : ℝ}


open Osc.Cubic.Observed
variable {U : ℝ}

open Tilt.Jet

theorem fitted_relative_all (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η a) (pr : Score.price η T κ ≤ D) :
    Relative n (trim Y) q a (mu n p) (lane4 p) D ∧
    Relative n (trim Y) q a (mu n p) (lane22 p) D ∧
    Relative n (trim Y) q a (mu n p) (lane6 p) D := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed r.small design mn (by norm_num : (1:ℝ) ≤ 4)
  have h := Tilt.fitted_central mn ep kp ku law loc lo rs design pa
  have lift := fun I hi => controlled_fit mn kp law r cl (I:=I) hi
  have qs := fit_scale η law.std cl r.cap loc
  exact ⟨Score.relative kp h loc lift mu_pos qs (size_lane4 p) (by decide) pr,
    Score.relative kp h loc lift mu_pos qs (size_lane22 p) (by decide) pr,
    Score.relative kp h loc lift mu_pos qs (size_lane6 p) (by decide) pr⟩

theorem population_derivatives (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (pos : located p q η (stepSize η) K) (r : Regime n p M κ)
    (sm : price K T (exp 4)*goalRate n p ≤ η/4) (pa : padded η a) (pr : Score.price η T κ ≤ D) :
    Relative n (rowsOf F) q a (√(Dsize n p)) (lane4 p) (D*fittedBase M T κ) ∧
    Relative n (rowsOf F) q a (√(Dsize n p)) (lane6 p) (D*fittedBase M T κ) := by
  have h := Tilt.pop_central kp ku ep law fac loc pos r sm pa
  have lift : ∀ I : Finset (Fin p), I.card ≤ order n p → Nonempty (Controlled (rowsOf F) I (4/κ)) :=
    fun I _ => controlled_pop kp law fac I
  have qs := pop_scale η law.std fac loc
  have sp := Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  have pn := zero_le_one.trans ((Score.price_one kp η T).trans pr)
  have pd := pr.trans (le_mul_of_one_le_right pn (fittedBase_one kp (zero_le_one.trans loc.Ap) M))
  exact ⟨Score.relative kp h loc lift sp qs (size_lane4 p) (by decide) pd,
    Score.relative kp h loc lift sp qs (size_lane6 p) (by decide) pd⟩

theorem chart_derivatives (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η (stepSize η) K) (tiny : T*widthGram n p M 4 ≤ stepSize η/4)
    (rs : goalRate n p < window η M K T κ) (pa : padded η a) (pr : Score.price η T κ ≤ D) :
    RelativeCosts P n M q a D := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  intro E cl
  have h := central_chart mn ep kp ku law loc pos tiny rs cl pa
  have lift := fun I hi => controlled_chart mn kp law r cl (I:=I) hi
  have qs := chart_scale η law.std cl r.cap loc
  exact ⟨Score.relative kp h loc lift mu_pos qs (size_lane4 p) (by decide) pr,
    Score.relative kp h loc lift mu_pos qs (size_lane6 p) (by decide) pr⟩

end SparseRank
end Counts
end HD44.Six
