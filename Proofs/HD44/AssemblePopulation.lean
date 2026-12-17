import HD44.AssembleDesign
import HD44.ObsPolyCovered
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

def PopulationData (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p) (ω : Weights p C)
    (q a M T κ δ B Z H η D : ℝ) : Prop :=
  (∃ U : ℝ, Horizontal P n q a η T U ∧ massPrice M (2*U) ≤ Z) ∧
  (Tilt.Jet.Relative n (rowsOf F) q a (√(Dsize n p)) (Tilt.Jet.lane4 p) (D*fittedBase M T κ) ∧
    Tilt.Jet.Relative n (rowsOf F) q a (√(Dsize n p)) (Tilt.Jet.lane6 p) (D*fittedBase M T κ)) ∧
  RelativeCosts P n M q a D ∧
  LineCost P n M q a η T δ ω H ∧
  KernelEstimate (sample P n) (popLinear n p) (polynomials P n q a) n F q B T κ
    (goalRate n p) (fun _ => 0) (popApprox P n F q a)

theorem concrete_population (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (rs : goalRate n p < window η M K T κ)
    (pos : located p q η (stepSize η) K)
    (rw : goalRate n p < relativeWindow η M K T κ D (stepSize η))
    (lp : 1 ≤ D)
    (fb : 1 ≤ D*fittedBase M T κ)
    (costs : FaceBudget η T K M (6*(Tilt.Jet.wordFactor*(D*fittedBase M T κ))) A B U)
    (sm : price K T (exp 4)*goalRate n p ≤ η/4)
    (ac : a ∈ Set.Icc η (1-η))
    (data : PopulationData P n F ω q a M T κ δ B Z H η D) :
    Nonempty (PopulationKernel P n F ω q a M T κ δ B Z (shiftMass ((1+4*M)^4) H)) := by
  obtain ⟨⟨U₀,hm,z⟩,mass,cost,four,integral⟩ := data
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have cc := Tilt.pop_central kp ku ep law fac loc pos (regime mn kp (lt_min_iff.mp rs).1) sm pa
  have words : Tilt.Jet.WordPop n F q a (D*fittedBase M T κ) :=
    ⟨Tilt.Jet.pop_relative_words cc fb law fac mass.1,
     Tilt.Jet.pop_relative_words cc fb law fac mass.2⟩
  exact population_witness_relative mn ep kp ku law loc pos (step_pos ep) rw ac lp cost hm z four
    (Tilt.Jet.pop_faces_bound mn cc law.mom ku law fac loc costs.dn (Tilt.Jet.word_pop (zero_le_one.trans fb) words) costs.h1 costs.hp costs.pop)
    integral

end SparseRank
end Counts
end HD44.Six
