import HD44.SBumpGram
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Window Correction GaussianPair
open Counts.SparseRank Counts.SparseRank.Tilt
open Steps Tilt.Jet
open HD44.Six.Counts.SparseRank.TrialPoly (basisVec covar)
open TrialPoly.SBump
open TrialPoly (levelFloor level_pos location_lower)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p]
variable {q T r c : ℝ} {P : RowLaw p} {D : Rows p p} {x₀ : Slot p → ℝ}



/-- Uniform charge for both the mean and covariance jets of the Gaussian
affine transport. The derivative order is at most ten, comprising the six
probe derivatives and the four derivatives in the empirical chart. -/
def entryPrice (T : ℝ) :=
  max 1 (max |Bump.gramCost T| (meanPrice (levelFloor T) (Bump.scaleCost T)))

theorem entryPrice_one (T : ℝ) : 1 ≤ entryPrice T := le_max_left _ _

theorem Hentry_limited (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (loc : Location n p q T) (qr : q ≤ r) (diag : Bool)
    (vs : List (Full p)) (good : ∀ a ∈ vs, Bump.Limited n q a)
    (len : vs.length ≤ 10) (i j : Fin p) :
    |jet vs (fun u => Hentry P n D r q diag u i j) ((x₀,0),r)| ≤ entryPrice T :=
  (Bump.gram_price eq nl loc qr diag vs good len i j).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem mentry_limited (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (loc : Location n p q T) (qr : q ≤ r) (diag : Bool)
    (vs : List (Full p)) (good : ∀ a ∈ vs, Bump.Limited n q a)
    (len : vs.length ≤ 10) (i : Fin p) :
    |jet vs (fun u => mentry P n D r q diag u i) ((x₀,0),r)| ≤ entryPrice T :=
  (Bump.mean_price eq nl loc qr diag vs good len i).trans
    ((le_max_right _ _).trans (le_max_right _ _))

variable {d : ℕ} {L : Fin d → Fin p → Params p}

theorem Hentry_bound (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (loc : Location n p q T) (qr : q ≤ r) (diag : Bool)
    (size : LaneSize L) (vs : List (Axis p d)) (len : vs.length ≤ 10) (i j : Fin p) :
    |jet (vs.map (vector n q L)) (fun u => Hentry P n D r q diag u i j) ((x₀,0),r)| ≤
      entryPrice T :=
  Hentry_limited eq nl loc qr diag _ (Bump.directions_limited n loc.sp size vs)
    (by simpa only [List.length_map] using len) i j

theorem mentry_bound (eq : scatter P n x₀ = gram D) (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i)
    (loc : Location n p q T) (qr : q ≤ r) (diag : Bool)
    (size : LaneSize L) (vs : List (Axis p d)) (len : vs.length ≤ 10) (i : Fin p) :
    |jet (vs.map (vector n q L)) (fun u => mentry P n D r q diag u i) ((x₀,0),r)| ≤
      entryPrice T :=
  mentry_limited eq nl loc qr diag _ (Bump.directions_limited n loc.sp size vs)
    (by simpa only [List.length_map] using len) i

end HD44.Six.Osc.Cubic.Observed.Canon
