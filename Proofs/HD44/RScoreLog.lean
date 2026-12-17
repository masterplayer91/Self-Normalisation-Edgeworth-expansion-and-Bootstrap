import HD44.RScoreDot
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet.Score
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Winner (dot freq likelihood translated_mass)
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)}
variable {l t q η T α M κ K c b B C A H : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V}
variable {θ : V → Directions m} {z : Space m} {S : Set (Vec m)}

def logLike (θ : V → Directions m) (z : Space m) (y : V) :=
  Laplace.lin feature z (coef (θ y))

theorem smooth_log (sm : ContDiffAt ℝ ∞ θ x) (z : Space m) :
    ContDiffAt ℝ ∞ (logLike θ z) x :=
  (Laplace.lin feature z).contDiff.comp_contDiffAt x
      ((smooth_coef m).comp_contDiffAt x sm)

theorem log_jet (sm : ContDiffAt ℝ ∞ θ x) (z : Space m) (vs : List V) :
    jet vs (logLike θ z) x =
      (∑ i,weight i z * dot (row θ x vs i) z.2.2) +
      (-1/2) * (∑ i,∑ j,weight i z * weight j z *
        jet vs (fun y => dot (θ y i) (θ y j)) x) := by
  let a := fun i y => dot (θ y i) z.2.2
  let b := fun i j y => dot (θ y i) (θ y j)
  have ha (i) : ContDiffAt ℝ ∞ (a i) x :=
    ContDiffAt.sum (f:=fun j y => θ y i j * z.2.2 j) fun j _ =>
      (theta_coord sm i j).mul contDiffAt_const
  have hb (i j) : ContDiffAt ℝ ∞ (b i j) x :=
    ContDiffAt.sum (f:=fun r y => θ y i r * θ y j r) fun r _ =>
      (theta_coord sm i r).mul (theta_coord sm j r)
  let P := fun y => ∑ i,weight i z*a i y
  let U := fun i y => ∑ j,weight i z * weight j z*b i j y
  have sp : ContDiffAt ℝ ∞ P x :=
    ContDiffAt.sum (f:=fun i y => weight i z*a i y) fun i _ => contDiffAt_const.mul (ha i)
  have su (i) : ContDiffAt ℝ ∞ (U i) x :=
    ContDiffAt.sum (f:=fun j y => weight i z * weight j z *b i j y)
      fun j _ => contDiffAt_const.mul (hb i j)
  have eq : logLike θ z = fun y => 1*P y+(-1/2)*(∑ i,U i y) := by
    funext y
    rw [logLike,Tilt.exponent,pair_shift,inner_shift]
    simp only [P,U,a,b]
    ring
  rw [eq,jtwo sp (ContDiffAt.sum (f:=U) (fun i _ => su i)),one_mul,
    jsum U su,show jet vs P x = _ from jlin (fun i => weight i z) a ha vs]
  congr 1
  · exact sum_congr rfl (fun i _ => congrArg (weight i z * ·) (project sm i z.2.2 vs))
  · congr 1
    exact sum_congr rfl fun i _ => jlin (fun j => weight i z*weight j z) (b i) (hb i) vs

end HD44.Six.Counts.SparseRank.Tilt.Jet.Score
