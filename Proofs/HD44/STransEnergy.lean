import HD44.SCommon
import HD44.STransResolvent
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Canon
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Counts.SparseRank
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly (Coord Arr Square Pair backward forward feature energy liftRow fixed)
open TrialPoly.Resolvent (precision)
open Winner (dot freq)
open Tilt.Jet (Controlled)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t b r s : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {I : Finset (Fin p)} {D : Rows p p}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
variable {x₀ : Slot p → ℝ} {diag : Bool}

/-- Both quadratic and linear terms in the log density with respect to
the unperturbed standard normal. The constant cancels in the ratio. -/
def mixCoeff (a : Pair n) (c : Vec n) : Feat n → ℝ :=
  Sum.elim (energy (backward a)) (precision a c)

theorem mixCoeff_zero (n : ℕ) : mixCoeff (0 : Pair n) 0 = 0 := by
  funext i
  rcases i with i | j
  · exact congrFun (TrialPoly.energy_zero n) i
  · simp [mixCoeff,precision]

theorem mixCoeff_smooth {a : X → Pair n} {c : X → Vec n}
    (aha : ContDiffAt ℝ ∞ a x) (ch : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (fun u => mixCoeff (a u) (c u)) x := by
  have h (i j : Fin n) : ContDiffAt ℝ ∞ (fun u => backward (a u) i j) x := by
    have e : ContDiffAt ℝ ∞ (fun u => ((a u).2-(a u).1) (i,j)) x :=
      (contDiffAt_pi.mp (aha.snd.sub aha.fst)) (i,j)
    exact (contDiffAt_const.add e).add e
  rw [contDiffAt_pi]
  intro z
  rcases z with i | j
  · exact (contDiffAt_pi.mp ((TrialPoly.energy_smooth n).comp_contDiffAt x aha)) i
  · change ContDiffAt ℝ ∞ (fun u => precision (a u) (c u) j) x
    simp only [precision,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    exact ContDiffAt.sum fun i _ => (h i j).mul
      (ContDiffAt.sum fun l _ => (h i l).mul (contDiffAt_pi.mp ch l))

theorem mixCoeff_lin (a : Pair n) (c z : Vec n) :
    Laplace.lin mixFeature z (mixCoeff a c) =
      Laplace.lin TrialPoly.feature z (TrialPoly.energy (backward a)) +
        dot (backward a *ᵥ c) (backward a *ᵥ z) := by
  rw [Laplace.lin_eval,Fintype.sum_sum_type,Laplace.lin_eval]
  congr 1
  · change dot z (precision a c) = _
    rw [precision,TrialPoly.Resolvent.dual,Matrix.transpose_transpose]
    exact dotProduct_comm _ _

theorem mixPot_integral {S : Set (Vec n)} (ms : MeasurableSet S) (E : Feat n → ℝ) :
    mixPot S E = ∫ z in S, exp (Laplace.lin mixFeature z E) ∂freq n := by
  rw [mixPot,Laplace.transform,←integral_indicator ms]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ S <;> simp [Laplace.val,hz]

theorem mixPot_ratio {S : Set (Vec n)} {a : Pair n} (ms : MeasurableSet S)
    (inv : backward a * forward a = 1) (c : Vec n) :
    TrialPoly.Affine.imageMass S (forward a) c =
      mixPot S (mixCoeff a c) / mixPot Set.univ (mixCoeff a c) := by
  rw [mixPot_integral ms,mixPot_integral MeasurableSet.univ,setIntegral_univ]
  exact TrialPoly.Affine.image_ratio ms inv (mixCoeff_lin a c)

end HD44.Six.Osc.Cubic.Observed.Canon
