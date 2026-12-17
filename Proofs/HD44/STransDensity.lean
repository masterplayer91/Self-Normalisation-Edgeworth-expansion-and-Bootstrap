import HD44.RBlockTransform
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly.Affine
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open scoped ContDiff Matrix
open Winner (dot freq spatial)
open Tilt.Jet (Controlled)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t b r s : ℝ} {P : RowLaw p}
variable [NeZero m] [NeZero p] [NeZero n] {I : Finset (Fin p)} {D : Rows m p}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

variable {M N : Square m} {S : Set (Vec m)} {c : Vec m} {f : Vec m → ℝ}

/-- Probability of the affine preimage of a fixed set. -/
def imageMass (S : Set (Vec m)) (M : Square m) (c : Vec m) :=
  (freq m).real {z | M *ᵥ z + c ∈ S}

theorem shifted_density (N : Square m) (c z : Vec m) :
    spatial 0 z * exp (Laplace.lin feature z (energy N) + dot (N *ᵥ c) (N *ᵥ z)) =
      exp (dot (N *ᵥ c) (N *ᵥ c)/2) * spatial 0 (N *ᵥ (z-c)) := by
  have h : dot (N *ᵥ (z-c)) (N *ᵥ (z-c)) =
      dot (N *ᵥ z) (N *ᵥ z) - 2 * dot (N *ᵥ c) (N *ᵥ z) + dot (N *ᵥ c) (N *ᵥ c) := by
    rw [Matrix.mulVec_sub]
    simp only [dot,Pi.sub_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have e (v : Vec m) : dot (0-v) (0-v) = dot v v := by simp [dot]
  rw [spatial_formula,spatial_formula,e,e,h,quad,mul_assoc,← exp_add,
    mul_left_comm (exp _),← exp_add]
  ring_nf

theorem shifted_pot (ms : MeasurableSet S)
    (hf : ∀ z, f z = Laplace.lin feature z (energy N) + dot (N *ᵥ c) (N *ᵥ z)) :
    (∫ z in S, exp (f z) ∂freq m) =
      exp (dot (N *ᵥ c) (N *ᵥ c)/2) * pot {z | z + c ∈ S} (energy N) := by
  rw [← integral_indicator ms,gaussian_integral,pot_repr,←integral_const_mul]
  rw [← integral_add_right_eq_self
    (fun z => spatial 0 z * S.indicator (fun z => exp (f z)) z) c]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  by_cases hz : z+c ∈ S
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z ∈ {y | y + c ∈ S} from hz),
      hf,shifted_density,add_sub_cancel_right]
  · simp [hz]

theorem image_ratio (ms : MeasurableSet S) (inv : N * M = 1)
    (hf : ∀ z, f z = Laplace.lin feature z (energy N) + dot (N *ᵥ c) (N *ᵥ z)) :
    imageMass S M c = (∫ z in S, exp (f z) ∂freq m) / (∫ z, exp (f z) ∂freq m) := by
  have mu := shifted_pot MeasurableSet.univ hf
  simp only [Set.mem_univ,Set.setOf_true,setIntegral_univ] at mu
  rw [shifted_pot ms hf,mu,mul_div_mul_left _ _ (exp_pos _).ne']
  exact ratio (ms.preimage (measurable_id.add_const c)) inv

end HD44.Six.Counts.SparseRank.TrialPoly.Affine
