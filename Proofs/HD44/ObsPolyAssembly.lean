import HD44.ObsPolyPeak
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}


def PointwiseFourth (P : RowLaw p) (n : ℕ) (M q a δ : ℝ) (ω : Weights p C) (H : ℝ) :=
  ∀ Y : Rows n p, good P M 1 δ ω Y → ∀ j,
    ∀ v ∈ unitSeg, FourthAt ω j q H (movingFace P n q a j) (v • centered P Y)

theorem observed_paths_pointwise (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η r K) (tiny : T*widthGram n p M 4 ≤ r/4)
    (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η))
    (cost : CostBound P n M q a η T L) (room : L * widthGram n p M 4 ≤ η/2)
    (four : PointwiseFourth P n M q a δ ω H)
    (ok : good P M 1 δ ω Y) (j : Fin p) :
    ∃ W : Majorant ω j (shiftMass ((1+4*M)^4) H),
      Nonempty (ObservedPath P Y q a (polynomials P n q a j Y) W) := by
  have smooth := smooth_of_cost mn ep kp ku law loc pos tiny rs ac ok.1 cost room j
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have cl : withinChart P n M (gram (trim Y)) :=
    close_trimmed reg.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  have central := central_chart mn ep kp ku law loc pos tiny rs cl pa
  exact path_at_peak mn law.mom loc.small loc.sp.le smooth (endpoint P central j) (four Y ok j)

/-- Construct the entire population-kernel witness from scalar size
bounds on Gaussian derivatives and the population comparison. Smoothness,
the empirical expansion, and the majorants are proved here. -/
theorem population_witness {F : Counts.Mat p} (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ)
    (ku : 0 < K) (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η r K) (tiny : T*widthGram n p M 4 ≤ r/4)
    (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η))
    (cost : CostBound P n M q a η T L) (room : L * widthGram n p M 4 ≤ η/2)
    (hm : JetMass P n q a A) (z : massPrice M (2*A) ≤ R)
    (four : PointwiseFourth P n M q a δ ω H)
    (jet : JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q a))
    (kernel : KernelEstimate (sample P n) (popLinear n p) (polynomials P n q a) n F q B T κ
      (goalRate n p) (fun _ => 0) (popApprox P n F q a)) :
    Nonempty (PopulationKernel P n F ω q a M T κ δ B R (shiftMass ((1+4*M)^4) H)) :=
  ⟨⟨polynomials P n q a,empirical_polynomials mn law.mom loc.small hm z,jet,
    fun _ hy => observed_paths_pointwise mn ep kp ku law loc pos tiny rs ac cost room four hy,
    kernel⟩⟩

end Observed
end Cubic
end Osc
end HD44.Six
