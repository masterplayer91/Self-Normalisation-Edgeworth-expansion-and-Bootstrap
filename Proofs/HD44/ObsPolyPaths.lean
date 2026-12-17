import HD44.ObsPolyJet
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

/-- The input to the population kernel, chosen independently of the sample. -/
def polynomials (P : RowLaw p) (n : ℕ) (q a : ℝ) : Correction.Faces n p :=
  fun j => (face P n (movingFace P n q a j)).eval P

def JetMass (P : RowLaw p) (n : ℕ) (q a A : ℝ) : Prop :=
  ∀ j, ∀ l : ℕ, 1 ≤ l → l ≤ 3 → derivativeMass n (movingFace P n q a j) l ≤ A

theorem empirical_polynomials (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p ≤ 1) (hm : JetMass P n q a A) (z : massPrice M (2*A) ≤ B) :
    Empirical P B (polynomials P n q a) := by
  intro j
  refine ⟨face P n (movingFace P n q a j),?_,rfl⟩
  have c := jets_bound (hm j 1 le_rfl (by decide)) (hm j 2 (by decide) (by decide))
    (hm j 3 (by decide) le_rfl)
  have h := tensor_mass mn mom rs (movingFace P n q a j 0) _ c
  exact ⟨h.total.trans z,h.number.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right z
    (zero_le_one.trans size_lb)))⟩

def curveRegular (P : RowLaw p) (Y : Rows n p) (q a : ℝ) (j : Fin p) : Prop :=
  ∀ v ∈ unitSeg, ContDiffAt ℝ 4 (movingFace P n q a j) (v • centered P Y)

theorem observed_paths (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η)) (ok : good P M 1 δ ω Y)
    (smooth : curveRegular P Y q a j)
    (four : Nonempty (Fourth P Y ω j q H (movingFace P n q a j))) :
    ∃ W : Majorant ω j (shiftMass ((1+4*M)^4) H),
      Nonempty (ObservedPath P Y q a (polynomials P n q a j Y) W) := by
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have central := fitted_central mn ep kp ku law loc lo rs ok.1 pa
  obtain ⟨d⟩ := four
  exact observed_path mn law.mom loc.small loc.sp.le smooth (endpoint P central j) d

theorem build_population {F : Counts.Mat p} (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ)
    (ku : 0 < K) (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η))
    (hm : JetMass P n q a A) (z : massPrice M (2*A) ≤ R)
    (smooth : ∀ Y : Rows n p, good P M 1 δ ω Y → ∀ j, curveRegular P Y q a j)
    (four : ∀ Y : Rows n p, good P M 1 δ ω Y → ∀ j,
      Nonempty (Fourth P Y ω j q H (movingFace P n q a j)))
    (jet : JetBound n F q B (goalRate n p) (fun _ => 0) (popJet P n F q a))
    (kernel : KernelEstimate (sample P n) (popLinear n p) (polynomials P n q a) n F q B T κ
      (goalRate n p) (fun _ => 0) (popApprox P n F q a)) :
    Nonempty (PopulationKernel P n F ω q a M T κ δ B R (shiftMass ((1+4*M)^4) H)) :=
  ⟨⟨polynomials P n q a,empirical_polynomials mn law.mom loc.small hm z,jet,
    fun Y hy j => observed_paths mn ep kp ku law loc lo rs ac hy (smooth Y hy j) (four Y hy j),
    kernel⟩⟩

end Observed
end Cubic
end Osc
end HD44.Six
