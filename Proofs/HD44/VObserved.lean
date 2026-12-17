import HD44.VPositive
import HD44.VMatch
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {η M κ K b ρ : ℝ}

open Uniform.Cubic
open Osc.Retain (density lowPart Reduced signedDensity observed_match)
variable {n p k : ℕ} [NeZero n] [NeZero p]
variable {P : RowLaw p} {F : Mat p} {I : Finset (Fin p)}
variable {Y : Faces n p} {D : Set (Rows n p)} {a t : Vec p}
variable {q B L G J c σ z T : ℝ}

open Osc.Retain (region uniform_reduced region_faces popWave_tensor)
open Osc.Cubic (Tensor)

def baseLevel (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) : Vec p :=
  fun j => movingFace P n q a j 0

/-- The chosen representation preserves the actual threshold at the
origin. There is no recentering by a population substitute. -/
def ObservedReady (P : RowLaw p) (n : ℕ) [NeZero n] (q a A R T κ J c L G : ℝ)
    (f : Fin p → Osc.Cubic p) :=
  (∀ j,(f j).Normalized n P A) ∧
  (∀ j,polynomials P n q a j = (f j).face) ∧
  (∀ j,(f j).const = baseLevel P n q a j) ∧
  PositiveFaces (polynomials P n q a) (region n f R) q ∧
  Reduced P n (polynomials P n q a) (baseLevel P n q a) (region n f R) q T κ J c L G

/-- Unconditional Fourier truncation for the actual observed polynomial,
including a single common sample chart before the minor and tilt choices. -/
theorem observed_high (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (bp : 0 < b) (ru : ρ < 1) :
    let T := locationCost η K
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c L G : ℝ, 0 < c → 0 ≤ L → 0 ≤ G →
    ∃ J : ℝ, 1 ≤ J ∧ ∃ R : ℝ, 0 ≤ R ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
          ∃ f : Fin p → Osc.Cubic p, ObservedReady P n q a A R T κ J c L G f := by
  let T := locationCost η K
  obtain ⟨A,ap,τ₀,p₀,coeff⟩ := observed_tensors (b:=b) (ρ:=ρ) ep mn kp ku
  have an : 1 ≤ 3*A := by linarith
  refine ⟨3*A,an,?_⟩
  intro c L G cp ln gn
  obtain ⟨J,jp,R,rn,τ₁,p₁,reduce⟩ := uniform_reduced (κ:=κ) (K:=K) mn bp ru an cp
    (one_location ep K) ln gn
  obtain ⟨τ₂,p₂,guard⟩ := observed_positive (A:=3*A) (R:=R) (b:=b) (ρ:=ρ) ep mn kp ku
  refine ⟨J,jp,R,rn,min τ₀ (min τ₁ τ₂),lt_min p₀ (lt_min p₁ p₂),?_⟩
  intro n p hn hp rate rs P law a ac q loc lo pos F fac
  simp only [lt_min_iff] at rate
  obtain ⟨r₀,r₁,r₂⟩ := rate
  let g : Fin p → Tensor p := fun j => face P n (movingFace P n q a j)
  have hg : ∀ j,(g j).Bounded n A := coeff n p r₀ rs P law a ac q loc lo pos F fac
  obtain ⟨f,norm,exactY,exactA⟩ := popWave_tensor (g:=g) mn law.mom loc.small ap hg
  have hf : ∀ j,polynomials P n q a j = (f j).face := exactY
  have ha : ∀ j,(f j).const = baseLevel P n q a j := exactA
  have res := reduce n p r₁ P law f norm (polynomials P n q a) hf q loc
  rw [show (fun j => (f j).const) = baseLevel P n q a from funext ha] at res
  refine ⟨f,norm,hf,ha,?_,res⟩
  intro k ko X hx j
  have near := (abs_le.mp (region_faces norm hf ha rn X hx j)).1
  have far := guard n p r₂ rs P law a ac q loc lo pos k ko j
  change _ ≤ baseLevel P n q a j at far
  linarith only [near,far]

end HD44.Six.Counts.SparseRank
