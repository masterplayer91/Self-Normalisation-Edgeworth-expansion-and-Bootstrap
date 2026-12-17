import HD44.WXTruncated
import HD44.WYGrowth
import HD44.WYDecay
import HD44.WYTailDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

variable {W : Weights p C} {b ρ δ α S σ R₀ j₀ L₀ c₀ : ℝ} {F : Mat p}
variable {ν : ProbabilityMeasure ℝ}

open Uniform.Cubic (extendI len pre_meas prefactor posWeight posWeight_meas inversion
  signedTransform signed_exchange signedLow blockTransform outside outside_meas)
variable {g : ℝ} {x : Vec p} {v : I → ℝ}


open Uniform.Cubic (lowDensity density_identity)
variable {R J U τ : ℝ}
open Uniform.Cubic (selectSigns select_abs)

open Uniform.Cubic (scaleB)
variable {V X Z sign r' : ℝ}

open GaussianPair

def correctionWave (Y : Rows n p) (q t r : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (u : I → Bool) (x v : I → ℝ) :=
  gaussianWave Y I κ u x v * (polyWave Y q t r I κ u x v - 1)

def fullCorrection (Y : Rows n p) (q t r : ℝ) (I : Finset (Fin p)) (κ : ℝ) :=
  fullMass I (boundAt (trim Y) q t) (correctionWave Y q t r I κ)

theorem correction_cont (Y : Rows n p) (q t r : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (u : I → Bool) : Continuous (Function.uncurry (correctionWave Y q t r I κ u)) :=
  (gaussianWave_cont Y I κ u).mul ((polyWave_cont Y q t r I κ u).sub continuous_const)

/-- What remains is an exact deterministic identity between two functions
of a regular design. The finite differences on the right have already
been evaluated as derivatives. No error rate occurs in this identity. -/
def GaussianJetIdentity (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < window η M K T κ →
  ∀ P : RowLaw p, Laws P M κ K b ρ →
  ∀ q, Location n p q T → lowerChart P n M 4 q η →
  ∀ Y : Rows n p, Mill.design P M Y → ∀ t, padded η t →
  ∀ ν, ν = W₁ ∨ ν = W₂ →
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    fullCorrection Y q t (Wild45.raw ν 4) I κ = Tilt.fittedDeriv Y q t (Wild45.raw ν 4) I

theorem full_decay (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (rl : goalRate n p < Mill.limit η M K)
    (ok : good P M 1 δ W Y) (pa : padded η t)
    (ba : uniformPrice η T κ*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : W.w = invoice F q A)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (size : (I.card:ℝ) ≤ Dsize n p) (u : I → Bool) :
    Inversion.Decay n (waveDecay (polyPrice M κ (trialR η M K T κ)) K κ)
      (correctionWave Y q t (Wild45.raw ν 4) I κ u) := by
  have rr := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rr.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  have reg := reg_of_limit mn ep law.std rl ok.1
  have bn : 0 ≤ trialR η M K T κ := zero_le_one.trans (le_max_left ..)
  have ca := trial_coeff mn ep kp ku law fac loc lo rs ok pa ba ap we
  intro x v
  exact wave_decay mn kp ku.le law rr cl reg ne io size
    (zero_le_one.trans (polyPrice_one M κ (trialR η M K T κ))) u x v
    (poly_growth reg ne hv bn ca κ u x v)

end HD44.Six.Counts.SparseRank.Tiles
