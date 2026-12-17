import HD44.XGPolyBasis
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

theorem pair_scale (d a b : ℝ) :
    Uniform.Cubic.pair (d*a) (d*b) = (d:ℂ)*Uniform.Cubic.pair a b := by
  unfold Uniform.Cubic.pair
  push_cast;ring

theorem amp_scale (s θ i : Vec p) (v : I → ℝ) (d : ℝ) :
    amp I s (d • θ) (d • v) i = (d:ℂ)*amp I s θ v i := by
  simp only [amp,Pi.smul_apply,smul_eq_mul,pair_scale,mul_sum,mul_assoc]

theorem shiftP_scale (n : ℕ) (F : Mat p) (q t : ℝ) (θ i : Vec p) (v : I → ℝ) (d : ℝ) :
    shiftP n F q t I (d • θ) (d • v) i = (d:ℂ)*shiftP n F q t I θ v i := by
  simp only [shiftP,Tiles.extend_scale,Pi.smul_apply,smul_eq_mul,pair_scale,mul_sum,mul_assoc,mul_neg]

theorem shiftQ_scale (n : ℕ) (F : Mat p) (q t : ℝ) (θ i l : Vec p) (v : I → ℝ) (d : ℝ) :
    shiftQ n F q t I (d • θ) (d • v) i l = (d:ℂ)*shiftQ n F q t I θ v i l := by
  simp only [shiftQ,Tiles.extend_scale,Pi.smul_apply,smul_eq_mul,pair_scale,mul_sum,mul_assoc,
    mul_neg,←mul_div_assoc]

def RadialSix (f : (I → ℝ) × (I → ℝ) → ℂ) :=
  ∀ x v : I → ℝ, Poly.Formula (fun d => f (d • x,d • v))

theorem formula4 (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Vec p) (u : I → Bool) : RadialSix (probeScalar4 n P F q t I κ i u) := by
  intro x v
  simp only [probeScalar4,map_smul,amp_scale,shiftP_scale,shiftQ_scale]
  exact Poly.scalar4 _ _ _

theorem formula33 (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Vec p) (u : I → Bool) : RadialSix (probeScalar33 n P F q t I κ i l u) := by
  intro x v
  simp only [probeScalar33,map_smul,amp_scale,shiftP_scale,shiftQ_scale,←mul_add]
  exact Poly.scalar33 _ _ _ _ _

theorem formula22 (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (u : I → Bool) : RadialSix (probeScalar22Sigma n P F q t I κ u) := by
  intro x v
  simp only [probeScalar22Sigma,map_smul,amp_scale,shiftP_scale,shiftQ_scale,mul_pow,←mul_sum]
  exact Poly.scalar22 _ _ _

end HD44.Six.Counts.SparseRank.Pop
