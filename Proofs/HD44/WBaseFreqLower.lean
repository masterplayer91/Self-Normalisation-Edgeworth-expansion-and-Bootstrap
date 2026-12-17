import HD44.WBaseDef
import HD44.WRadial
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs)
open Winner (freq)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ : ℝ}


open TrialPoly (innerBall ball_meas radial_volume)
open Uniform.Cubic (len len_sq)
variable {R T H G : ℝ}


def truncBase (Y : Rows n p) (I : Finset (Fin p)) (κ H : ℝ) (u : I → Bool) (x : I → ℝ) :=
  gaussEnvelope Y I κ u x *
    (∫ v in innerBall n I H, exp (-(∑ l, (∑ j : I, (selectSigns I u j * trim Y l j /
      √(n:ℝ)) * v j)^2)/2)) / (2*Real.pi)^I.card

theorem base_freq_lower (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (v : I → ℝ) :
    κ/2 * len I v^2 ≤ ∑ l, (∑ j : I, (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2 := by
  rcases I.eq_empty_or_nonempty with he|ne
  · subst I
    simp [len_sq]
  let Q := patch P (scatter (trim Y)) I
  let A := Gauss.signedMap Y I (selectSigns I u)
  let z := fun j : I => selectSigns I u j * v j
  have ch := scatter_chart mn r cl io
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have el := block_elliptic kp law.spec ch.sym dp ch.near r.patchable ne
  have h := Tilt.Jet.minor_pairing el I z (x:=fun i => ∑ j : I,Q i j*z j) (fun _ => rfl)
  have e : len I v^2 = ∑ i : I,z i^2 := by
    rw [len_sq]
    simp only [z,mul_pow,←sq_abs (selectSigns I u _),select_abs,one_pow,one_mul]
  rw [e]
  refine h.trans_eq ?_
  have f : (∑ i : I,z i*(∑ j : I,Q i j*z j)) = v ⬝ᵥ ((A*Aᵀ) *ᵥ v) := by
    simp only [mulVec,dotProduct,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Q,patch,i.property,j.property,and_self,if_true,scatter,A,Gauss.cov_entry,z]
    ring
  rw [f,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose]
  simp only [dotProduct,mulVec,transpose_apply,A,Gauss.signedMap,of_apply,sq]

theorem base_freq_major (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (v : I → ℝ) :
    exp (-(∑ l, (∑ j : I, (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2)/2) ≤
      exp (-(κ/4)*len I v^2) :=
  exp_le_exp.mpr (by linarith only [base_freq_lower mn kp law r cl io u v])

theorem base_freq_upper (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) :
    (∫ v : I → ℝ, exp (-(∑ l, (∑ j : I, (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2)/2))
      ≤ (√(Real.pi/(κ/4))) ^ I.card := by
  obtain ⟨i,h⟩ := radial_volume I (by positivity : 0 < κ/4)
  exact (integral_mono_of_nonneg (ae_of_all _ (fun _ => exp_nonneg _)) i
    (ae_of_all _ (base_freq_major mn kp law r cl io u))).trans_eq h

end HD44.Six.Counts.SparseRank.Tiles
