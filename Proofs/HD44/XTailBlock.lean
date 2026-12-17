import HD44.XTailPrice
import HD44.XGSymbolCore
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}

open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
variable {y s : Vec p} {h : ℝ}

open Osc.Retain
open Uniform.Cubic (signDir prefactor outside outside_meas)
variable {U E N r W Z : ℝ} {u : I → Bool} {v : I → ℝ}

open Tiles (symbolMass fullMass)
variable {Z₀ : ℝ}

open scoped Osc.Cubic.Observed


/-- Two distinct threshold changes enter the transfer. The correction symbol
carries a factor ε², which pays for the larger change of size ε²/q. -/
theorem block_comparison (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (jp : 1 ≤ J) (loc : Location n p q T) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (rn : 0 ≤ R) (room : spatialScale κ H ≤ L)
    (rd : ObservedReady P n q a A R T κ J c L G f)
    (sq : (scaleB n p I.card J q)^2 * ((I.card:ℝ)*Dsize n p) ≤ 1)
    (sl : 1 ≤ scaleB n p I.card J q * (n:ℝ)^2)
    (sub : innerBall n I W ⊆ (Uniform.Cubic.outside n I c)ᶜ)
    (waves : WaveBounds P n q a f R I L c U W (absPrice L (ballLoss H T κ)))
    (core : CoreBounds P n F q a U κ Z H W I)
    (cen : Tilt.Central n (rowsOf F) q η T a)
    (cen' : Tilt.Central n (rowsOf F) q η T (a - tally n (popJet P n F q a)))
    (cn : 1 ≤ C) (cs : C * eps n p^2 ≤ 1)
    (dc : q * |cut n (rowsOf F) q (a - tally n (popJet P n F q a)) -
      cut n (rowsOf F) q a| ≤ C * eps n p^2)
    (bn : 0 ≤ B) (bs : B * goalRate n p ≤ 1) (ch : ChartBounds P n F q a B)
    (side : r = 2*blurWidth n p I.card q ∨ r = -(2*blurWidth n p I.card q))
    (rq : |r| * q ≤ 1) (lo : 1 ≤ N) (top : finalPrice Z L W B C T κ ≤ N)
    (bd : ∀ u, Tiles.Inversion.Decay n E (popWave n P F q a I κ u) ∧
      Tiles.Inversion.Decay n E (gaussianWave P I κ u))
    (tr : ∀ {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)}, I.Nonempty →
      ∀ (z : Vec p) (jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ),
      (∀ u, Continuous (Function.uncurry (jet u))) →
      (∀ u x v, ‖jet u x v‖ ≤ exp (E*((I.card:ℝ)*Dsize n p) -
        √(I.card:ℝ)*√(Dsize n p)*len I x - √(I.card:ℝ)*√(Dsize n p)*len I v)) →
      |symbolMass n I z H W jet - fullMass I z jet| ≤ exp (-blockExponent n p I.card T κ)/16) :
    |lowMass P n q a f R I κ J c H (fun j => baseLevel P n q a j + r) -
      popApprox P n F q a I| ≤
      N^(2*I.card) * goalRate n p * joint (table F q) I + exp (-blockExponent n p I.card T κ)/4 := by
  let d := cut n (rowsOf F) q (a - tally n (popJet P n F q a))
  let z := fun _ : Fin p => d
  let y := fun _ : Fin p => cut n (rowsOf F) q a
  have hy : ∀ i ∈ I, q ≤ y i := fun _ _ => cen.interior.le
  have hz : ∀ i ∈ I, q ≤ z i := fun _ _ => cen'.interior.le
  have h0 : ∀ i ∈ I, q*|baseLevel P n q a i - z i| ≤ B * goalRate n p := fun i _ => ch.base i
  have h1 : ∀ i ∈ I, q*|z i-y i| ≤ C * eps n p^2 := fun _ _ => dc
  have step1 := mass_core kp law fac jp loc ne io rn room rd sq sl sub waves core
    (fun u => shifted_envelope kp law fac loc ne u hz h0 bn bs side rq)
  have step2 := reference_move kp law fac loc ne core hz h0 bn bs side rq
  have step3 := correction_move kp law fac loc ne core hy h1 cn cs
  have step4 := symbol_target (H:=H) (W:=W) kp law fac loc cen ne io d rfl bd tr
  have jn : 0 ≤ joint (table F q) I := by rw [joint_eq]; exact measureReal_nonneg
  rw [mul_assoc (N^(2*I.card))]
  refine four_gaps ne.card_pos (mul_nonneg goal_pos.le jn)
    (corePrice_nn ..) (movePrice_nn ..) (jetPrice_nn (zero_le_one.trans cn) ..)
    lo top step1 step2 ?_ step4
  rw [symbol_add]
  exact (show |(_ + symbolMass n I z H W (popWave n P F q a I κ)) -
    (_ + symbolMass n I y H W (popWave n P F q a I κ))| ≤ _ from by
    rw [add_sub_add_left_eq_sub]
    exact step3)

end HD44.Six.Counts.SparseRank.Pop
