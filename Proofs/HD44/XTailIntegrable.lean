import HD44.XTailReal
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
open Osc.Retain
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}


theorem tilt_admissible (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (room : spatialScale κ H ≤ L) (u : I → Bool) (hx : x ∈ innerBall n I H) :
    let θ := canonicalTilt P I (selectSigns I u) κ x
    On θ I ∧ (∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) ∧ 0 ≤ ∑ j, θ j*extendI I x j := by
  obtain ⟨ht,th,ch⟩ := canonicalTilt_spec kp law I (fun j _ => select_abs I u j) x
  exact ⟨ht,(ch.trans (Tiles.ball_room κ hx)).trans
    (mul_le_mul_of_nonneg_right room (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans size_lb))),
    nonneg_at kp law ht th⟩

theorem lowDensity_error (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (room : spatialScale κ H ≤ L) (rd : ObservedReady P n q a A R T κ J c L G f)
    (ine : I.Nonempty) (io : I.card ≤ order n p)
    (u : I → Bool) (hx : x ∈ innerBall n I H) :
    ‖signedDensity P (polynomials P n q a) (baseLevel P n q a) (Osc.Retain.region n f R) I
      (scaleB n p I.card J q) u x - lowDensity P n q a f R I κ J c u x‖ ≤
        exp (-G*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨ht,te,nn⟩ := tilt_admissible kp law room u hx
  obtain ⟨_,_,_,_,_,_,_,h⟩ := rd.2.2.2.2.2.2 I ine io
  rw [←Complex.norm_real,Complex.ofReal_sub,lowDensity,lowPart_real]
  exact h _ _ _ (select_abs I u) ht te nn

theorem lowDensity_integrable (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (room : spatialScale κ H ≤ L) (rd : ObservedReady P n q a A R T κ J c L G f)
    (ine : I.Nonempty) (io : I.card ≤ order n p) (u : I → Bool) :
    IntegrableOn (lowDensity P n q a f R I κ J c u) (innerBall n I H) := by
  let E := exp (-G*((I.card:ℝ)*Dsize n p))
  have ce : IntegrableOn (fun _ : I → ℝ => E) (innerBall n I H) :=
    integrableOn_const.mpr (.inr (Tiles.innerBall_volume n I H).1)
  have red := rd.2.2.2.2
  have si := signed_integrable P red.2.1 (baseLevel P n q a)
    (Osc.Retain.region n f R) I (red.2.2 I ine io).1 u
  refine Integrable.mono' (si.norm.integrableOn.add ce)
    (lowDensity_meas P red.2.1 f R I κ J c u).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (ball_meas n I H)] with x hx
  have bd := lowDensity_error kp law room rd ine io u hx
  rw [norm_sub_rev] at bd
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl bd)

end HD44.Six.Counts.SparseRank.Pop
