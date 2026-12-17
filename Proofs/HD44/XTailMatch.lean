import HD44.XTailIntegrable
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


theorem local_of_lowMass (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (room : spatialScale κ H ≤ L) (hg : frequencyBill H T κ ≤ G)
    (rd : ObservedReady P n q a A R T κ J c L G f)
    (ine : I.Nonempty) (io : I.card ≤ order n p)
    {target price : ℝ}
    (tail : (∑ u, ∫ x in Uniform.Cubic.orthant I t \ innerBall n I H,
      |signedDensity P (polynomials P n q a) (baseLevel P n q a) (Osc.Retain.region n f R) I
        (scaleB n p I.card J q) u x|) ≤ exp (-blockExponent n p I.card T κ)/16)
    (main : |lowMass P n q a f R I κ J c H t - target| ≤
        price + exp (-blockExponent n p I.card T κ)/4) :
    ObservedLowMatch P (polynomials P n q a) (baseLevel P n q a) (Osc.Retain.region n f R)
      I (scaleB n p I.card J q) t target (price + exp (-blockExponent n p I.card T κ)/2)
      L G c := by
  let U := innerBall n I H
  let O := Uniform.Cubic.orthant I t
  let g := fun u => U.indicator (lowDensity P n q a f R I κ J c u)
  let e := exp (-G*((I.card:ℝ)*Dsize n p))
  let w := signedDensity P (polynomials P n q a) (baseLevel P n q a) (Osc.Retain.region n f R)
    I (scaleB n p I.card J q)
  refine ⟨U,ball_meas ..,g,fun _ _ => e,?_,?_,?_,?_⟩
  · intro u
    exact ((lowDensity_integrable kp law room rd ine io u).integrable_indicator
      (ball_meas ..)).integrableOn
  · intro u
    exact ((integrableOn_const (C:=e)).mpr (.inr (Tiles.innerBall_volume n I H).1)).mono_set
      Set.inter_subset_right
  · intro u x hx
    obtain ⟨ht,te,nn⟩ := tilt_admissible kp law room u hx.2
    refine ⟨_,ht,te,nn,?_⟩
    have eq : g u x = lowDensity P n q a f R I κ J c u x := Set.indicator_of_mem hx.2 _
    rw [eq,lowDensity,lowPart_real,sub_self,norm_zero,add_zero]
  · have mass : Tiles.mass I t g = lowMass P n q a f R I κ J c H t := by
      rw [Tiles.mass,lowMass]
      apply sum_congr rfl
      intro u _
      dsimp only [g,U]
      rw [setIntegral_indicator (ball_meas ..)]
    have fees (u : I → Bool) :
        Tiles.charge O U (w u) (g u) (fun _ => e) =
          (∫ _x in O ∩ U,e) + ∫ x in O \ U,|w u x| := by
      have ze : (∫ x in O \ U, |g u x|) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro x hx
        simp [g,Set.indicator_of_not_mem hx.2]
      rw [Tiles.charge,ze,add_zero]
    change |Tiles.mass I t g - target| + (∑ u,Tiles.charge O U (w u) (g u) (fun _ => e)) ≤ _
    simp only [mass,fees,sum_add_distrib]
    have bg : ballLoss H T κ ≤ G := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hg
    exact (add_le_add main (add_le_add (Tiles.ball_loss ine bg t) tail)).trans
      (by linarith only [exp_pos (-blockExponent n p I.card T κ)])

end HD44.Six.Counts.SparseRank.Pop
