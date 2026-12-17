import HD44.XTailBudget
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


def gauLoss (n : ℕ) (I : Finset (Fin p)) (σ A : ℝ) (v : I → ℝ) :=
  exp (-(A+(2*√Real.pi+2))*((I.card:ℝ)*Dsize n p)) * gau σ I v

theorem gauLoss_integral (I : Finset (Fin p)) (sp : 0 < σ) (sl : 1 ≤ σ*(n:ℝ)^2)
    (A : ℝ) :
    Integrable (gauLoss n I σ A) ∧ (∫ v, gauLoss n I σ A v) ≤ exp (-A*((I.card:ℝ)*Dsize n p)) := by
  obtain ⟨i,h⟩ := Uniform.Cubic.gau_volume I sp sl
  refine ⟨i.const_mul _,?_⟩
  unfold gauLoss
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h (exp_nonneg _)).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

theorem compare_covered {g j : (I → ℝ) → ℂ} (kp : 0 < κ)
    (sp : 0 < σ) (sl : 1 ≤ σ*(n:ℝ)^2)
    (sub : innerBall n I W ⊆ (Uniform.Cubic.outside n I c)ᶜ) (gi : Integrable g) (jm : Measurable j)
    (bn : 0 ≤ B)
    (bd : ∀ v ∈ (Uniform.Cubic.outside n I c)ᶜ, ‖g v - (innerBall n I W).indicator j v‖ ≤
      gauLoss n I σ A v + B * exp (-(κ/4)*len I v^2)) :
    |((∫ v in (Uniform.Cubic.outside n I c)ᶜ,g v) / ((2*Real.pi:ℝ):ℂ)^I.card).re -
      ((∫ v in innerBall n I W,j v) / ((2*Real.pi:ℝ):ℂ)^I.card).re| ≤
      exp (-A*((I.card:ℝ)*Dsize n p)) + B * (√(Real.pi/(κ/4)))^I.card := by
  let U := (Uniform.Cubic.outside n I c)ᶜ
  let E := innerBall n I W
  have m := ball_meas n I W
  obtain ⟨ri,rh⟩ := gauLoss_integral I sp sl A
  obtain ⟨si,sh⟩ := TrialPoly.radial_volume I (by positivity : 0 < κ/4)
  have wi := ri.add (si.const_mul B)
  have e : (∫ v in U,E.indicator j v) = ∫ v in E,j v := by
    rw [setIntegral_indicator m,Set.inter_eq_self_of_subset_right sub]
  rw [←e,←Complex.sub_re,←sub_div]
  refine (Tiles.Inversion.normalized_re _ _).trans ?_
  refine (Tiles.Symbol.compare_integrals (gi.integrableOn (s:=U)) (jm.indicator m)
      wi.integrableOn ?_).trans ?_
  · exact (ae_restrict_iff' (outside_meas ..).compl).mpr (Eventually.of_forall bd)
  refine (setIntegral_le_integral wi (Eventually.of_forall (fun v => ?_))).trans ?_
  · exact add_nonneg (mul_nonneg (exp_nonneg _) (exp_nonneg _)) (mul_nonneg bn (exp_nonneg _))
  simp only [Pi.add_apply]
  rw [integral_add ri (si.const_mul B), integral_const_mul, sh]
  exact add_le_add rh le_rfl

end HD44.Six.Counts.SparseRank.Pop
