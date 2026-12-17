import HD44.XTailSpatial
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


theorem population_signs (I : Finset (Fin p)) (A B : ℝ) :
    (∑ _u : I → Bool, A ^ I.card * B) = (2*A)^I.card * B := by
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,mul_pow,mul_assoc]

theorem density_comparison (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (ne : I.Nonempty)
    {g j : (I → Bool) → (I → ℝ) → ℝ}
    (gi : ∀ u, IntegrableOn (g u) (innerBall n I H))
    (ji : ∀ u, IntegrableOn (j u) (innerBall n I H))
    (an : 0 ≤ A)
    (bd : ∀ u x, x ∈ innerBall n I H → |g u x - j u x| ≤
      exp (-ballLoss H T κ*((I.card:ℝ)*Dsize n p)) +
        A^I.card * goalRate n p * gaussEnvelope P I κ u x)
    (pr : ∀ u, (∫ x in Uniform.Cubic.orthant I z, gaussEnvelope P I κ u x) ≤
      B^I.card * joint (table F q) I) :
    |(∑ u, ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I H, g u x) -
      ∑ u, ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I H, j u x| ≤
      exp (-blockExponent n p I.card T κ)/8 +
        (2*(A*B))^I.card * (goalRate n p * joint (table F q) I) := by
  let E := Uniform.Cubic.orthant I z ∩ innerBall n I H
  let d := exp (-ballLoss H T κ*((I.card:ℝ)*Dsize n p))
  have gn := goal_pos (n:=n) (p:=p)
  have single (u : I → Bool) :
      |(∫ x in E, g u x) - ∫ x in E, j u x| ≤
        (∫ _x in E, d) + (A*B)^I.card * (goalRate n p * joint (table F q) I) := by
    have ii := (gi u).mono_set (show E ⊆ innerBall n I H from Set.inter_subset_right)
    have ij := (ji u).mono_set (show E ⊆ innerBall n I H from Set.inter_subset_right)
    have ic : IntegrableOn (fun _ => d) E :=
      (integrableOn_const.mpr (.inr (Tiles.innerBall_volume n I H).1)).mono_set Set.inter_subset_right
    have iw := envelope_integrable kp law fac u
    have ip := (iw.const_mul (A^I.card*goalRate n p)).integrableOn (s:=E)
    rw [←integral_sub ii ij,←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (ic.add ip) ?_).trans ?_
    · filter_upwards [ae_restrict_mem ((Uniform.Cubic.orthant_meas I z).inter
        (ball_meas n I H))] with x hx
      rw [Real.norm_eq_abs]
      exact bd u x hx.2
    simp only [Pi.add_apply]
    rw [integral_add ic ip,integral_const_mul]
    refine add_le_add le_rfl ?_
    have top := (setIntegral_mono_set (s:=E) (t:=Uniform.Cubic.orthant I z)
      iw.integrableOn (Eventually.of_forall fun _ => exp_nonneg _)
      (Eventually.of_forall fun _ h => h.1)).trans (pr u)
    refine (mul_le_mul_of_nonneg_left top (by positivity : 0 ≤ A^I.card*goalRate n p)).trans_eq ?_
    rw [mul_pow]
    ring
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun u _ => single u)).trans ?_)
  rw [sum_add_distrib,population_signs]
  exact add_le_add (Tiles.ball_loss ne le_rfl z) le_rfl

def corePrice (Z L W T κ : ℝ) := 2*(invCost Z L W T κ * envelopePrice 2 T κ)

theorem corePrice_nn (Z L W T κ : ℝ) : 0 ≤ corePrice Z L W T κ :=
  mul_nonneg (by norm_num) (mul_nonneg (invCost_nn ..) (envelopePrice_pos ..).le)

theorem mass_core (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (jp : 1 ≤ J) (loc : Location n p q T) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (rn : 0 ≤ R) (room : spatialScale κ H ≤ L)
    (rd : ObservedReady P n q a A R T κ J c L G f)
    (sq : (scaleB n p I.card J q)^2 * ((I.card:ℝ)*Dsize n p) ≤ 1)
    (sl : 1 ≤ scaleB n p I.card J q * (n:ℝ)^2)
    (sub : innerBall n I W ⊆ (Uniform.Cubic.outside n I c)ᶜ)
    (waves : WaveBounds P n q a f R I L c U W (absPrice L (ballLoss H T κ)))
    (core : CoreBounds P n F q a U κ Z H W I)
    (pr : ∀ u, (∫ x in Uniform.Cubic.orthant I z, gaussEnvelope P I κ u x) ≤
      envelopePrice 2 T κ ^ I.card * joint (table F q) I) :
    |lowMass P n q a f R I κ J c H z -
      symbolMass n I z H W (RefWave n P F q a I κ)| ≤
      exp (-blockExponent n p I.card T κ)/8 +
        corePrice Z L W T κ ^ I.card * (goalRate n p * joint (table F q) I) := by
  rw [lowMass_even kp law room rd ne io]
  exact density_comparison kp law fac ne
    (evenDensity_int kp law room rd ne io)
    (fun u => integral_cut_int kp law fac u (reference_cont ..)
      (reference_bound kp law ne loc.small core u)) (invCost_nn ..)
    (fun u _ => density_error kp law jp loc ne io rn room rd sq sl sub waves core u) pr

end HD44.Six.Counts.SparseRank.Pop
